#!/bin/bash
# Recheck of the Target snapshot, run on the build machine inside a FRESH clone of the snapshot repository.
# Usage: recheck_snapshot.sh <clone-dir> <AxAudit.lean>   (call it inside `flock /tmp/ym-build.lock`)
# Steps: source scan; lake exe cache get + lake build; axiom audit (AxAudit.lean); leanchecker on every module.
set -u
D=$1; AX=$2
cd "$D" || exit 1
export PATH=$HOME/.elan/bin:$PATH
echo "== env $(date -u +%Y-%m-%dT%H:%M:%SZ)"; uname -sm; nproc
echo "clone HEAD $(git rev-parse HEAD)"; git status --short | head
MODS=$(find YangMillsTarget -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | sort)
echo "modules: $(echo $MODS | wc -w) + root YangMillsTarget"
echo "== source scan (strict: any hit fails)"
STRICT=0
for f in YangMillsTarget.lean $(find YangMillsTarget -name '*.lean' | sort); do
  out=$(grep -n -w -E 'sorry|admit|axiom|native_decide|implemented_by|extern|unsafe' "$f")
  [ -n "$out" ] && { echo "$out" | sed "s|^|STRICT $f:|"; STRICT=1; }
  out=$(grep -n 'set_option' "$f" | grep -v -E 'set_option autoImplicit false|set_option maxHeartbeats [0-9]+')
  [ -n "$out" ] && { echo "$out" | sed "s|^|STRICT-OPT $f:|"; STRICT=1; }
done
echo "== source scan (broad: listed for inspection; words may occur in comments)"
for f in $(find YangMillsTarget -name '*.lean' | sort); do
  grep -n -w -E 'opaque|partial|macro|elab|syntax|notation|macro_rules|run_cmd|run_elab|#eval|debug' "$f" | sed "s|^|BROAD $f:|"
done
echo "SCAN_STRICT_HITS=$STRICT"
echo "== build"
lake exe cache get 2>&1 | tail -3
lake build 2>&1 | tail -25
BRC=${PIPESTATUS[0]}
echo "BUILD rc=$BRC"; [ "$BRC" = 0 ] || { echo "RECHECK_FAIL build"; exit 1; }
lake build 2>&1 | grep -c "declaration uses 'sorry'" | sed 's/^/sorry warnings (rebuild, cached): /'
echo "== axioms"
cp "$AX" ./AxAudit.lean
lake env lean AxAudit.lean > ax.out 2>&1; echo "AXIOMS rc=$?"
grep -E "AXIOM_AUDIT|NONSTANDARD|error|MODULE" ax.out
grep -E "depends on axioms|does not depend" ax.out
echo "theorems listed: $(grep -c '^.*AX YangMillsTarget' ax.out)"
echo "== leanchecker"
LCF=0
# One call per module: `leanchecker X` checks every module whose name STARTS with X (in parallel), so
# `leanchecker YangMillsTarget` would check all 18 at once (it ran out of memory on 15 GB). The root module
# YangMillsTarget declares no constants (AxAudit prints "MODULE YangMillsTarget: 0 constants"), so the 17 calls
# below replay every declaration of the package.
for m in $MODS; do lake env leanchecker "$m" > lc.out 2>&1; rc=$?; echo "LC $m rc=$rc"; [ $rc = 0 ] || { LCF=1; tail -5 lc.out; }; done
echo "LEANCHECKER_FAILS=$LCF"
echo "RECHECK_DONE"
