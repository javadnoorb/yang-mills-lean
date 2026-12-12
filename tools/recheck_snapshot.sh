#!/bin/bash
# Recheck of the snapshot, run on the build machine inside a FRESH clone of the snapshot repository.
# Usage: recheck_snapshot.sh <clone-dir> <AxAudit.lean> [<more axiom-audit files>...]
#   (call it inside `flock /tmp/ym-build.lock` on a shared machine)
# Steps: source scan; lake exe cache get + lake build; axiom audit (each audit file); leanchecker on every module.
# Three libraries: YangMillsTarget (the Target and its controls), Lattice (the strong-coupling lattice package) and
# ControlProofs (proofs of controls the Target states without proof).
set -u
D=$1; shift
AXS=("$@")
cd "$D" || exit 1
export PATH=$HOME/.elan/bin:$PATH
echo "== env $(date -u +%Y-%m-%dT%H:%M:%SZ)"; uname -sm; nproc
echo "clone HEAD $(git rev-parse HEAD)"; git status --short | head
MODS=$(find YangMillsTarget -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | sort)
LMODS=""
[ -d Lattice ] && LMODS=$(find Lattice -name '*.lean' | sed 's|^Lattice/||; s|\.lean$||; s|/|.|g' | sort)
CMODS=""
[ -d ControlProofs ] && CMODS=$(find ControlProofs -name '*.lean' | sed 's|^ControlProofs/||; s|\.lean$||; s|/|.|g' | sort)
echo "modules: $(echo $MODS | wc -w) + root YangMillsTarget; Lattice: $(echo $LMODS | wc -w); ControlProofs: $(echo $CMODS | wc -w)"
FILES="YangMillsTarget.lean $(find YangMillsTarget -name '*.lean' | sort)"
[ -d Lattice ] && FILES="$FILES $(find Lattice -name '*.lean' | sort)"
[ -d ControlProofs ] && FILES="$FILES $(find ControlProofs -name '*.lean' | sort)"
echo "== source scan (strict: any hit fails, except the exact comment lines listed in tools/scan_allow.txt)"
ALLOW=tools/scan_allow.txt
STRICT=0
for f in $FILES; do
  while IFS= read -r hit; do
    [ -z "$hit" ] && continue
    txt=${hit#*:}
    if [ -f "$ALLOW" ] && grep -qxF -- "$f:$txt" "$ALLOW"; then echo "ALLOWED $f:$hit"; else echo "STRICT $f:$hit"; STRICT=1; fi
  done < <(grep -n -w -E 'sorry|admit|axiom|native_decide|implemented_by|extern|unsafe' "$f")
  out=$(grep -n 'set_option' "$f" | grep -v -E 'set_option autoImplicit false|set_option maxHeartbeats [0-9]+|set_option linter\.[A-Za-z.]+ false')
  [ -n "$out" ] && { echo "$out" | sed "s|^|STRICT-OPT $f:|"; STRICT=1; }
done
echo "== source scan (broad: listed for inspection; words may occur in comments)"
for f in $FILES; do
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
AXF=0
for AX in "${AXS[@]}"; do
  b=$(basename "$AX"); b=${b%%.*}
  cp "$AX" "./$b.lean"
  lake env lean "$b.lean" > "$b.out" 2>&1; rc=$?; echo "AXIOMS $b rc=$rc"; [ $rc = 0 ] || AXF=1
  grep -E "AXIOM_AUDIT|NONSTANDARD|error|MODULE" "$b.out"
  grep -E "depends on axioms|does not depend" "$b.out"
  echo "theorems listed ($b): $(grep -c '^.*AX ' "$b.out")"
done
echo "AXIOM_FILE_FAILS=$AXF"
echo "== leanchecker"
LCF=0
# One call per module: `leanchecker X` checks every module whose name STARTS with X (in parallel), so
# `leanchecker YangMillsTarget` would check all of them at once (it ran out of memory on 15 GB). The root module
# YangMillsTarget declares no constants (AxAudit prints "MODULE YangMillsTarget: 0 constants"), so the calls
# below replay every declaration of the package.
for m in $MODS $LMODS $CMODS; do lake env leanchecker "$m" > lc.out 2>&1; rc=$?; echo "LC $m rc=$rc"; [ $rc = 0 ] || { LCF=1; tail -5 lc.out; }; done
echo "LEANCHECKER_FAILS=$LCF"
echo "RECHECK_DONE"
