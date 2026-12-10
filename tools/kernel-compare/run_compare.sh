#!/bin/bash
# Kernel comparison of two BUILT Lake trees (run on the build machine, inside `flock /tmp/ym-build.lock`).
# Usage: run_compare.sh OLD_TREE NEW_TREE LEAN4EXPORT_BIN OUTDIR [RENAMES.json]
#   OLD_TREE: the Target as generated from main by publish/legacy/q26-2026-11-27/build_snapshot.py (old names, from decouple/);
#   NEW_TREE: ym-target/ (new names). Both built (`lake build`), same Lean and Mathlib.
# Steps: list the constants of every YangMillsTarget.* module in each tree (ListConsts.lean); roots = every
# ordinary constant of the new tree and, by the inverse rename map, its old name (roots.py); lean4export both
# with those roots (each dump has every dependency, Mathlib included); compare (compare_kernel.py).
set -u
OLD=$1; NEW=$2; L4E=$3; OUT=$4
HERE=$(cd "$(dirname "$0")" && pwd)
REN=${5:-$HERE/q27-renames.json}
mkdir -p "$OUT"
export PATH=$HOME/.elan/bin:$PATH
for t in OLD NEW; do
  d=${!t}
  cp "$HERE/ListConsts.lean" "$d/ListConsts.lean"
  (cd "$d" && lake env lean ListConsts.lean > "$OUT/consts-$t.txt" 2>&1) || { echo "LIST $t failed"; exit 1; }
  rm "$d/ListConsts.lean"
done
python3 "$HERE/roots.py" "$OUT/consts-OLD.txt" "$OUT/consts-NEW.txt" "$REN" "$OUT" > "$OUT/roots.out" || { cat "$OUT/roots.out"; exit 1; }
grep -v MOVED-OUT "$OUT/roots.out"
(cd "$OLD" && lake env "$L4E" YangMillsTarget -- $(cat "$OUT/roots-old.txt") > "$OUT/old.ndjson") || { echo "EXPORT old failed"; exit 1; }
(cd "$NEW" && lake env "$L4E" YangMillsTarget -- $(cat "$OUT/roots-new.txt") > "$OUT/new.ndjson") || { echo "EXPORT new failed"; exit 1; }
echo "export sizes: old $(stat -c %s "$OUT/old.ndjson") bytes, new $(stat -c %s "$OUT/new.ndjson") bytes"
echo "sha256: $(sha256sum "$OUT/old.ndjson" | cut -c1-16) old, $(sha256sum "$OUT/new.ndjson" | cut -c1-16) new"
python3 "$HERE/../compare_kernel.py" "$OUT/old.ndjson" "$OUT/new.ndjson" "$REN" --roots "$OUT/roots-new.txt"
