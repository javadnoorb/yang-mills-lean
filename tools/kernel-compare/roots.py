#!/usr/bin/env python3
"""Roots for the kernel comparison (part of tools/compare_kernel.py's procedure).

Usage: roots.py CONSTS_OLD.txt CONSTS_NEW.txt RENAMES.json OUTDIR

CONSTS_*.txt: output of ListConsts.lean in each tree (`CONST <module> <name>` / `INTERNAL <module> <name>`).
Writes OUTDIR/roots-new.txt (every ordinary constant of the new tree) and OUTDIR/roots-old.txt (their old
names, by inverting the rename map on the old tree's constants). Fails if a new constant has no old preimage, or
two old constants map to the same new name. Lists the old constants with no image in the new tree (moved out of
the Target): the comparison then checks that none of them is a dependency of anything kept.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from compare_kernel import Renamer  # noqa: E402


def read(p):
    out = []
    for line in open(p):
        parts = line.split()
        if len(parts) >= 3 and parts[0] in ("CONST", "INTERNAL"):
            out.append((parts[0], parts[1], " ".join(parts[2:])))
    return out


def main():
    old_p, new_p, ren_p, outdir = sys.argv[1:]
    ren = Renamer(json.load(open(ren_p)))
    old = read(old_p)
    new = read(new_p)
    fwd = {}
    for kind, mod, n in old:
        m = ".".join(ren(tuple(n.split("."))))
        if m in fwd.values():
            raise SystemExit(f"rename map not injective: {m}")
        fwd[n] = m
    inv = {v: k for k, v in fwd.items()}
    new_ord = [n for kind, mod, n in new if kind == "CONST"]
    missing = [n for n in new_ord if n not in inv]
    for n in missing:
        print(f"NO-PREIMAGE {n}")
    out = Path(outdir)
    (out / "roots-new.txt").write_text("".join(n + "\n" for n in new_ord))
    (out / "roots-old.txt").write_text("".join(inv[n] + "\n" for n in new_ord if n in inv))
    new_all = {n for _, _, n in new}
    moved = [(mod, n) for kind, mod, n in old if kind == "CONST" and fwd[n] not in new_all]
    print(f"old constants: {len(old)}; new constants: {len(new)} ({len(new_ord)} ordinary = roots)")
    print(f"old ordinary constants with no image in the new tree (moved out of the Target): {len(moved)}")
    for mod, n in moved:
        print(f"MOVED-OUT {mod} {n}")
    print("ROOTS " + ("FAIL" if missing else "OK"))
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
