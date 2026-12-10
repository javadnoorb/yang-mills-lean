# Q39: release polish of the Target, 2026-11-28 (branch `release-polish`)

Object: the Lake package `ym-target/` (`YangMillsTarget`, 11 modules + root). Three changes, none to the
mathematical content of `MillenniumYangMills` / `IsYangMills`: (1) the drafted third short-distance law (the
"Proposal" section of `Controls/ShortDistance.lean`, not part of the Target) removed; (2) the support controls
trimmed to what the kept controls use; (3) five renames. `decouple/`, `targets/`, `bridge/` are not touched.

Old side of the kernel comparison: the Target as generated from `main` (`460c64b`) by
`publish/legacy/q26-2026-11-27/build_snapshot.py` (old names, from `decouple/`, 18 modules), the same old side as
Q27. New side: `ym-target/` at branch commit `31428d2`. The rename map is Q27's map followed by the new stage.

## Result: PASS

| Check | Result |
|---|---|
| kernel comparison (lean4export dumps of every ordinary constant of the new package, 815 roots, with every dependency, Mathlib included; old dump with the same roots under their old names) | PASS: 62,412 declarations in each dump, 62,412 identical after the rename map, 0 only-old, 0 only-new, 0 different, 815/815 roots present |
| mutant A: `51 / 121` -> `50 / 121` in `TwoLoopRunning` (`Ingredients.lean`; new tree rebuilt, re-exported) | FAIL as required: exactly `YangMills.TwoLoopRunning` and `YangMills.TwoLoopRunning._proof_3` differ (62,410 identical) |
| mutant A restored | `Ingredients.lean` byte-identical to the committed file (sha256 `59e9cf96b1a34950…`), tree rebuilt |
| mutant B: rename map with `not_of_connected_zero` and `not_of_wick` swapped (same dumps) | FAIL as required: `not_of_connected_zero`, `not_of_wick`, `OrderOfLimits.blind_not_validIn` differ (62,409 identical) |
| mutant C (extra, for the new `proofAlias`): alias pointed at `flatE._proof_2` instead of `flatE._proof_1` | aborts as required: two different declarations map to `YangMills.Controls.flatE._proof_2` (not injective) |
| source scan, strict and broad (`publish/recheck_snapshot.sh`) on the 12 Lean files of a fresh clone of the branch | PASS: 0 strict hits; 0 broad hits |
| `lake build` from that fresh clone (Mathlib from its cache) | PASS: 8667 jobs, rc 0, 0 placeholder warnings, no other warnings (the old lint in `NoBlindTrace.lean` left with the file) |
| axiom audit of every constant of every `YangMillsTarget.*` module (`publish/AxAudit.lean`) | PASS: 994 constants, 441 theorems, 0 outside propext, Classical.choice, Quot.sound |
| `#print axioms` of `MillenniumYangMills`, `IsYangMills` and the named controls | PASS: each `[propext, Classical.choice, Quot.sound]` (list below) |
| `leanchecker`, one call per module (11) | PASS: rc 0 each |
| `python3 tools/check_copies.py` | PASS: all copies identical |
| `bash publish/sync.sh release-polish <scratch>` (snapshot from the branch) | PASS: `check_identity: 11 mapped Lean files, 0 failures`; `scan_private: 0 hits` |

## Environment and procedure

* The Codespace was not available: everything ran in a cloud container (Linux x86_64, 4 cores), elan, Lean
  v4.32.0, Mathlib `81a5d257` from `lake exe cache get`, work files under `/tmp/q39`. One build at a time.
* lean4export tag `v4.32.0` (export format 3.1.0), built in `/tmp/q39/lean4export`.
* Comparison: `tools/kernel-compare/run_compare.sh OLD NEW lean4export OUT`.
* Recheck: `git clone -b release-polish` of the branch into a fresh directory, then
  `publish/recheck_snapshot.sh <clone>/ym-target publish/AxAudit.lean` (clone HEAD `31428d2`).
* Dumps: old 483,109,735 bytes (sha256 `66dff477f58084d9…`), new 483,105,719 bytes (`e41e6b1b4b548c04…`).
* Lean files of the branch unchanged after `31428d2` (the later commit adds this log and the redaction fix below).

## 1. Proposal section removed (`Controls/ShortDistance.lean`)

Dropped: `OPE.timePoint`, `QFTCandidate.connectedThreeCollinear`, `StressThreePointLawWith`, `StressThreePointLaw`,
`not_stressThree_sign_mutant` (old names `YangMills.Clean.OPE.timePoint`, `YangMills.Clean.Candidate.*`). They were
a draft of a third law, never part of `IsYangMills`; nothing kept uses them. Their Q27 rename rules stay in the
map (the 54 rules are kept) and are reported as unused, as expected.

## 2. Support controls trimmed

Usage closure computed mechanically from the built tree at `460c64b`: every constant of
`Controls/Support/NoConstant.lean` and `Controls/Support/NoBlindTrace.lean` that a kept module uses.

Moved (verbatim, into a new section of `Controls/Support/ConstantLimit.lean`; both old files deleted):

* `all_sep`, `timePair_separated` (used by `OrderOfLimits`);
* `bumpTest`, `bumpTest_tsupport`, `bumpTest_real`, `bumpTest_center` (the test function and its three facts).

Dropped (with their generated constants):

* from `NoConstant.lean`: `Hierarchy.TraceVariance`, `constant_blocked`, `factorized_blocked`;
* from `NoBlindTrace.lean`: `sl`, `sl_apply`, `join`, `join_continuous`, `join_sl`, `join_sep`, `carrier`,
  `carrier_compact`, `zero_off_carrier`, `tsupport_tensor_subset`, `tensor`, `tensor_apply`, `tsupport_tensor`,
  `weighted`, `weighted_apply`, `tsupport_weighted`, `test_mul`, `fin_sums`, `lattice_tensor`, `integral_tensor`,
  `finiteMoment_blind`, `smear_tensor`, `limit_tensor`, `factorizes`, `jensen_tight`, `timePair_continuous`,
  `no_blind_trace`.

`Hierarchy.TraceVariance` (rung 3e) had been kept in Q27 only because these three controls use it; with them gone
it leaves the Target too. The controls on the upstream statement stay in `decouple/` (not touched).

## 3. Renames (ym-target only; `Theory`, `Lattice`, `Challenge` not edited)

| old | new |
|---|---|
| `YangMills.Candidate` (+ everything under it) | `YangMills.QFTCandidate` |
| `YangMills.Candidate.S` | `YangMills.QFTCandidate.euclidean` |
| `YangMills.LatticeOrigin` (+ everything under it) | `YangMills.WilsonLatticeOrigin` |
| `YangMills.LatticeOrigin.alone` | `YangMills.WilsonLatticeOrigin.single` |
| `YangMills.LatticeOrigin.aloneV` | `YangMills.WilsonLatticeOrigin.singleVol` |
| `YangMills.LatticeOrigin.extendV` | `YangMills.WilsonLatticeOrigin.extendedVol` |

Statement diff (`Statement.lean`, `Negative.lean`, `ShortDistance.lean`, `OrderOfLimits.lean`) reviewed by
reading: identifier renames only; `MillenniumYangMills` differs from `460c64b` only in `Candidate` ->
`QFTCandidate`. The kernel comparison is the machine check of the same claim.

## Tooling changes

* `tools/kernel-compare/q27-renames.json`: the 54 Q27 rules unchanged; new `then` stage (6 prefix rules above,
  applied to the result of the first stage, longest prefix first); new `proofAlias` entry
  `YangMills.Controls.sl._proof_1 -> YangMills.Controls.flatE._proof_1`; the comment documents both.
* `tools/compare_kernel.py`: `then` (second rename stage) and `proofAlias`.
  Why the alias: Lean shares an abstracted auxiliary proof between declarations with the same type and value. In the
  old tree `bumpTest` referenced `sl._proof_1` (made first, in `NoBlindTrace`); with `sl` dropped, the same term is
  made as `flatE._proof_1` (`ConstantLimit`). The first run failed on exactly this (`bumpTest` and four
  `_proof_N` differed, `sl._proof_1` only-old; `--explain` showed the reference as the only difference). An alias
  applies to the old dump only, is accepted only for `_proof_*` names, and is merged only if source and target
  are identical in the old dump (type and value); otherwise the run fails ("NOT VERIFIED"). Mutant C shows a wrong
  alias aborts.
* `publish/mapping.json`: entries of the two deleted files removed; this log added (optional entry).
* `publish/overlay/{README,CHANGELOG,TRANSPARENCY}.md`, `ym-target/README.md`: new names, the support row, a
  "Release polish" CHANGELOG section, a review-history row.
* `publish/redactions.json`: one stale rule removed (`run_compare.sh`, a personal path that `460c64b` already took
  out of the file; the sync failed with a redaction miss on it, also from `main`).

## Dropped declarations that stop being roots

`roots.py` lists 249 old ordinary constants with no image in the new tree. 211 are the Q27 list (Ladder rungs,
`PMixSpec`, `DoublingSpec`, `YMGapSpec`, `ONSpec`; unchanged). The 38 new ones are exactly the drops above:

* `OPEControls` (5): `YangMills.Clean.OPE.timePoint`, `YangMills.Clean.Candidate.{connectedThreeCollinear,
  StressThreePointLawWith, StressThreePointLaw, not_stressThree_sign_mutant}`;
* `NoConstant` (2): `YangMills.Audit.{constant_blocked, factorized_blocked}`;
* `StrongSpec` (1): `YangMills.Hierarchy.TraceVariance`;
* `NoBlindTrace` (30): `YangMills.Audit.{sl, sl_apply, join, join.eq_1, join_continuous, join_sl, join_sep,
  carrier, carrier_compact, zero_off_carrier, tsupport_tensor_subset, tensor, tensor.congr_simp, tensor_apply,
  tsupport_tensor, weighted, weighted.congr_simp, weighted_apply, tsupport_weighted, test_mul, fin_sums,
  lattice_tensor, integral_tensor, finiteMoment_blind, smear_tensor, limit_tensor, factorizes, jensen_tight,
  timePair_continuous, no_blind_trace}`.

Since no declaration is only-in-old, none of them is a dependency of anything kept.

## Raw output

Comparison (`/tmp/q39/cmp2.log`, MOVED-OUT lines omitted):

```
old constants: 1294; new constants: 994 (815 ordinary = roots)
old ordinary constants with no image in the new tree (moved out of the Target): 249
ROOTS OK
export sizes: old 483109735 bytes, new 483105719 bytes
sha256: 66dff477f58084d9 old, e41e6b1b4b548c04 new
old: 62412 declarations; new: 62412 declarations
exporter: old {'name': 'lean4export', 'version': '3.1.0'}, new {'name': 'lean4export', 'version': '3.1.0'}
identical after renaming: 62412
ONLY-IN-OLD (mapped name): 0
ONLY-IN-NEW: 0
DIFFERENT: 0
proof alias YangMills.Controls.sl._proof_1 -> YangMills.Controls.flatE._proof_1: identical in the old dump (type and value), merged
roots: 815 required, 0 missing
note: rename rule never used: ('prefix', 'YangMills.Clean.OPE.timePoint')
note: rename rule never used: ('prefix', 'YangMills.Clean.Candidate.connectedThreeCollinear')
note: rename rule never used: ('prefix', 'YangMills.Clean.Candidate.StressThreePointLawWith')
note: rename rule never used: ('prefix', 'YangMills.Clean.Candidate.StressThreePointLaw')
note: rename rule never used: ('prefix', 'YangMills.Clean.Candidate.not_stressThree_sign_mutant')
KERNEL_COMPARE PASS
```

Mutant A:

```
sha256: 66dff477f58084d9 old, ad2222bca61f18a9 new
identical after renaming: 62410
DIFFERENT: 2
  YangMills.TwoLoopRunning
  YangMills.TwoLoopRunning._proof_3
KERNEL_COMPARE FAIL
RESTORED-BYTE-IDENTICAL
```

Mutant B:

```
identical after renaming: 62409
DIFFERENT: 3
  YangMills.Controls.OrderOfLimits.blind_not_validIn
  YangMills.Controls.not_of_connected_zero
  YangMills.Controls.not_of_wick
KERNEL_COMPARE FAIL
```

Mutant C:

```
two different declarations map to YangMills.Controls.flatE._proof_2 (the rename map is not injective here)
EXIT 1
```

Recheck summary (fresh clone, HEAD `31428d2`):

```
SCAN_STRICT_HITS=0
Build completed successfully (8667 jobs).
BUILD rc=0
sorry warnings (rebuild, cached): 0
AXIOM_AUDIT constants=994 theorems=441 nonstandard=0
'YangMills.MillenniumYangMills' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.IsYangMills' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.not_of_connected_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.not_of_wick' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.finrank_pos_of_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.OrderOfLimits.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.OrderOfLimits.millennium_of_torusOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.OrderOfLimits.blind_not_validIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.OrderOfLimits.orders_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.OrderOfLimits.orders_differ_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.OrderOfLimits.volumeSubsequence_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.OrderOfLimits.spacingSubsequence_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.OrderOfLimits.convergesVF_congr_needs_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ConnectedGroups.su2Connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ConnectedGroups.hypothesesSatisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ConnectedGroups.connectednessRestricts' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.not_stressTwoPoint_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.stressTwoPoint_half_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.stressTwoPoint_256_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceNLO_half_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceNLO_sign_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceNLO_zero_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.IsYangMills.toBase' depends on axioms: [propext, Classical.choice, Quot.sound]
LC <each of the 11 modules> rc=0
LEANCHECKER_FAILS=0
```

Snapshot:

```
check_identity: 11 mapped Lean files, 0 failures
scan_private: 0 hits
```

FINAL-Q39: PASS
