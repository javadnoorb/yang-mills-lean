# Q42: readability refactor of the Target, 2026-11-28 (branch `release-polish`)

Object: the Lake package `ym-target/` (`YangMillsTarget`, 10 modules + root). Part I is a pure refactor: four
renames, the dependency on `Challenge.lean` removed, four file renames/merges, a README Conventions paragraph. The
mathematical content of `MillenniumYangMills` / `IsYangMills` is unchanged; the kernel comparison is the machine
check. `decouple/`, `targets/`, `bridge/` are not touched.

Old side of the kernel comparison: the Target as generated from `main` by
`publish/legacy/q26-2026-11-27/build_snapshot.py` (old names, from `decouple/`, 18 modules with `OPEControls`), the
same old side as Q27 and Q39. New side: `ym-target/` at branch commit `f11e294` (Lean files; `7ea61cd` changes one
docstring and was recompared, below). The rename map is the Q39 map followed by a third stage.

## Result: PASS

| Check | Result |
|---|---|
| kernel comparison (lean4export dumps of every ordinary constant of the new package, 684 roots, with every dependency, Mathlib included; old dump with the same roots under their old names) | PASS: 62,268 declarations in each dump, 62,268 identical after the rename map, 0 only-old, 0 only-new, 0 different, 684/684 roots present |
| recompare at the final Lean files (`7ea61cd`, docstring change in `Continuation.lean`) | PASS: new dump byte-identical to the first (sha256 `48efef14f3fe13f7…`), 62,268 identical |
| mutant A: `51 / 121` -> `50 / 121` in `TwoLoopRunning` (`Ingredients.lean`; new tree rebuilt, re-exported) | FAIL as required: exactly `YangMills.TwoLoopRunning` and `YangMills.TwoLoopRunning._proof_3` differ (62,266 identical) |
| mutant A restored | `Ingredients.lean` byte-identical to the committed file (sha256 `96a7da618a5a4cc6…`), tree rebuilt |
| mutant B: rename map with `not_of_connected_zero` and `not_of_wick` swapped (same dumps) | FAIL as required: `not_of_connected_zero`, `not_of_wick`, `OrderOfLimits.blind_not_validIn` differ (62,265 identical) |
| source scan, strict and broad (`publish/recheck_snapshot.sh`) on the 11 Lean files of a fresh clone of the branch | PASS: 0 strict hits; 0 broad hits (at `7ea61cd`; one broad hit at `e3071a1`, below) |
| `lake build` from that fresh clone (Mathlib from its cache) | PASS: 8666 jobs, rc 0, 0 placeholder warnings, no other warnings |
| axiom audit of every constant of every `YangMillsTarget.*` module (`publish/AxAudit.lean`) | PASS: 847 constants, 396 theorems, 0 outside propext, Classical.choice, Quot.sound |
| `#print axioms` of `MillenniumYangMills`, `IsYangMills` and the named controls | PASS: each `[propext, Classical.choice, Quot.sound]` (list below) |
| `leanchecker`, one call per module (10) | PASS: rc 0 each |
| `python3 tools/check_copies.py` | PASS: all copies identical |
| `bash publish/sync.sh release-polish <scratch> <repository>` | PASS: `check_identity: 10 mapped Lean files, 0 failures`; `scan_private: 0 hits` |

## Environment and procedure

* The Codespace was not available: everything ran in a cloud container (Linux x86_64, 4 cores), elan, Lean
  v4.32.0, Mathlib `81a5d257` from `lake exe cache get`, work files under `/tmp/q42`. One build at a time
  (`flock /tmp/ym-build.lock`).
* lean4export tag `v4.32.0` (export format 3.1.0), built in `/tmp/q42/lean4export`.
* Comparison: `tools/kernel-compare/run_compare.sh OLD NEW lean4export OUT`, then
  `tools/compare_kernel.py` directly for the recompare and the mutants.
* Recheck: `git clone -b release-polish` of the branch into a fresh directory, then
  `publish/recheck_snapshot.sh <clone>/ym-target publish/AxAudit.lean` (clone HEAD `7ea61cd`).
* Dumps: old 482,144,527 bytes (sha256 `548436fe070c2188…`), new 482,144,267 bytes (`48efef14f3fe13f7…`).

## 1. Renames

| old | new |
|---|---|
| `YangMills.QFTCandidate.euclidean` (+ everything under it) | `YangMills.QFTCandidate.schwingerAt` |
| `YangMills.QFTCandidate.TraceNLOLawWith` | `YangMills.QFTCandidate.TraceLawNextOrder` |
| `YangMills.ShortDistance.inversionTime` | `YangMills.ShortDistance.inversionAlongTime` |
| `YangMills.ShortDistance.kron` | `YangMills.ShortDistance.kronecker` |

Files:

| old | new |
|---|---|
| `YangMillsTarget/Theory.lean` | `YangMillsTarget/Wightman.lean` (content unchanged) |
| `YangMillsTarget/Lattice.lean` | `YangMillsTarget/WilsonLattice.lean` (one import line) |
| `YangMillsTarget/Controls/Negative.lean` | `YangMillsTarget/Controls/TrivialAndFreeFail.lean` |
| `YangMillsTarget/Controls/ConnectedGroupsSpec.lean` | merged into `YangMillsTarget/Controls/ConnectedGroups.lean` |
| `YangMillsTarget/Challenge.lean` | removed; `YangMillsTarget/Continuation.lean` (new, below) |

`ym-target/README.md` gains a Conventions paragraph (`GaugeGroup.n` is an index shift, `GaugeGroup.image` is the
group itself, W0–W3 in the Jaffe–Witten numbering); `copies.json`, `publish/mapping.json` and the overlay docs (README, CHANGELOG,
CREDITS, NOTICE, TRANSPARENCY) follow the new file list.

## 2. Challenge dependency removed

`Challenge.lean` (the upstream challenge file, kept verbatim in the Target since Q27) was used by the Target only
through ten helpers. The use list was computed mechanically from the built tree (49 uses: every constant of a kept
module whose type or value mentions a `Challenge` constant; all of them reach one of the ten). The ten were copied
verbatim into `Continuation.lean` under new names, and `Challenge.lean` was deleted:

| old (`Challenge.lean`) | new (`Continuation.lean`) |
|---|---|
| `YangMills.Hierarchy.timePair` | `YangMills.timeAxisPair` |
| `YangMills.Hierarchy.OPEPoint` | `YangMills.Continuation.EuclideanPoint` |
| `YangMills.Hierarchy.OPEPoints` | `YangMills.Continuation.EuclideanPoints` |
| `YangMills.Hierarchy.OPEComplexTimes` | `YangMills.Continuation.ComplexTimes` |
| `YangMills.Hierarchy.OPESpacePoints` | `YangMills.Continuation.SpacePoints` |
| `YangMills.Hierarchy.orderedTube` | `YangMills.Continuation.orderedTube` |
| `YangMills.Hierarchy.complexShift` | `YangMills.Continuation.complexShift` |
| `YangMills.Hierarchy.imaginaryTimes` | `YangMills.Continuation.imaginaryTimes` |
| `YangMills.Hierarchy.spatialPoints` | `YangMills.Continuation.spatialPoints` |
| `YangMills.Hierarchy.tensorTest` | `YangMills.Continuation.tensorTest` |

The rest of `Challenge.lean` (the upstream `Hierarchy` structure, `WilsonRegularity`, `JointExistence`, …) leaves
the Target; the challenge itself stays in `decouple/` (not touched). The kernel comparison checks that each copy is
the same term as the original.

## Tooling changes

* `tools/kernel-compare/q27-renames.json`: a third stage (`then` inside the Q39 `then`, applied to the result of the
  Q39 stage, so the earlier rules stay unchanged) with the 14 prefix rules of the two tables above, and one exact
  rule `YangMills.Hierarchy.grouped._proof_1 -> YangMills.timeAxisPair._proof_1`. Why the exact rule: Lean shares
  an abstracted auxiliary proof between declarations that need the same proposition. In the old tree `timePair` and
  the point helpers reused `grouped._proof_1` (made first, in `Challenge.lean`); with `grouped` gone, the same
  proposition is first abstracted in `timeAxisPair`. The first run failed on exactly this (8 declarations
  different, all through this reference); with the rule the two auxiliary declarations are compared with each other
  like any other dependency (type and value). No tool code changed.
* Commit `e3071a1`: the exact rule; commit `7ea61cd`: one docstring word in `Continuation.lean` ("notation", a
  broad-scan word) reworded; the recheck was rerun from a new clone and the new tree recompared.

## Dropped declarations that stop being roots

`roots.py` lists 380 old ordinary constants with no image in the new tree. 249 are the Q39 list (unchanged: Ladder
rungs, `PMixSpec`, `DoublingSpec`, `YMGapSpec`, `ONSpec`, `OPEControls`, `NoConstant`, `NoBlindTrace`,
`TraceVariance`). The 131 new ones are exactly the rest of `Challenge.lean`, all under `YangMills.Hierarchy`
(120, with their generated constants: the structure `Hierarchy` itself and `Hierarchy.{Channel, Character, Clear,
Field, H, Mode, OperatorProductExpansion, Properties, Reconstructed, Tag, TraceTest, Track, Within, actor,
centeredTrace, characterBorel, characterCompact, characterMetric, characterSets, coefficient, continuation,
correlation, fieldAdd, fieldFinite, fieldSpace, finiteChannels, grouped, labels, phaseMeasure, project, selected,
theory, toLabel, traceTwo, weight, wickProfile}`), `YangMills.WilsonRegularity` (10, with its fields and
recursors) and `YangMills.JointExistence` (1). The 684 roots are Q39's 815 minus these 131.

Since no declaration is only-in-old, none of them is a dependency of anything kept.

## Raw output

Comparison (`/tmp/q42/compare-final.txt`, at the Lean files of `f11e294` and the map of `e3071a1`, MOVED-OUT lines
omitted):

```
old constants: 1294; new constants: 847 (684 ordinary = roots)
old ordinary constants with no image in the new tree (moved out of the Target): 380
ROOTS OK
export sizes: old 482144527 bytes, new 482144267 bytes
sha256: 548436fe070c2188 old, 48efef14f3fe13f7 new
old: 62268 declarations; new: 62268 declarations
exporter: old {'name': 'lean4export', 'version': '3.1.0'}, new {'name': 'lean4export', 'version': '3.1.0'}
identical after renaming: 62268
ONLY-IN-OLD (mapped name): 0
ONLY-IN-NEW: 0
DIFFERENT: 0
proof alias YangMills.Controls.sl._proof_1 -> YangMills.Controls.flatE._proof_1: identical in the old dump (type and value), merged
roots: 684 required, 0 missing
note: rename rule never used: ('prefix', 'YangMills.Clean.OPE.timePoint')
note: rename rule never used: ('prefix', 'YangMills.Clean.Candidate.connectedThreeCollinear')
note: rename rule never used: ('prefix', 'YangMills.Clean.Candidate.StressThreePointLawWith')
note: rename rule never used: ('prefix', 'YangMills.Clean.Candidate.StressThreePointLaw')
note: rename rule never used: ('prefix', 'YangMills.Clean.Candidate.not_stressThree_sign_mutant')
KERNEL_COMPARE PASS
```

Moved-out counts by old module: Challenge 131, OPEControls 5, NoBlindTrace 30, NoConstant 2, Doubling 84,
LatticeGap 10, ONModel 15, PMix 37, Rungs1to4 37, Rungs4to11 29.

Recompare at `7ea61cd`:

```
Build completed successfully (8666 jobs).
-rw-r--r-- 1 root root 482144267 Nov 28 11:16 /tmp/q42/final-new.ndjson
48efef14f3fe13f7
48efef14f3fe13f7
identical after renaming: 62268
ONLY-IN-OLD (mapped name): 0
ONLY-IN-NEW: 0
DIFFERENT: 0
roots: 684 required, 0 missing
KERNEL_COMPARE PASS
RECMP-RC=0
```

(No `TREE-DIFF` line: the compared tree equals the committed Lean files.)

Mutant A:

```
identical after renaming: 62266
DIFFERENT: 2
  YangMills.TwoLoopRunning
  YangMills.TwoLoopRunning._proof_3
KERNEL_COMPARE FAIL
MUTA-RC=1
96a7da618a5a4cc65a1c3c882ba27f0a8f90741731f4b714878d41945db3686f  YangMillsTarget/Ingredients.lean
RESTORED-IDENTICAL
Build completed successfully (8666 jobs).
```

Mutant B:

```
identical after renaming: 62265
DIFFERENT: 3
  YangMills.Controls.OrderOfLimits.blind_not_validIn
  YangMills.Controls.not_of_connected_zero
  YangMills.Controls.not_of_wick
KERNEL_COMPARE FAIL
```

Recheck summary (fresh clone, HEAD `7ea61cd`):

```
SCAN_STRICT_HITS=0
Build completed successfully (8666 jobs).
BUILD rc=0
sorry warnings (rebuild, cached): 0
MODULE YangMillsTarget.Wightman: 262 constants
MODULE YangMillsTarget.WilsonLattice: 69 constants
MODULE YangMillsTarget.Ingredients: 74 constants
MODULE YangMillsTarget.Continuation: 11 constants
MODULE YangMillsTarget.Statement: 112 constants
MODULE YangMillsTarget.Controls.TrivialAndFreeFail: 3 constants
MODULE YangMillsTarget.Controls.Support.ConstantLimit: 44 constants
MODULE YangMillsTarget.Controls.OrderOfLimits: 121 constants
MODULE YangMillsTarget.Controls.ConnectedGroups: 105 constants
MODULE YangMillsTarget.Controls.ShortDistance: 46 constants
MODULE YangMillsTarget: 0 constants
AXIOM_AUDIT constants=847 theorems=396 nonstandard=0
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
LC <each of the 10 modules> rc=0
LEANCHECKER_FAILS=0
```

(The `convergesVF_congr_needs_limit` line is wrapped across two lines by Lean's message formatter in the raw log; it
is joined here. The audit line `nonstandard=0` covers it independently.)

Earlier recheck at `e3071a1` (stopped by PID group after the scan): one broad hit,
`YangMillsTarget/Continuation.lean:5:Two pieces of notation used by ...`, a docstring; reworded in `7ea61cd`.

Snapshot:

```
check_identity: 10 mapped Lean files, 0 failures
scan_private: 0 hits
```

FINAL-Q42-I: PASS
