# Q27: clean-names pass on the Target, 2026-11-27 (branch `q27-clean-names`)

Object: the Lake package `ym-target/` (`YangMillsTarget`, 12 modules), the Target `MillenniumYangMills` and its
controls under outsider names and docstrings. Old side: the Target as on `main` at `18cb92b` (`decouple/`,
`targets/`; 17 modules, generated with the Q26 tool the private publishing tool `build_snapshot.py`, identity check 17/17).
`decouple/` and `targets/` are NOT changed on this branch: about 40 other files of the repository import
`YangMills.Clean.*` / `YangMills.Audit.*`, several in active work by other agents.

## Result: PASS

| Check | Result |
|---|---|
| kernel comparison (lean4export dumps of every ordinary constant of the new package, 802 roots, with every dependency, Mathlib included; old dump with the same roots under their old names) | PASS: 62,558 declarations in each dump, 62,558 identical after the rename map, 0 only-old, 0 only-new, 0 different, 802/802 roots present |
| mutant A: `51 / 121` -> `50 / 121` in `TwoLoopRunning` (new tree rebuilt, re-exported) | FAIL as required: exactly `YangMills.TwoLoopRunning` and `YangMills.TwoLoopRunning._proof_3` differ |
| mutant B: rename map with `not_of_connected_zero` and `not_of_wick` swapped (same dumps) | FAIL as required: `not_of_connected_zero`, `not_of_wick`, `OrderOfLimits.blind_not_validIn` differ |
| snapshot from the branch (the private publishing tool `sync.sh`, from the branch into a scratch directory): identity check, private-data scan | PASS: 12/12 IDENTICAL, 0 hits |
| source scan, strict and broad (`recheck_snapshot.sh`) on the 13 Lean files of the snapshot | PASS: 0 strict hits; 0 broad hits |
| `lake build` from a fresh clone of that snapshot (Mathlib from its cache) | PASS: 8668 jobs, rc 0, 0 `sorry`; one lint (`NoBlindTrace.lean`: unused variable `ho`, as before) |
| axiom audit of every constant of every `YangMillsTarget.*` module (`q27/AxAudit.lean`) | PASS: 982 constants, 438 theorems, 0 outside propext, Classical.choice, Quot.sound |
| `#print axioms` of `MillenniumYangMills`, `IsYangMills` and the 14 named controls (new names) | PASS: each `[propext, Classical.choice, Quot.sound]` |
| statement match of the connected-group controls (`example : SU2Connected := su2Connected`, `HypothesesSatisfiable`, `ConnectednessRestricts`) | PASS (compiled) |
| `leanchecker`, one call per module (12) | PASS: rc 0 each |
| files on the build machine = local snapshot files | PASS (sha256 of the 12 module files) |
| `python3 tools/check_copies.py` (bridge copies unchanged; new entries for the upstream files in `ym-target/`) | PASS: all copies identical |

## The guarantee and its method (Level 1)

Method: **lean4export** (github.com/leanprover/lean4export, tag `v4.32.0`, export format 3.1.0), built on the
Codespace for the project's toolchain. Scripts on the branch:

* `tools/kernel-compare/ListConsts.lean`: lists the constants of every `YangMillsTarget.*` module of a built tree.
* `tools/kernel-compare/roots.py`: roots = every ordinary (non-internal) constant of the NEW package; their old
  names by inverting the rename map on the old tree's constants (fails if a new constant has no preimage or the
  map is not injective); lists the old constants with no image (moved out).
* `tools/compare_kernel.py`: reads both NDJSON dumps, reduces every name, level and expression to a SHA-256 Merkle
  digest of a canonical serialization (constant names mapped through the rename map on the old side), and every
  declaration to a digest of all its fields (kind, name, universe parameters, type, value, hints, safety, `all`,
  inductive data, constructors, recursor rules). PASS iff the two sets of declarations are equal, digest by digest.
* `tools/kernel-compare/run_compare.sh`: the whole procedure on two built trees.
* `tools/kernel-compare/q27-renames.json`: the rename map.

What it shows: the export of the new package's constants and all their dependencies is the export of the old
constants with constant names renamed, nothing else; this covers `MillenniumYangMills` with its whole closure
(39,974 constants in the old inventory) and the statement AND proof of every control theorem. Since no
declaration appears only in the old dump, none of the 211 old constants that are not in the new package is a
dependency of anything kept.

One normalization, found by the first run and stated in the script: binder names are compared after erasing
Lean's hygiene suffixes (`x._@.<Module>.<hash>._hyg.N` -> `x`). The suffix names the module and a per-file hash,
so it changes when a declaration moves to another file (the first run differed in 21 declarations, all and only
in such suffixes: `holonomy`, `displacement`, the `mk.inj`/`noConfusionType` of the three structures moved to
`Ingredients`, `TraceVariance`, and controls whose terms contain them). Bound variables are de Bruijn indices; binder
names play no part in the kernel's definitional equality. The user-visible binder names are still compared.

Not covered by this check: docstrings and comments (not kernel data; reviewed by reading, see below).

## Rename map (old -> new; prefix rules, a prefix matches the name or the name followed by `.`)

| old | new | reason |
|---|---|---|
| `YangMills.Clean.{Candidate, LatticeOrigin, IsYangMills, MillenniumYangMills}` (+ everything under them) | `YangMills.{…}` | "Clean" was a working label (the cleaned-up statement); the statement now sits beside the upstream definitions |
| `YangMills.Clean.{not_of_connected_zero, not_of_wick, finrank_pos_of_isSimple}` | `YangMills.Controls.{…}` | controls, not part of the statement |
| `YangMills.Audit.*` (ConstantLimit, NoConstant, NoBlindTrace) | `YangMills.Controls.*` | "Audit" was the audit of the OpenAI statement; these are support lemmas of the controls |
| `YangMills.O2.*` | `YangMills.Controls.OrderOfLimits.*` | "O2" was the working name of the order-of-limits change |
| `YangMills.O2.orders_differ'` | `YangMills.Controls.OrderOfLimits.orders_differ_converse` | says what it is |
| `YangMills.Targets.TargetV2Controls.*` | `YangMills.Controls.ConnectedGroups.*` | "Target v2" is history |
| `…TargetV2Controls.V2NonVacuous`, `v2NonVacuous` | `…ConnectedGroups.HypothesesSatisfiable`, `hypothesesSatisfiable` | says what is non-vacuous |
| `…TargetV2Controls.V2Restricts`, `v2Restricts` | `…ConnectedGroups.ConnectednessRestricts`, `connectednessRestricts` | idem |
| `YangMills.PMix.IsSU` | `YangMills.Controls.ConnectedGroups.IsSU` | same body, now beside the controls that use it |

Unchanged: everything in the upstream files (`Theory`, `Lattice`, `Challenge`) and the definitions kept from
`StrongSpec`/`StrongSpec2` (`GaugeGroup.traceForm`, `GaugeGroup.OrthonormalFrame`, `OrthonormalFrame.casimir`,
`WickPolynomial`, `wickMonomials`, `TwoLoopRunning`, `holonomy`, `displacement`, `LoopPolynomial`,
`LoopPolynomial.eval`, `Hierarchy.TraceVariance`).

Structures: no structure, inductive or class got a new SHORT name. Structures inside a renamed namespace changed
their full name with it (`YangMills.Clean.Candidate` -> `YangMills.Candidate`, and likewise `Candidate.QFTAxioms`,
`LatticeOrigin`, `LatticeOrigin.ValidIn`, `IsYangMills`, `O2.ValidTorusOnly`, `O2.IsYangMillsTorusOnly`,
`O2.ValidMixed`); the kernel comparison covers them with all their generated constants (`mk`, `rec`, `casesOn`,
projections, `noConfusion`, `injEq`, ...), which is why no Level 2 equivalence proof was needed. This reading of
"do not rename structures" is the session's to confirm (see the report).

Modules (new layout = published layout): `Theory`, `Lattice`, `Challenge` (upstream), `Ingredients` (new; replaces
`Rungs1to4`, `Rungs4to11`), `Statement`, `Controls/Negative`, `Controls/Support/{ConstantLimit, NoConstant,
NoBlindTrace}`, `Controls/OrderOfLimits`, `Controls/ConnectedGroupsSpec`, `Controls/ConnectedGroups`.
`OtherTargets/*` (PMix, Doubling, LatticeGap, ONModel) dropped.

## Moved out of the Target (211 old constants; they stay in `decouple/` and `targets/`, which are not in the new mapping)

* From `StrongSpec`/`StrongSpec2` (the Ladder): the rungs `StrongExistence`, `StrongExistence2`, `3a`–`3e`, `4`,
  `4plus`, `5`–`11` and their implications, `Hierarchy.{PhaseReconstructed, TraceIsActionDensity,
  TraceLimitIsActionDensity, renormalizedDensity, traceAt, traceCumulant4, TraceInteracting, sel, WardTranslation,
  window_exists, TraceIsWardTrace, Multilinear, TraceHermitian, TraceNotWickOfFree, AllFieldsAreLoops, MassGap}`,
  `OneLoopRunning`, `actionDensity`, `WilsonFamily.{withInsertion, converges_withInsertion_self, withLoops,
  loopExpectation}`, `wickCorrelation`, `Lattice5`, `Good6`, `Universal`, `rectangle`, `AreaLaw`,
  `GaugeGroup.CentreActs` (65 ordinary constants with their generated ones).
* All of `PMixSpec`, `DoublingSpec`, `YMGapSpec`, `ONSpec` except `IsSU` (146).
* Kept although Ladder-side: `Hierarchy.TraceVariance` (rung 3e), because the controls `constant_blocked`,
  `factorized_blocked`, `no_blind_trace` use it; it moved into `Controls/Support/NoConstant.lean`.

## IsSU / OtherTargets

`IsSU` is referenced by the reviewed control statement `SU2Connected`. It is now defined in
`Controls/ConnectedGroupsSpec.lean` with the same body; the kernel comparison shows `YangMills.PMix.IsSU` ->
`YangMills.Controls.ConnectedGroups.IsSU` is the only change. `ConnectedGroupsSpec` imports only `Theory`, so the
four unreviewed draft specs are no longer in the snapshot. The three control Props are unchanged in body; two of
them have new names (`HypothesesSatisfiable`, `ConnectednessRestricts`), which is a name change of reviewed
statements: for the user's approval.

## Docstrings

Rewritten for outsiders in `Statement`, `Ingredients` (new), `Controls/*`: no dates, session history, review
item labels, commit hashes or working paths (`decouple/`, `targets/`, `lattice/`, `bridge/`); review notes are
referred to as "the review notes in `notes/`". Every caveat of the old header is kept (Known gaps: construction
route, exact constants, improvement terms, no higher orders of perturbation theory, finitely many free fields,
amplitude to recheck, rotation Ward identity / spins / operator content, universality and uniqueness not asked,
θ = 0; the order-of-limits caveat that a polynomial converging only in the other order is not covered;
"Not yet reviewed by an outside expert"). History lives in the snapshot's CHANGELOG (new section "Names").
The upstream files are unchanged (`tools/check_copies.py`, import lines ignored for `Lattice`, `Challenge`).

## Tooling (outside the repository, not a git repo)

the private publishing tools [path redacted]: `mapping.json` (sources `ym-target/`, `srcroot` so module names are paths and imports
are unchanged), `build_snapshot.py` / `check_identity.py` (module map keyed by source module name), `sync.sh`
(takes REV and DST; refuses the snapshot repository unless `Q27_ALLOW_SNAPSHOT=1`), `AxAudit.lean` (new names),
`overlay/` (README layout, CHANGELOG "Names" section, TRANSPARENCY note). the earlier `sync.sh` and its
files are unchanged. Nothing was written to the snapshot repository; nothing pushed there.

## Environment and procedure

* GitHub Codespace [name redacted] (free quota), 4 cores, 15 GB; Lean v4.32.0, Mathlib `81a5d257`; everything under `/tmp/q27`;
  every lake/lean command under `flock /tmp/ym-build.lock`, detached; stopped at the end.
* Old tree: `build_snapshot.py` of `main` `18cb92b`; built from scratch (8673 jobs). New tree: `ym-target/` at
  branch commit `a904562`; built (8668 jobs). lean4export `v4.32.0` built in `/tmp/q27/lean4export`.
* Dumps: old 483,932,943 bytes (sha256 `4dd4ef3c41190918…`), new 483,932,768 bytes (`a6d1aede8ce05724…`).
* Recheck: snapshot of the branch generated locally (`q27/sync.sh`), committed in a scratch git repo
  (`c3f0ccc`, never pushed), sent as a git bundle, cloned fresh on the Codespace, `q27/recheck_snapshot.sh`.
* Lean files of the branch unchanged after `a904562` (later commits: this log only).

## Raw output (comparison, mutants; recheck summary)

```
== kernel compare (real)
old constants: 1233; new constants: 982 (802 ordinary = roots)
old ordinary constants with no image in the new tree (moved out of the Target): 211
ROOTS OK
old: 62558 declarations; new: 62558 declarations
exporter: old {'name': 'lean4export', 'version': '3.1.0'}, new {'name': 'lean4export', 'version': '3.1.0'}
identical after renaming: 62558
ONLY-IN-OLD (mapped name): 0
ONLY-IN-NEW: 0
DIFFERENT: 0
roots: 802 required, 0 missing
KERNEL_COMPARE PASS
== mutant A: 51/121 -> 50/121 in TwoLoopRunning (Ingredients)
<     |C.beta N p - s * L - 51 / 121 * s * Real.log L| ≤ K
>     |C.beta N p - s * L - 50 / 121 * s * Real.log L| ≤ K
BUILD_MUT rc=0
identical after renaming: 62556
DIFFERENT: 2
  YangMills.TwoLoopRunning
  YangMills.TwoLoopRunning._proof_3
KERNEL_COMPARE FAIL
RESTORED rc=0
== mutant B: rename map with two control names swapped
DIFFERENT: 3
  YangMills.Controls.OrderOfLimits.blind_not_validIn
  YangMills.Controls.not_of_connected_zero
  YangMills.Controls.not_of_wick
KERNEL_COMPARE FAIL
== fresh clone recheck
clone HEAD c3f0ccc0f7c8683577a069d21d00885491266dbf
modules: 12 + root YangMillsTarget
SCAN_STRICT_HITS=0
Build completed successfully (8668 jobs).
BUILD rc=0
sorry warnings (rebuild, cached): 0
AXIOM_AUDIT constants=982 theorems=438 nonstandard=0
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
LC YangMillsTarget.Challenge rc=0
LC YangMillsTarget.Controls.ConnectedGroups rc=0
LC YangMillsTarget.Controls.ConnectedGroupsSpec rc=0
LC YangMillsTarget.Controls.Negative rc=0
LC YangMillsTarget.Controls.OrderOfLimits rc=0
LC YangMillsTarget.Controls.Support.ConstantLimit rc=0
LC YangMillsTarget.Controls.Support.NoBlindTrace rc=0
LC YangMillsTarget.Controls.Support.NoConstant rc=0
LC YangMillsTarget.Ingredients rc=0
LC YangMillsTarget.Lattice rc=0
LC YangMillsTarget.Statement rc=0
LC YangMillsTarget.Theory rc=0
LEANCHECKER_FAILS=0
RECHECK_DONE
```
(`convergesVF_congr_needs_limit`'s axiom list is printed over three lines in the raw output; joined here.)

## Proposals (not implemented)

* Structure short names (would make new types; Level 2 or a new kernel comparison): `Candidate` -> `CandidateTheory`
  or `QFTCandidate`; `LatticeOrigin` -> `WilsonLatticeOrigin`. Def names in the statement: `Candidate.S` ->
  `euclidean`, `LatticeOrigin.alone`/`aloneV`/`extendV` -> `single`/`singleVol`/`extendedVol`. All doable with
  the same tool (add rules to the map).
* `Controls/Support/NoConstant.lean` and most of `NoBlindTrace.lean` are controls on the UPSTREAM statement
  (`Hierarchy`), not on `IsYangMills`; `OrderOfLimits` uses only `all_sep`, `bumpTest` (+ its lemmas),
  `timePair_separated` from them. Moving those few lemmas into `ConstantLimit` would drop `TraceVariance`,
  `constant_blocked`, `factorized_blocked`, `no_blind_trace` from the Target.
* Migrating the rest of the repository to the new names would remove the duplicate; until then rerun the kernel
  comparison after any change on either side (a cheap local text check could flag drift earlier).

## v4 update (Target v4, 2026-11-27)

Branch `q27-clean-names`, after merging main `21171da` (Target v4: the stress-tensor two-point law and the NLO trace
law in Part C). `decouple/` and `targets/` on the branch are identical to main's.

### What changed in ym-target (no change of mathematical content)

* `Statement.lean`: new definitions `YangMills.ShortDistance.{inversionTime, kron, ttStructure}` (main:
  `YangMills.Clean.OPE.*`), `YangMills.Candidate.{connectedPair, TraceNLOLawWith}`; the two new conjuncts of
  `StressAndInteraction`; Part C header, status line and known-gaps bullets in outsider wording.
* New `Controls/ShortDistance.lean` (port of `decouple/OPEControls.lean`, namespace `YangMills.Controls.ShortDistance`):
  controls of the two laws; the strengthening section with "Pre" (the previous version of the Target) renamed
  "Base" (`StressAndInteractionBase`, `IsYangMillsBase`, `MillenniumYangMillsBase`, `IsYangMills.toBase`,
  `millennium_imp_base`); the law-3 proposal under `.Proposal`, headed NOT PART OF THE TARGET.
* Root module imports it; README lists `YangMills.Clean.OPE.*` among the old names.
* `tools/kernel-compare/q27-renames.json`: +38 prefix rules (54 in all), listed in the file.
  **For the session to confirm:** `IsYangMillsPre` -> `IsYangMillsBase` (and the other Pre -> Base names). These
  are control-file structures, not reviewed statements, but the name is new.

### Method notes

* Built in this cloud container (elan, `lake exe cache get`), not on the Codespace. Lean v4.32.0, Mathlib `81a5d257`.
* The old tree is built from main's 18 files (`decouple/`: PublicTheory, PublicWilson, ChallengeSpec, StrongSpec,
  StrongSpec2, NoConstant, ConstantLimit, NoBlindTrace, IsYangMills, IsYangMillsControls, O2Controls, OPEControls;
  `targets/`: ONSpec, YMGapSpec, DoublingSpec, PMixSpec, TargetV2ControlsSpec, TargetV2Controls) with their imports
  rewritten, and not by build_snapshot.py. The Mathlib packages are hardlinked from the new tree.
* lean4export v4.32.0 (exporter 3.1.0); roots = every ordinary constant of the new package (853).
* Mutant B reuses the real dumps with a swapped map. Mutant A rebuilds the new tree with the edit, compares, then
  restores the file and rebuilds; the restored file is byte-identical to the repository's.

### Kernel comparison (old = main's decouple/targets, new = ym-target)

```
old constants: 1294; new constants: 1043 (853 ordinary = roots)
old ordinary constants with no image in the new tree (moved out of the Target): 211
ROOTS OK
export sizes: old 485639816 bytes, new 485641328 bytes
exporter: old {'name': 'lean4export', 'version': '3.1.0'}, new {'name': 'lean4export', 'version': '3.1.0'}
old: 62641 declarations; new: 62641 declarations
identical after renaming: 62641
ONLY-IN-OLD (mapped name): 0
ONLY-IN-NEW: 0
DIFFERENT: 0
roots: 853 required, 0 missing
KERNEL_COMPARE PASS
```

### Mutant A (51/121 -> 50/121 in `TwoLoopRunning`, Ingredients.lean): must FAIL

```
<     |C.beta N p - s * L - 51 / 121 * s * Real.log L| ≤ K
>     |C.beta N p - s * L - 50 / 121 * s * Real.log L| ≤ K
BUILD_MUT rc=0
identical after renaming: 62639
ONLY-IN-OLD (mapped name): 0
ONLY-IN-NEW: 0
DIFFERENT: 2
  YangMills.TwoLoopRunning
  YangMills.TwoLoopRunning._proof_3
roots: 853 required, 0 missing
KERNEL_COMPARE FAIL
RESTORED rc=0
RESTORED_IDENTICAL
```

### Mutant B (swap the not_of_connected_zero <-> not_of_wick rules): must FAIL

```
identical after renaming: 62638
ONLY-IN-OLD (mapped name): 0
ONLY-IN-NEW: 0
DIFFERENT: 3
  YangMills.Controls.OrderOfLimits.blind_not_validIn
  YangMills.Controls.not_of_connected_zero
  YangMills.Controls.not_of_wick
roots: 853 required, 0 missing
KERNEL_COMPARE FAIL
```

### Recheck of ym-target from a fresh clone

Fresh clone of `q27-clean-names` at `1857911` (`18579119354babe7dc95f921d5c94a55cff15f57`) into an empty directory;
Mathlib packages hardlinked from the earlier build (same manifest), not fetched again.

Source scan (pattern of tools/recheck.sh plus `debug.skipKernelTC`/`ofReduceBool`; `set_option` other than
autoImplicit/maxHeartbeats):
```
SCAN ym-target/YangMillsTarget/Controls/ShortDistance.lean:256:/-- **Strengthening.** `IsYangMills` implies the previous `IsYangMills`: the two laws admit no new witness. -/
SCAN_HITS=1
```
The one hit is the English word "admit" in a docstring, not the tactic: no sorry/admit/axiom/native_decide, no
kernel-skipping option.

```
modules: 13 + root YangMillsTarget
BUILD rc=0
Build completed successfully (8669 jobs).
sorry warnings: 0
AXIOM_AUDIT constants=1043 theorems=480 nonstandard=0
```
(The audit runs `collectAxioms` on every constant of every `YangMillsTarget.*` module: 853 ordinary + 190 internal =
1043, the same count as the kernel comparison.)

`#print axioms` (43 names):
```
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
'YangMills.Controls.ShortDistance.ttStructure_tt' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.ttStructure_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.ttStructure_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.ttStructure_offdiag' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.ttStructure_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.partC_tt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.stressTwoPoint_amplitude_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.not_stressTwoPoint_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.stressTwoPoint_half_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.stressTwoPoint_256_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.not_stressTwoPoint_of_connected_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.not_partC_of_connectedPair_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceNLO_coeff_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceAmplitude_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceNLO_half_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceNLO_sign_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceNLO_zero_mutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.tendsto_log_inv_nhdsGT' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.tendsto_loglog_div_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.traceNLO_imp_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.not_traceNLO_of_connected_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.connectedPair_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.StressAndInteraction.toBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.StressAndInteraction.leading_of_nlo' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.IsYangMills.toBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.millennium_imp_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Controls.ShortDistance.Proposal.not_stressThree_sign_mutant' depends on axioms: [propext, Classical.choice, Quot.sound] 
```
Every line is `[propext, Classical.choice, Quot.sound]`.

leanchecker, one module per call:
```
LC YangMillsTarget.Challenge rc=0
LC YangMillsTarget.Controls.ConnectedGroups rc=0
LC YangMillsTarget.Controls.ConnectedGroupsSpec rc=0
LC YangMillsTarget.Controls.Negative rc=0
LC YangMillsTarget.Controls.OrderOfLimits rc=0
LC YangMillsTarget.Controls.ShortDistance rc=0
LC YangMillsTarget.Controls.Support.ConstantLimit rc=0
LC YangMillsTarget.Controls.Support.NoBlindTrace rc=0
LC YangMillsTarget.Controls.Support.NoConstant rc=0
LC YangMillsTarget.Ingredients rc=0
LC YangMillsTarget.Lattice rc=0
LC YangMillsTarget.Statement rc=0
LC YangMillsTarget.Theory rc=0
LC YangMillsTarget rc=137
```
The root module `YangMillsTarget` (rc=137) was killed by the container's out-of-memory killer (leanchecker reached
13.5 GB, on a second attempt alone as well); it is an import-only file that declares 0 constants (ListConsts: no
`CONST`/`INTERNAL` line in module `YangMillsTarget`), so every one of the 1043 constants was checked by the 13
per-module runs, all rc=0. To finish that one call on a larger machine: `lake env leanchecker YangMillsTarget`.

```
$ python3 tools/check_copies.py
ok       bridge/PublicTheory.lean  <-  decouple/PublicTheory.lean
ok       bridge/PublicWilson.lean  <-  decouple/PublicWilson.lean
ok       bridge/ChallengeSpec.lean  <-  decouple/ChallengeSpec.lean
ok       bridge/StrongSpec.lean  <-  decouple/StrongSpec.lean
ok       bridge/StrongSpec2.lean  <-  decouple/StrongSpec2.lean
ok       bridge/IsYangMills.lean  <-  decouple/IsYangMills.lean
ok       ym-target/YangMillsTarget/Theory.lean  <-  decouple/PublicTheory.lean
ok       ym-target/YangMillsTarget/Lattice.lean  <-  decouple/PublicWilson.lean  (import lines ignored)
ok       ym-target/YangMillsTarget/Challenge.lean  <-  decouple/ChallengeSpec.lean  (import lines ignored)
ok       physlib-bridge/PublicTheory.lean  <-  decouple/PublicTheory.lean
ok       oai-bridge/ONSpec.lean  <-  targets/ONSpec.lean
ok       oai-bridge/ONFreeSpec.lean  <-  targets/ONFreeSpec.lean
ok       oai-bridge/OAI/Probability/ClassicalON/Model.lean  <-  github:openai/math@4eaee87548250b2682affda7d05d947c05554bae:lean/OAI/Probability/ClassicalON/Model.lean
all copies identical
```

FINAL-V4: PASS (all 13 declaring modules pass leanchecker; the import-only root module ran out of memory in this container, see above)
