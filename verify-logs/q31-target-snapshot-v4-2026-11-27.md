# Q31: Recheck of the Target snapshot v4 (commit e51d69b), 2026-11-27

Object: branch `snapshot-v4` of the audit repository, commit `e51d69b51ac0fc19425e63a1b7814ba29d7393eb`
("Target-only snapshot (Target v4, 2026-11-27) ..."): the standalone Lake package `YangMillsTarget` (13 modules plus
the root module), notes and logs. Checked as an outsider would: fresh clone, scripts from `.recheck/` on branch
`snapshot-v4-tools` (`recheck_snapshot.sh`, `AxAudit.lean`; not part of the snapshot). No file of the snapshot was
edited.

## Result

| Check | Result |
|---|---|
| fresh clone, HEAD, clean tree | PASS: `git clone --branch snapshot-v4 --single-branch` into `/tmp/snapclone`, HEAD `e51d69b51ac0fc19425e63a1b7814ba29d7393eb`, `git status` clean |
| source scan, strict (`sorry admit axiom native_decide implemented_by extern unsafe` as words; `set_option` other than `autoImplicit false` / `maxHeartbeats N`) | **FAIL by the script's rule ("any hit fails"): 1 hit**, `YangMillsTarget/Controls/ShortDistance.lean:257`, the English word "admit" in a docstring (`... the two laws admit no new witness. -/`). It is not the tactic: the line is inside `/-- ... -/`; the build reports 0 `sorry`; the axiom audit finds no `sorryAx`. No other strict hit, no `set_option` hit. The snapshot's own `verify-logs/q27-clean-names-2026-11-27.md` already reports this same docstring hit (at line 256 of the pre-snapshot file) from a recheck of the 13-module tree |
| source scan, broad (`opaque partial macro elab syntax notation macro_rules run_cmd run_elab #eval debug`) | 0 hits |
| `lake exe cache get` | PASS: Mathlib cache, 8639 files downloaded and decompressed |
| `lake build` | PASS: `Build completed successfully (8669 jobs)`, rc 0; one lint warning (`NoBlindTrace.lean:422:78` unused variable `ho`); 0 `declaration uses 'sorry'` |
| axiom audit, every constant of every `YangMillsTarget.*` module | PASS: `AXIOM_AUDIT constants=1043 theorems=480 nonstandard=0`; 370 non-internal theorems listed below, each within `[propext, Classical.choice, Quot.sound]` |
| `#print axioms` of `MillenniumYangMills`, `IsYangMills` and the named controls (23 items) | PASS: each `[propext, Classical.choice, Quot.sound]` |
| `leanchecker`, one call per module (13) | PASS: rc 0 each, `LEANCHECKER_FAILS=0` |
| sha256 of every file of the clone (excluding `.git`, `.lake`) | 54 files = exactly `git ls-files` of e51d69b; tracked files unchanged after the run (`git diff --quiet HEAD`); `sha256sum -c` re-run after the build OK. List below |

Verdict: every check passes except the strict source scan, which fails under its own any-hit rule on one word in
a docstring. Changing that docstring's wording, or a scan that skips comments, would make it pass. This recheck
reports the scan's verdict as the script states it.

## Environment

* Cloud container, Linux x86_64, 4 cores, 15 GB RAM.
* elan installed with the official `elan-init.sh` (`-y --default-toolchain none`, from the leanprover/elan
  repository). Toolchain from `lean-toolchain`: `Lean (version 4.32.0, x86_64-unknown-linux-gnu, commit
  8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release)`.
* Command: `bash .recheck/recheck_snapshot.sh /tmp/snapclone $PWD/.recheck/AxAudit.lean > /tmp/recheck.out 2>&1`,
  exit 0 (`RECHECK_DONE`). The script exits non-zero only on a build failure; a strict-scan hit is reported as
  `SCAN_STRICT_HITS=1` and the run continues.
* Files the script writes in the clone (untracked, not part of the snapshot): `AxAudit.lean`, `ax.out`, `lc.out`,
  and `.lake/`.

## Script output (`/tmp/recheck.out`)

The progress lines of `lake exe cache get` (terminal control codes) are cut to the final counts. The build output
is the script's `tail -25`. Nothing else is cut.

```
== env 2026-11-27T22:27:17Z
Linux x86_64
4
clone HEAD e51d69b51ac0fc19425e63a1b7814ba29d7393eb
modules: 13 + root YangMillsTarget
== source scan (strict: any hit fails)
STRICT YangMillsTarget/Controls/ShortDistance.lean:257:/-- **Strengthening.** `IsYangMills` implies the previous `IsYangMills`: the two laws admit no new witness. -/
== source scan (broad: listed for inspection; words may occur in comments)
SCAN_STRICT_HITS=1
== build

[cache get progress output trimmed: 8639/8639 files downloaded]
Decompressed 8639 file(s)
Already decompressed 8639 file(s)
✔ [8655/8669] Built YangMillsTarget.Theory (6.6s)
✔ [8656/8669] Built YangMillsTarget.Controls.ConnectedGroupsSpec (3.3s)
✔ [8657/8669] Built YangMillsTarget.Lattice (4.4s)
✔ [8658/8669] Built YangMillsTarget.Challenge (6.2s)
✔ [8659/8669] Built YangMillsTarget.Ingredients (6.7s)
✔ [8660/8669] Built YangMillsTarget.Controls.ConnectedGroups (15s)
ℹ [8661/8669] Built YangMillsTarget.Controls.Support.NoConstant (8.8s)
info: YangMillsTarget/Controls/Support/NoConstant.lean:176:0: 'YangMills.Controls.constant_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [8662/8669] Built YangMillsTarget.Statement (5.7s)
✔ [8663/8669] Built YangMillsTarget.Controls.Negative (4.3s)
✔ [8664/8669] Built YangMillsTarget.Controls.Support.ConstantLimit (17s)
✔ [8665/8669] Built YangMillsTarget.Controls.ShortDistance (6.0s)
⚠ [8666/8669] Built YangMillsTarget.Controls.Support.NoBlindTrace (15s)
warning: YangMillsTarget/Controls/Support/NoBlindTrace.lean:422:78: Variable name `ho` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
info: YangMillsTarget/Controls/Support/NoBlindTrace.lean:547:0: 'YangMills.Controls.no_blind_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [8667/8669] Built YangMillsTarget.Controls.OrderOfLimits (14s)
✔ [8668/8669] Built YangMillsTarget (3.3s)
Build completed successfully (8669 jobs).
BUILD rc=0
sorry warnings (rebuild, cached): 0
== axioms
AXIOMS rc=0
MODULE YangMillsTarget.Theory: 262 constants
MODULE YangMillsTarget.Lattice: 69 constants
MODULE YangMillsTarget.Challenge: 158 constants
MODULE YangMillsTarget.Ingredients: 74 constants
MODULE YangMillsTarget.Statement: 112 constants
MODULE YangMillsTarget.Controls.Negative: 3 constants
MODULE YangMillsTarget.Controls.Support.ConstantLimit: 32 constants
MODULE YangMillsTarget.Controls.Support.NoConstant: 5 constants
MODULE YangMillsTarget.Controls.Support.NoBlindTrace: 49 constants
MODULE YangMillsTarget.Controls.OrderOfLimits: 121 constants
MODULE YangMillsTarget.Controls.ConnectedGroupsSpec: 4 constants
MODULE YangMillsTarget.Controls.ConnectedGroups: 101 constants
MODULE YangMillsTarget.Controls.ShortDistance: 53 constants
MODULE YangMillsTarget: 0 constants
AXIOM_AUDIT constants=1043 theorems=480 nonstandard=0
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
'YangMills.Controls.OrderOfLimits.convergesVF_congr_needs_limit' depends on axioms: [propext,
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
theorems listed: 370
== leanchecker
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
LEANCHECKER_FAILS=0
RECHECK_DONE
```

## Axiom audit (`ax.out`, every line; multi-line messages joined)

```
MODULE YangMillsTarget.Theory: 262 constants
AX YangMillsTarget.Theory YangMills.FieldSystem.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W2.vacuumInvariant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.empty: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.intersection: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.identityCoordinates: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.translationCompatibility: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W2.fieldCovariance: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.univ: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.selfAdjoint: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W0.positiveEnergy: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldLabels.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W2.labelComposition: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.TranslationAction.unitary: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W2.labelIdentity: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.unitary: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldSystem.DomainAxioms.cyclicVacuum: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.Axioms.w1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.pullback: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.Axioms.w3: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.finite: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.HilbertSpace.completeSpace: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.countablyAdditive: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W3.locality: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldLabels.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldSystem.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W0.uniqueVacuum: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldSystem.DomainAxioms.tempered: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.Axioms.w2: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.GaugeGroup.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.TranslationAction.add: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldSystem.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.diagonalIdentity: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldLabels.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.GaugeGroup.imageClosed: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.translationCoordinates: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.TranslationAction.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.HilbertSpace.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.GaugeGroup.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W2.domainInvariant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.Axioms.w0: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.productCoordinates: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.TranslationAction.stronglyContinuous: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldSystem.DomainAxioms.denseDomain: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.stronglyContinuous: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W0.spectralRepresentation: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.TranslationAction.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.HilbertSpace.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.HilbertSpace.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.GaugeGroup.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.composition: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W1.domain: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.translationAdd: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.W1.adjoint: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.GaugeGroup.generates: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.EnergyMomentumMeasure.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.WightmanTheory.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.translationZero: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.TranslationAction.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.FieldSystem.DomainAxioms.normalizedVacuum: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.PoincareAction.identity: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Theory YangMills.TranslationAction.identity: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Lattice: 69 constants
AX YangMillsTarget.Lattice YangMills.WilsonFamily.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Lattice YangMills.LimitOrder.volumeFirst.sizeOf_spec: []
AX YangMillsTarget.Lattice YangMills.GaugeGroup.instBorelSpaceSubtypeMatrixFinHAddNatNOfNatComplexMemSubmonoidUnitaryRepresentationSubgroupImage: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Lattice YangMills.WilsonFamily.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Lattice YangMills.WilsonFamily.denominatorStrict: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Lattice YangMills.WilsonFamily.probability: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Lattice YangMills.LimitOrder.torusFirst.sizeOf_spec: []
AX YangMillsTarget.Lattice YangMills.WilsonFamily.invariantHaar: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Lattice YangMills.WilsonFamily.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Lattice YangMills.WilsonFamily.periodStrict: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Challenge: 158 constants
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.injective: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.OperatorProductExpansion.remainder: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.WilsonRegularity.continuous: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.root: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.normalized: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.characterBorel: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.faithful: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.permutation: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.axioms: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Properties.ope: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Track.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.characterCompact: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.covers: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.characterContinuity: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.TraceTest.centered: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.WilsonRegularity.running: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Mode.continuous: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Properties.wilson: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Properties.reconstruction: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.represents: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Mode.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Track.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.analytic: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.WilsonRegularity.localSupport: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Track.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Properties.nonfree: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Mode.homogeneous: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.WilsonRegularity.invariant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.TraceTest.amplitudePositive: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Mode.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.TraceTest.shortDistance: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.fieldFinite: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.OperatorProductExpansion.coefficients: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Mode.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.smooth: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.TraceTest.excludes: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.fullSupport: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.mixture: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.boundary: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Challenge YangMills.Hierarchy.Reconstructed.acts: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Ingredients: 74 constants
AX YangMillsTarget.Ingredients YangMills.GaugeGroup.OrthonormalFrame.spans: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.WickPolynomial.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.WickPolynomial.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.GaugeGroup.OrthonormalFrame.orthonormal: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.LoopPolynomial.closed: [propext]
AX YangMillsTarget.Ingredients YangMills.GaugeGroup.OrthonormalFrame.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.GaugeGroup.OrthonormalFrame.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.LoopPolynomial.mk.sizeOf_spec: [propext]
AX YangMillsTarget.Ingredients YangMills.GaugeGroup.OrthonormalFrame.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.LoopPolynomial.mk.injEq: [propext]
AX YangMillsTarget.Ingredients YangMills.GaugeGroup.OrthonormalFrame.mem: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.WickPolynomial.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Ingredients YangMills.LoopPolynomial.mk.inj: [propext]
MODULE YangMillsTarget.Statement: 112 constants
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.continuationContinuous: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.probability: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.ValidIn.spans: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.boundary: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.betaVolume: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.IsYangMills.physics: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.faithful: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.ValidIn.closed: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.multilinear: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.mk.injEq: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.ratio: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.ValidIn.twoLoop: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.IsYangMills.lattice: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.mk.inj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.analytic: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.boundaryIntegrable: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.ValidIn.converges: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.IsYangMills.qft: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.root: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.symmetric: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.denominatorStrict: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.smooth: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.mk.sizeOf_spec: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.wightman: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.LatticeOrigin.invariantHaar: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Statement YangMills.Candidate.QFTAxioms.continuationBound: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Controls.Negative: 3 constants
AX YangMillsTarget.Controls.Negative YangMills.Controls.finrank_pos_of_isSimple: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Negative YangMills.Controls.not_of_wick: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Negative YangMills.Controls.not_of_connected_zero: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Controls.Support.ConstantLimit: 32 constants
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.unflat_preserving: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.constant_limit: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.unflat_apply: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.riemann: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.riemann_test: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.finiteMoment_const: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.wilsonEnergy_bound: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.eventually_suitable: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.pmul_cast: [propext]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.mem_lat: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.constant_converges: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.unflat_continuous: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.wilsonEnergy_measurable: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.wilsonLaw_prob: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.trace_bound: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.pt.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.pt_bijective: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.ConstantLimit YangMills.Controls.lattice_sum: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Controls.Support.NoConstant: 5 constants
AX YangMillsTarget.Controls.Support.NoConstant YangMills.Hierarchy.timePair.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoConstant YangMills.Controls.timePair_separated: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoConstant YangMills.Controls.factorized_blocked: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoConstant YangMills.Controls.constant_blocked: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Controls.Support.NoBlindTrace: 49 constants
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.join_sep: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.finiteMoment_blind: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.join.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.limit_tensor: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.bumpTest_center: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.weighted_apply: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.tsupport_weighted: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.integral_tensor: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.fin_sums: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.tensor_apply: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.no_blind_trace: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.tsupport_tensor: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.test_mul: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.tsupport_tensor_subset: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.tensor.congr_simp: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.join_sl: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.weighted.congr_simp: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.zero_off_carrier: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.bumpTest_real: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.join_continuous: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.smear_tensor: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.bumpTest_tsupport: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.factorizes: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.lattice_tensor: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.sl_apply: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.carrier_compact: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.all_sep: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.jensen_tight: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.Support.NoBlindTrace YangMills.Controls.timePair_continuous: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Controls.OrderOfLimits: 121 constants
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.ValidTorusOnly.spans: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesVF_congr_needs_limit: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.spacingAlong_id: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.eq_of_integrals: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.unique_volumeFirst: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.constPoly.eq_1: [propext]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesVF_coeff_aux: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.two_mul_add_one_strict: [propext, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.t0_integral: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesIn_volumeFirst: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.validMixed_self: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.rsumM_tendsto: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.IsYangMillsTorusOnly.lattice: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.ValidTorusOnly.closed: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.isYangMills_of_torusOnly: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesTF_congr_finite: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.smear_const': [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.LatticeOrigin.wilson.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.millennium_of_torusOnly: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.blind_not_validIn: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesVF_coeff_limit: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.valid_of_torusOnly: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.volumeSubsequence_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.orders_differ_converse: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.ValidTorusOnly.twoLoop: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.orders_differ: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.ValidMixed.spans: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.connected_zero_of_products: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesVF_coeff_limit_const: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.smear_ge: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.WilsonFamily.mk.congr_simp: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.spacingSubsequence_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.eventually_eq_of_finite: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.unique_torusFirst: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.rsum_indep: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.ValidTorusOnly.converges: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.cfam_ins: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.constant_limitVF: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.isCompact_unitary': [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesTF_congr_aux: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.volumeSubsequence_not_enough: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.wilson_smear_congr: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.LoopPolynomial.eval.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesVF_congr_finite: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesIn_torusFirst: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.rsumM.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.constant_convergesVF: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.convergesVF_congr_finite_cwil: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.rsum_eq_tsum: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.validIn_torusFirst_iff: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.volumeAlong_id: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.IsYangMillsTorusOnly.qft: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.den_strict: [propext, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.spacingSubsequence_not_enough: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.exists_suitable: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.ValidMixed.closed: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.lattice_sum_c: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.finiteMoment_const': [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.cwil_ins: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.ValidMixed.converges: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.valid_iff: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.IsYangMillsTorusOnly.physics: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.haar_prob_exists: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.cwil_smear_tendsto: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.ValidMixed.twoLoop: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.cfam.congr_simp: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.OrderOfLimits YangMills.Controls.OrderOfLimits.two_mul_strict: [propext, Quot.sound]
MODULE YangMillsTarget.Controls.ConnectedGroupsSpec: 4 constants
MODULE YangMillsTarget.Controls.ConnectedGroups: 101 constants
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.pm_not_connected: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.det_exp_one: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.skew_of_exp': [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.proj2: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.trace_zero_of: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.proj1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.decomp: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.br12: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.ψ_cont: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.e3.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.φ_unitary: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.mem_su2Lie: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.e1_mem: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.J_conj: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.det_exp_star: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.comb.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.dm.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.e2.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.J_inv: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.exp_unitary_of_skew': [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.hypothesesSatisfiable: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.connectednessRestricts: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.br32: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.φ_det: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.det_inv_mul: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.br13: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.det_sq_of_unitary: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.connected_of_su: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.J.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.br21: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.J_isUnit: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.br.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.generates_of: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.exp_mul_exp_neg': [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.e2_mem: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.comb_mem: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.br31: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.proj3: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.su2Connected: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.Jinv_mul_J: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.rank_E4: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.det_exp_pm: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.cont_det: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.sphere_sum: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.φ_cont: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.su2_simple: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.exp_scalar: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.dm_det: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.e1.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.e3_mem: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.φ.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.Jinv.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ConnectedGroups YangMills.Controls.ConnectedGroups.range_ψ: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget.Controls.ShortDistance: 53 constants
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.not_traceNLO_of_connected_zero: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.not_partC_of_connectedPair_zero: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.tendsto_loglog_div_log: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.traceNLO_coeff_unique: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.StressAndInteraction.toBase: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.ttStructure_shear: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.stressTwoPoint_half_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.traceAmplitude_ne_zero: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.ttStructure_tt: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.partC_tt_iff: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.stressTwoPoint_amplitude_unique: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.not_stressTwoPoint_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.IsYangMillsBase.physics: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.traceNLO_half_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.ttStructure_mixed: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.ShortDistance.inversionTime.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.traceNLO_imp_trace: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.millennium_imp_base: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.traceNLO_zero_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.ShortDistance.kron.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.stressTwoPoint_256_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.connectedPair_self: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.IsYangMills.toBase: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.ShortDistance.ttStructure.eq_1: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.traceNLO_sign_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.tendsto_log_inv_nhdsGT: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.Proposal.not_stressThree_sign_mutant: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.ttStructure_offdiag: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.StressAndInteraction.leading_of_nlo: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.IsYangMillsBase.qft: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.not_stressTwoPoint_of_connected_zero: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.ttStructure_trace: [propext, Classical.choice, Quot.sound]
AX YangMillsTarget.Controls.ShortDistance YangMills.Controls.ShortDistance.IsYangMillsBase.lattice: [propext, Classical.choice, Quot.sound]
MODULE YangMillsTarget: 0 constants
AXIOM_AUDIT constants=1043 theorems=480 nonstandard=0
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
```

## sha256 of every file of the clone (excluding `.git` and `.lake`), taken before the build

```
8be05e4c25d79a28cedc04e53c1e0c70c43b4046eb321f9a206c22da28301445  ./.gitignore
2e7778f8af675b6fa767bed12055a17ae2b30ae076aa2bbba9a77f77dbd3c9e5  ./CHANGELOG.md
f85a00c1c0c00f75ba9b4fe1805a5a59683532e6376c720ef8946b618b650902  ./CONTRIBUTING.md
6494b5ca4e9badf5d2c4fa650981e9d7c19883fea219c1020708e3d06e8276b4  ./CREDITS.md
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  ./LICENSE
f17e3c4ae9ba7a5c3c0280d4abcd31e5565b7625dcf56e197f0d684855ea80de  ./NOTICE
35b5c0a09ec5ae84e543442770bf5d7a57b09fbcc1101408551868a624e3c4a8  ./README.md
b93fc0c3f302918be4d9324b72e60515a010724a5b9bc01df7bfd2bf11901651  ./TRANSPARENCY.md
7f685dd98d33e7d8631df4b05da9a826b74bbb0884bea14a18954e3447884680  ./YangMillsTarget.lean
bdd7280321377b7b85e56ce48a38b984616b1cadb9165433d985221ebdeb872b  ./YangMillsTarget/Challenge.lean
6ac3ab3660f8dbe158fa6346bb03f1cb46d464fa9098d5801046499d79066b42  ./YangMillsTarget/Controls/ConnectedGroups.lean
06fa43df686afec0f76359d808e0fd6ede5d21263022cae547368cf3929cab91  ./YangMillsTarget/Controls/ConnectedGroupsSpec.lean
296405847b7f14c35f088d79160ac86326446e29f5c5998da7f4988d30aeb404  ./YangMillsTarget/Controls/Negative.lean
5db4c1beddfedafc5ec274bf126edcdb9fb3c260ce580ff60d7ff2e22a990c74  ./YangMillsTarget/Controls/OrderOfLimits.lean
099c83869d6a9a03129151530ef1d34bd43b6e5e02463f6e9e6c471ba6df857c  ./YangMillsTarget/Controls/ShortDistance.lean
271e71dbf57027a8285e0be1fb233ca14ad2569aa2e50b32b257172063bcf094  ./YangMillsTarget/Controls/Support/ConstantLimit.lean
eae23b71cb2512535f8ca2f5895e11421b83da1c359611f456a5522c20cff3cd  ./YangMillsTarget/Controls/Support/NoBlindTrace.lean
9c00fd0d9844749bc4989bd7c82152e06b244f62804ea9caa9d1e40a1f42249f  ./YangMillsTarget/Controls/Support/NoConstant.lean
e4553f1bd67fdfc186fb45ed09bc28db351e3b70a138c84024942cc9c8b7b40b  ./YangMillsTarget/Ingredients.lean
b7268bba4f6874ba9d0d4a69eebad25eb9d068a67817d878d301597310445f0d  ./YangMillsTarget/Lattice.lean
29ca34c4e37a62b2835553f8ee63bf125cc71cd6ca8322a7eedf3791a5d21cb8  ./YangMillsTarget/Statement.lean
f9693f4b66b08b8b5dbd46f63cc5f5c5b587aa7c81624894efb8ce5018bba9c2  ./YangMillsTarget/Theory.lean
649d7a2f1ed9707b2844ff6ce03ea6af4a80b8dc504a7910f1f9d23f76ca4ca5  ./lake-manifest.json
e5fdfe9a0b0f8843ab2a0e566ea6524c708ceb9bd0a1b0601ffcfb44761bd065  ./lakefile.toml
2773c517aa90b66ea8a2c52bddddf84393157797f8341be0df45294fff7fd32e  ./lean-toolchain
ddbdee8e6e414d400762eedd2afb0c9a95c6f475a01150b086feaab528687210  ./notes/constants-check-2026-11-13.md
3f0c92837b08c1d0ea7f153b794b5be3f5e8ae78ab1fec082039b5c723644251  ./notes/isym-attack-2026-11-13.md
a044c0c6dc508f080ed011ce0b2f75dc7d17101c3fcfc224fca786659f404235  ./notes/partB-relaxation-review-2026-11-14.md
71a2424f6baa5675485b2f6072964b3f1601a02b570b7909ee65fcfbad9e71ec  ./notes/review-IsYangMills-prepublication-2026-11-24.md
7c6d991c040d49ee05bcacf43de792f31ed98de091fdd71649eafff9c718b437  ./notes/review-o2-adversarial-2026-11-27.md
9ef212574678dce4507dd3e3461aaefb1cba02488c9d9306459c3b0aee80845d  ./notes/review-ope-laws-adversarial-2026-11-27.md
21e017ada03809e4b6aa6bfdc9a5bafc7d4807fe007c82b2c08fdd66af016b6d  ./notes/scripts/cas.py
4f7a137683ff3d788fb2d2ab82d12b705a7950444cc021d28baf670c9631d08e  ./notes/scripts/ff.py
4479efca45684ea458e48472e40a1b762faff3d8990cb969b54e13ad52f20336  ./notes/scripts/q28_free_correlators.py
1f69ba99269c17d31d7a9da1a7253a27ea8fa6a4205b910cf8fe4fe48ac2bbb8  ./notes/scripts/q28_ft_check.py
0623df1a665b76a892ad38c3c4858691776b56886b2c803a050f44d2b974cc01  ./notes/scripts/q28_modesum.py
d080e7813f8e3c1564b318968b7123729d81dd7a7893f4358e2660213531610b  ./notes/scripts/q28_running.py
e1d03a5421023cf98e1a0c92f1a7328a7a388009a54c9ff77631ee1edef17aa6  ./notes/scripts/q28_scalar_control.py
a268235398abb86301add9b8fbe9c9ebebe5cf4549a4b8d66232dbab0871e453  ./notes/scripts/q28_ward_sign.py
65c20137c42c76abed034e7c5d44c8d864783e3e42f38ef5de176419e4409910  ./notes/scripts/q29_review_running.py
bebcdeb5337fdc4a5d4c2e5df0d8fcdf7e82c7a93aa87fbc480d89d2e7c32540  ./notes/scripts/q29_review_tt.py
d70b726ab740f6b3df5bedb9685dc765b0b74d4155344b56f593b5e808493399  ./notes/scripts/q29_review_ward.py
b5c6e32dec61e213b29f30686336bcb7ef9e0d7529b98cdfda81c794466a1f6f  ./notes/study-ope-clauses-2026-11-27.md
3ff8c53e67b706d714505905810d63e1337fe91c61d3238288e9ab446452e267  ./tools/compare_kernel.py
deade7bf129282700787e233dc4a2893519d20c5f23a80810bd411408a6a3ae7  ./tools/kernel-compare/q27-renames.json
5e297da654b25f2924eb791e75e872307558c0568afcbf5c45989c920d25752b  ./tools/kernel-compare/roots.py
a53de8fbecc303f90ed6acdae5412665dc6df90d5c856e15de0610be080d33cb  ./tools/kernel-compare/run_compare.sh
4e2c5fcd36994b9dd2624ecbd88e9283dabdf928f8b0776ab921403fb4ba5b56  ./verify-logs/isym-connected.log
784d9f73b20dc3ed36c50b965470a42b15c03d41b7fd150e913fd01c8895b57d  ./verify-logs/q25-o2-build-2026-11-27.md
551bf6cb4152eb88dc75e62d52b308c6362cc29df7341ca8b0632d89e641b817  ./verify-logs/q25-o2-recheck-2026-11-27.md
449b756184b457e1d89e3e5772fc9d1d5361597ad1569ded9472babd170f4420  ./verify-logs/q26-target-snapshot-2026-11-27.md
d2501fd455eb10feecc57fb0d799230e51cbd61d0ef319154db2ff8563c0f429  ./verify-logs/q27-clean-names-2026-11-27.md
48bf02a763692c7642d39e37b3d1627f8d53435965dcb1fd88c6288598e0e97f  ./verify-logs/q29-ope-laws-2026-11-27.md
560a9b9e0fff82d0752a5510514e5d5a7f0bfec26f3f330e00e483910c3e42c8  ./verify-logs/v2-controls.log
```
sha256 of this list: `fbdedf01b5b0ec9b2f9dc95321c42502702370a6ecf9b50905684cef1bc8e226`.

FINAL-SNAP: FAIL strict source scan, 1 hit: the word "admit" in a docstring at YangMillsTarget/Controls/ShortDistance.lean:257 (not a tactic); build, axiom audit (1043 constants, 0 nonstandard) and leanchecker (13/13) all PASS

## Round 2: 887601f

Object: commit `887601f66d4faa32b7142acb59d4e9805d3dcbbb` on branch `snapshot-v4` ("Reword a docstring flagged by
the strict source scan (comment only)"), parent `e51d69b`. `git diff --stat e51d69b 887601f`:
`YangMillsTarget/Controls/ShortDistance.lean | 2 +-`, the one doc-comment line:

```
-/-- **Strengthening.** `IsYangMills` implies the previous `IsYangMills`: the two laws admit no new witness. -/
+/-- **Strengthening.** `IsYangMills` implies the previous `IsYangMills`: the two laws let in no new witness. -/
```

Procedure: as in round 1. A new fresh clone (`git clone --branch snapshot-v4 --single-branch`) went into the new
directory `/tmp/snapclone2`: HEAD `887601f66d4faa32b7142acb59d4e9805d3dcbbb`, `git status` clean, and a new
`.lake/`. The command was `bash .recheck/recheck_snapshot.sh /tmp/snapclone2 $PWD/.recheck/AxAudit.lean > /tmp/recheck2.out 2>&1`,
exit 0. Same container and toolchain as round 1. `lake exe cache get` took the Mathlib files from the local Mathlib
cache that round 1 filled ("No files to download"), then unpacked them into the new `.lake/`.

| Check | Result |
|---|---|
| fresh clone, HEAD, clean tree | PASS |
| source scan, strict | PASS: `SCAN_STRICT_HITS=0` |
| source scan, broad | 0 hits |
| `lake build` | PASS: 8669 jobs, rc 0, 0 `sorry`. The only warning is the same lint as round 1 (`NoBlindTrace.lean:422:78`, unused `ho`) |
| axiom audit | PASS: `AXIOM_AUDIT constants=1043 theorems=480 nonstandard=0`; 370 theorem lines. The sorted `AX`/`MODULE`/`AXIOM_AUDIT` lines of `ax.out` are identical to round 1 (`diff` empty), so the round-1 listing above holds for 887601f |
| `#print axioms` (23 items) | PASS: each `[propext, Classical.choice, Quot.sound]` |
| `leanchecker` (13 modules) | PASS: rc 0 each, `LEANCHECKER_FAILS=0` |
| sha256 (54 files) | file names = `git ls-files` of 887601f; tracked files unchanged after the run; `sha256sum -c` OK. Only `ShortDistance.lean` differs from round 1 |

### Script output (`/tmp/recheck2.out`)

```
== env 2026-11-27T22:37:38Z
Linux x86_64
4
clone HEAD 887601f66d4faa32b7142acb59d4e9805d3dcbbb
modules: 13 + root YangMillsTarget
== source scan (strict: any hit fails)
== source scan (broad: listed for inspection; words may occur in comments)
SCAN_STRICT_HITS=0
== build
No files to download
Decompressed 8638 already-cached file(s)
Completed successfully in 32049 ms!
✔ [8655/8669] Built YangMillsTarget.Theory (15s)
✔ [8656/8669] Built YangMillsTarget.Controls.ConnectedGroupsSpec (3.8s)
✔ [8657/8669] Built YangMillsTarget.Lattice (4.8s)
✔ [8658/8669] Built YangMillsTarget.Challenge (5.8s)
✔ [8659/8669] Built YangMillsTarget.Ingredients (7.5s)
ℹ [8660/8669] Built YangMillsTarget.Controls.Support.NoConstant (8.0s)
info: YangMillsTarget/Controls/Support/NoConstant.lean:176:0: 'YangMills.Controls.constant_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [8661/8669] Built YangMillsTarget.Controls.ConnectedGroups (16s)
✔ [8662/8669] Built YangMillsTarget.Statement (5.8s)
✔ [8663/8669] Built YangMillsTarget.Controls.Negative (4.2s)
✔ [8664/8669] Built YangMillsTarget.Controls.Support.ConstantLimit (18s)
✔ [8665/8669] Built YangMillsTarget.Controls.ShortDistance (6.8s)
⚠ [8666/8669] Built YangMillsTarget.Controls.Support.NoBlindTrace (15s)
warning: YangMillsTarget/Controls/Support/NoBlindTrace.lean:422:78: Variable name `ho` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
info: YangMillsTarget/Controls/Support/NoBlindTrace.lean:547:0: 'YangMills.Controls.no_blind_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [8667/8669] Built YangMillsTarget.Controls.OrderOfLimits (14s)
✔ [8668/8669] Built YangMillsTarget (3.3s)
Build completed successfully (8669 jobs).
BUILD rc=0
sorry warnings (rebuild, cached): 0
== axioms
AXIOMS rc=0
MODULE YangMillsTarget.Theory: 262 constants
MODULE YangMillsTarget.Lattice: 69 constants
MODULE YangMillsTarget.Challenge: 158 constants
MODULE YangMillsTarget.Ingredients: 74 constants
MODULE YangMillsTarget.Statement: 112 constants
MODULE YangMillsTarget.Controls.Negative: 3 constants
MODULE YangMillsTarget.Controls.Support.ConstantLimit: 32 constants
MODULE YangMillsTarget.Controls.Support.NoConstant: 5 constants
MODULE YangMillsTarget.Controls.Support.NoBlindTrace: 49 constants
MODULE YangMillsTarget.Controls.OrderOfLimits: 121 constants
MODULE YangMillsTarget.Controls.ConnectedGroupsSpec: 4 constants
MODULE YangMillsTarget.Controls.ConnectedGroups: 101 constants
MODULE YangMillsTarget.Controls.ShortDistance: 53 constants
MODULE YangMillsTarget: 0 constants
AXIOM_AUDIT constants=1043 theorems=480 nonstandard=0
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
'YangMills.Controls.OrderOfLimits.convergesVF_congr_needs_limit' depends on axioms: [propext,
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
theorems listed: 370
== leanchecker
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
LEANCHECKER_FAILS=0
RECHECK_DONE
```

### sha256 of every file of the clone (excluding `.git` and `.lake`), taken before the build

```
8be05e4c25d79a28cedc04e53c1e0c70c43b4046eb321f9a206c22da28301445  ./.gitignore
2e7778f8af675b6fa767bed12055a17ae2b30ae076aa2bbba9a77f77dbd3c9e5  ./CHANGELOG.md
f85a00c1c0c00f75ba9b4fe1805a5a59683532e6376c720ef8946b618b650902  ./CONTRIBUTING.md
6494b5ca4e9badf5d2c4fa650981e9d7c19883fea219c1020708e3d06e8276b4  ./CREDITS.md
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  ./LICENSE
f17e3c4ae9ba7a5c3c0280d4abcd31e5565b7625dcf56e197f0d684855ea80de  ./NOTICE
35b5c0a09ec5ae84e543442770bf5d7a57b09fbcc1101408551868a624e3c4a8  ./README.md
b93fc0c3f302918be4d9324b72e60515a010724a5b9bc01df7bfd2bf11901651  ./TRANSPARENCY.md
7f685dd98d33e7d8631df4b05da9a826b74bbb0884bea14a18954e3447884680  ./YangMillsTarget.lean
bdd7280321377b7b85e56ce48a38b984616b1cadb9165433d985221ebdeb872b  ./YangMillsTarget/Challenge.lean
6ac3ab3660f8dbe158fa6346bb03f1cb46d464fa9098d5801046499d79066b42  ./YangMillsTarget/Controls/ConnectedGroups.lean
06fa43df686afec0f76359d808e0fd6ede5d21263022cae547368cf3929cab91  ./YangMillsTarget/Controls/ConnectedGroupsSpec.lean
296405847b7f14c35f088d79160ac86326446e29f5c5998da7f4988d30aeb404  ./YangMillsTarget/Controls/Negative.lean
5db4c1beddfedafc5ec274bf126edcdb9fb3c260ce580ff60d7ff2e22a990c74  ./YangMillsTarget/Controls/OrderOfLimits.lean
e54fb622cbb2db35676a11fd75a982a2af96146d5bd5303c295b316439d55687  ./YangMillsTarget/Controls/ShortDistance.lean
271e71dbf57027a8285e0be1fb233ca14ad2569aa2e50b32b257172063bcf094  ./YangMillsTarget/Controls/Support/ConstantLimit.lean
eae23b71cb2512535f8ca2f5895e11421b83da1c359611f456a5522c20cff3cd  ./YangMillsTarget/Controls/Support/NoBlindTrace.lean
9c00fd0d9844749bc4989bd7c82152e06b244f62804ea9caa9d1e40a1f42249f  ./YangMillsTarget/Controls/Support/NoConstant.lean
e4553f1bd67fdfc186fb45ed09bc28db351e3b70a138c84024942cc9c8b7b40b  ./YangMillsTarget/Ingredients.lean
b7268bba4f6874ba9d0d4a69eebad25eb9d068a67817d878d301597310445f0d  ./YangMillsTarget/Lattice.lean
29ca34c4e37a62b2835553f8ee63bf125cc71cd6ca8322a7eedf3791a5d21cb8  ./YangMillsTarget/Statement.lean
f9693f4b66b08b8b5dbd46f63cc5f5c5b587aa7c81624894efb8ce5018bba9c2  ./YangMillsTarget/Theory.lean
649d7a2f1ed9707b2844ff6ce03ea6af4a80b8dc504a7910f1f9d23f76ca4ca5  ./lake-manifest.json
e5fdfe9a0b0f8843ab2a0e566ea6524c708ceb9bd0a1b0601ffcfb44761bd065  ./lakefile.toml
2773c517aa90b66ea8a2c52bddddf84393157797f8341be0df45294fff7fd32e  ./lean-toolchain
ddbdee8e6e414d400762eedd2afb0c9a95c6f475a01150b086feaab528687210  ./notes/constants-check-2026-11-13.md
3f0c92837b08c1d0ea7f153b794b5be3f5e8ae78ab1fec082039b5c723644251  ./notes/isym-attack-2026-11-13.md
a044c0c6dc508f080ed011ce0b2f75dc7d17101c3fcfc224fca786659f404235  ./notes/partB-relaxation-review-2026-11-14.md
71a2424f6baa5675485b2f6072964b3f1601a02b570b7909ee65fcfbad9e71ec  ./notes/review-IsYangMills-prepublication-2026-11-24.md
7c6d991c040d49ee05bcacf43de792f31ed98de091fdd71649eafff9c718b437  ./notes/review-o2-adversarial-2026-11-27.md
9ef212574678dce4507dd3e3461aaefb1cba02488c9d9306459c3b0aee80845d  ./notes/review-ope-laws-adversarial-2026-11-27.md
21e017ada03809e4b6aa6bfdc9a5bafc7d4807fe007c82b2c08fdd66af016b6d  ./notes/scripts/cas.py
4f7a137683ff3d788fb2d2ab82d12b705a7950444cc021d28baf670c9631d08e  ./notes/scripts/ff.py
4479efca45684ea458e48472e40a1b762faff3d8990cb969b54e13ad52f20336  ./notes/scripts/q28_free_correlators.py
1f69ba99269c17d31d7a9da1a7253a27ea8fa6a4205b910cf8fe4fe48ac2bbb8  ./notes/scripts/q28_ft_check.py
0623df1a665b76a892ad38c3c4858691776b56886b2c803a050f44d2b974cc01  ./notes/scripts/q28_modesum.py
d080e7813f8e3c1564b318968b7123729d81dd7a7893f4358e2660213531610b  ./notes/scripts/q28_running.py
e1d03a5421023cf98e1a0c92f1a7328a7a388009a54c9ff77631ee1edef17aa6  ./notes/scripts/q28_scalar_control.py
a268235398abb86301add9b8fbe9c9ebebe5cf4549a4b8d66232dbab0871e453  ./notes/scripts/q28_ward_sign.py
65c20137c42c76abed034e7c5d44c8d864783e3e42f38ef5de176419e4409910  ./notes/scripts/q29_review_running.py
bebcdeb5337fdc4a5d4c2e5df0d8fcdf7e82c7a93aa87fbc480d89d2e7c32540  ./notes/scripts/q29_review_tt.py
d70b726ab740f6b3df5bedb9685dc765b0b74d4155344b56f593b5e808493399  ./notes/scripts/q29_review_ward.py
b5c6e32dec61e213b29f30686336bcb7ef9e0d7529b98cdfda81c794466a1f6f  ./notes/study-ope-clauses-2026-11-27.md
3ff8c53e67b706d714505905810d63e1337fe91c61d3238288e9ab446452e267  ./tools/compare_kernel.py
deade7bf129282700787e233dc4a2893519d20c5f23a80810bd411408a6a3ae7  ./tools/kernel-compare/q27-renames.json
5e297da654b25f2924eb791e75e872307558c0568afcbf5c45989c920d25752b  ./tools/kernel-compare/roots.py
a53de8fbecc303f90ed6acdae5412665dc6df90d5c856e15de0610be080d33cb  ./tools/kernel-compare/run_compare.sh
4e2c5fcd36994b9dd2624ecbd88e9283dabdf928f8b0776ab921403fb4ba5b56  ./verify-logs/isym-connected.log
784d9f73b20dc3ed36c50b965470a42b15c03d41b7fd150e913fd01c8895b57d  ./verify-logs/q25-o2-build-2026-11-27.md
551bf6cb4152eb88dc75e62d52b308c6362cc29df7341ca8b0632d89e641b817  ./verify-logs/q25-o2-recheck-2026-11-27.md
449b756184b457e1d89e3e5772fc9d1d5361597ad1569ded9472babd170f4420  ./verify-logs/q26-target-snapshot-2026-11-27.md
d2501fd455eb10feecc57fb0d799230e51cbd61d0ef319154db2ff8563c0f429  ./verify-logs/q27-clean-names-2026-11-27.md
48bf02a763692c7642d39e37b3d1627f8d53435965dcb1fd88c6288598e0e97f  ./verify-logs/q29-ope-laws-2026-11-27.md
560a9b9e0fff82d0752a5510514e5d5a7f0bfec26f3f330e00e483910c3e42c8  ./verify-logs/v2-controls.log
```
sha256 of this list: `38765ac877503c9d780971e5b9216e9b33c7e7e01f1272fa76b3f1f134354abc`. Diff against the round-1
list: only `./YangMillsTarget/Controls/ShortDistance.lean` (`099c8386…df857c` → `e54fb622…d55687`).

FINAL-SNAP2: PASS

## Round 3: b43cdec

Object: commit `b43cdec86469d5335936ef52f2f12fcc81e0b64c` on branch `snapshot-v4` ("Header corrections (docstrings
only), drafts at v4, reference fixes, pre-publication review and reference check added"), parent `887601f`.
`git diff --stat 887601f b43cdec`: 12 files, +1462 −40. Of these, the only Lean file is `YangMillsTarget/Statement.lean`
(+19 −10). Every changed line of it is prose in the module header or in docstrings (the diff was read line by line).
`lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are unchanged. The other changes are Markdown files, a
notes script (`notes/scripts/q32_checks.py`; not run here) and a copy of this log. That copy is byte-identical to this
file as of commit `08c4a9e` (round 2).

Procedure: as in rounds 1 and 2. This branch was pulled first (up to date at `08c4a9e`). A fresh clone
(`git clone --branch snapshot-v4 --single-branch`) went into the new directory `/tmp/snapclone3`: HEAD
`b43cdec86469d5335936ef52f2f12fcc81e0b64c`, `git status` clean, and a new `.lake/`. The command was
`bash .recheck/recheck_snapshot.sh /tmp/snapclone3 $PWD/.recheck/AxAudit.lean > /tmp/recheck3.out 2>&1`, exit 0.
Same toolchain (Lean 4.32.0). Mathlib files came from the local Mathlib cache, as in round 2.

| Check | Result |
|---|---|
| fresh clone, HEAD, clean tree | PASS |
| source scan, strict | PASS: `SCAN_STRICT_HITS=0` |
| source scan, broad | 0 hits |
| `lake build` | PASS: 8669 jobs, rc 0, 0 `sorry`. The only warning is the same lint as before (`NoBlindTrace.lean:422:78`, unused `ho`) |
| axiom audit | PASS: `AXIOM_AUDIT constants=1043 theorems=480 nonstandard=0`; 370 theorem lines. The sorted `AX`/`MODULE`/`AXIOM_AUDIT` lines of `ax.out` are identical to round 1 (`diff` empty) |
| `#print axioms` (23 items) | PASS: each `[propext, Classical.choice, Quot.sound]` |
| `leanchecker` (13 modules) | PASS: rc 0 each, `LEANCHECKER_FAILS=0` |
| sha256 (58 files) | file names = `git ls-files` of b43cdec; tracked files unchanged after the run; `sha256sum -c` OK |

### Script output (`/tmp/recheck3.out`)

```
== env 2026-11-28T05:29:53Z
Linux x86_64
4
clone HEAD b43cdec86469d5335936ef52f2f12fcc81e0b64c
modules: 13 + root YangMillsTarget
== source scan (strict: any hit fails)
== source scan (broad: listed for inspection; words may occur in comments)
SCAN_STRICT_HITS=0
== build
No files to download
Decompressed 8638 already-cached file(s)
Completed successfully in 130858 ms!
✔ [8655/8669] Built YangMillsTarget.Theory (42s)
✔ [8656/8669] Built YangMillsTarget.Controls.ConnectedGroupsSpec (3.7s)
✔ [8657/8669] Built YangMillsTarget.Lattice (5.3s)
✔ [8658/8669] Built YangMillsTarget.Challenge (6.0s)
ℹ [8659/8669] Built YangMillsTarget.Controls.Support.NoConstant (8.0s)
info: YangMillsTarget/Controls/Support/NoConstant.lean:176:0: 'YangMills.Controls.constant_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [8660/8669] Built YangMillsTarget.Ingredients (8.6s)
✔ [8661/8669] Built YangMillsTarget.Controls.ConnectedGroups (17s)
✔ [8662/8669] Built YangMillsTarget.Statement (6.2s)
✔ [8663/8669] Built YangMillsTarget.Controls.Support.ConstantLimit (18s)
✔ [8664/8669] Built YangMillsTarget.Controls.Negative (4.6s)
✔ [8665/8669] Built YangMillsTarget.Controls.ShortDistance (7.0s)
⚠ [8666/8669] Built YangMillsTarget.Controls.Support.NoBlindTrace (15s)
warning: YangMillsTarget/Controls/Support/NoBlindTrace.lean:422:78: Variable name `ho` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
info: YangMillsTarget/Controls/Support/NoBlindTrace.lean:547:0: 'YangMills.Controls.no_blind_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [8667/8669] Built YangMillsTarget.Controls.OrderOfLimits (14s)
✔ [8668/8669] Built YangMillsTarget (3.7s)
Build completed successfully (8669 jobs).
BUILD rc=0
sorry warnings (rebuild, cached): 0
== axioms
AXIOMS rc=0
MODULE YangMillsTarget.Theory: 262 constants
MODULE YangMillsTarget.Lattice: 69 constants
MODULE YangMillsTarget.Challenge: 158 constants
MODULE YangMillsTarget.Ingredients: 74 constants
MODULE YangMillsTarget.Statement: 112 constants
MODULE YangMillsTarget.Controls.Negative: 3 constants
MODULE YangMillsTarget.Controls.Support.ConstantLimit: 32 constants
MODULE YangMillsTarget.Controls.Support.NoConstant: 5 constants
MODULE YangMillsTarget.Controls.Support.NoBlindTrace: 49 constants
MODULE YangMillsTarget.Controls.OrderOfLimits: 121 constants
MODULE YangMillsTarget.Controls.ConnectedGroupsSpec: 4 constants
MODULE YangMillsTarget.Controls.ConnectedGroups: 101 constants
MODULE YangMillsTarget.Controls.ShortDistance: 53 constants
MODULE YangMillsTarget: 0 constants
AXIOM_AUDIT constants=1043 theorems=480 nonstandard=0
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
'YangMills.Controls.OrderOfLimits.convergesVF_congr_needs_limit' depends on axioms: [propext,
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
theorems listed: 370
== leanchecker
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
LEANCHECKER_FAILS=0
RECHECK_DONE
```

### sha256 of every file of the clone (excluding `.git` and `.lake`), taken before the build

```
8be05e4c25d79a28cedc04e53c1e0c70c43b4046eb321f9a206c22da28301445  ./.gitignore
553814fa8177659dfbfe01cf3601469a697abb9861992a8fd20c79661eba63e3  ./CHANGELOG.md
52c9e4f58922009a129cbeded362bc3033c61f9520b7e8aa569c85e64f59df19  ./CONTRIBUTING.md
061530dafccbf27b6389454d80aa76a3de4fabf434f26104b2bfe22c786671f9  ./CREDITS.md
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  ./LICENSE
f17e3c4ae9ba7a5c3c0280d4abcd31e5565b7625dcf56e197f0d684855ea80de  ./NOTICE
1f1099479b4b23a795a4ca159d59f448552b43ae78f5de367e96ead81db7db6f  ./README.md
32b940e87ac3cc61aedd915d1018dcbceb8e6fee8462dabe7b09f30fe1a34ebf  ./TRANSPARENCY.md
7f685dd98d33e7d8631df4b05da9a826b74bbb0884bea14a18954e3447884680  ./YangMillsTarget.lean
bdd7280321377b7b85e56ce48a38b984616b1cadb9165433d985221ebdeb872b  ./YangMillsTarget/Challenge.lean
6ac3ab3660f8dbe158fa6346bb03f1cb46d464fa9098d5801046499d79066b42  ./YangMillsTarget/Controls/ConnectedGroups.lean
06fa43df686afec0f76359d808e0fd6ede5d21263022cae547368cf3929cab91  ./YangMillsTarget/Controls/ConnectedGroupsSpec.lean
296405847b7f14c35f088d79160ac86326446e29f5c5998da7f4988d30aeb404  ./YangMillsTarget/Controls/Negative.lean
5db4c1beddfedafc5ec274bf126edcdb9fb3c260ce580ff60d7ff2e22a990c74  ./YangMillsTarget/Controls/OrderOfLimits.lean
e54fb622cbb2db35676a11fd75a982a2af96146d5bd5303c295b316439d55687  ./YangMillsTarget/Controls/ShortDistance.lean
271e71dbf57027a8285e0be1fb233ca14ad2569aa2e50b32b257172063bcf094  ./YangMillsTarget/Controls/Support/ConstantLimit.lean
eae23b71cb2512535f8ca2f5895e11421b83da1c359611f456a5522c20cff3cd  ./YangMillsTarget/Controls/Support/NoBlindTrace.lean
9c00fd0d9844749bc4989bd7c82152e06b244f62804ea9caa9d1e40a1f42249f  ./YangMillsTarget/Controls/Support/NoConstant.lean
e4553f1bd67fdfc186fb45ed09bc28db351e3b70a138c84024942cc9c8b7b40b  ./YangMillsTarget/Ingredients.lean
b7268bba4f6874ba9d0d4a69eebad25eb9d068a67817d878d301597310445f0d  ./YangMillsTarget/Lattice.lean
75e9396ea2a8c21f9434a00402a6387a43f165d52a871a074494c3e0c7c597f5  ./YangMillsTarget/Statement.lean
f9693f4b66b08b8b5dbd46f63cc5f5c5b587aa7c81624894efb8ce5018bba9c2  ./YangMillsTarget/Theory.lean
649d7a2f1ed9707b2844ff6ce03ea6af4a80b8dc504a7910f1f9d23f76ca4ca5  ./lake-manifest.json
e5fdfe9a0b0f8843ab2a0e566ea6524c708ceb9bd0a1b0601ffcfb44761bd065  ./lakefile.toml
2773c517aa90b66ea8a2c52bddddf84393157797f8341be0df45294fff7fd32e  ./lean-toolchain
19de6db2453a43eaa6d4857bf360be82ca2761b75045e2a11126a05ed6c8a512  ./notes/check-references-2026-11-27.md
bddab4de37f880725b7d780d0882ba66a9bf47c613e872b6170612a16e74ffc3  ./notes/constants-check-2026-11-13.md
3f0c92837b08c1d0ea7f153b794b5be3f5e8ae78ab1fec082039b5c723644251  ./notes/isym-attack-2026-11-13.md
a044c0c6dc508f080ed011ce0b2f75dc7d17101c3fcfc224fca786659f404235  ./notes/partB-relaxation-review-2026-11-14.md
71a2424f6baa5675485b2f6072964b3f1601a02b570b7909ee65fcfbad9e71ec  ./notes/review-IsYangMills-prepublication-2026-11-24.md
7c6d991c040d49ee05bcacf43de792f31ed98de091fdd71649eafff9c718b437  ./notes/review-o2-adversarial-2026-11-27.md
9ef212574678dce4507dd3e3461aaefb1cba02488c9d9306459c3b0aee80845d  ./notes/review-ope-laws-adversarial-2026-11-27.md
3a8f872faeee34c2ff7182eee7882fba9710db45ff36344fe579ee5a789cfa87  ./notes/review-target-v4-prepublication-2026-11-27.md
21e017ada03809e4b6aa6bfdc9a5bafc7d4807fe007c82b2c08fdd66af016b6d  ./notes/scripts/cas.py
4f7a137683ff3d788fb2d2ab82d12b705a7950444cc021d28baf670c9631d08e  ./notes/scripts/ff.py
4479efca45684ea458e48472e40a1b762faff3d8990cb969b54e13ad52f20336  ./notes/scripts/q28_free_correlators.py
1f69ba99269c17d31d7a9da1a7253a27ea8fa6a4205b910cf8fe4fe48ac2bbb8  ./notes/scripts/q28_ft_check.py
0623df1a665b76a892ad38c3c4858691776b56886b2c803a050f44d2b974cc01  ./notes/scripts/q28_modesum.py
d080e7813f8e3c1564b318968b7123729d81dd7a7893f4358e2660213531610b  ./notes/scripts/q28_running.py
e1d03a5421023cf98e1a0c92f1a7328a7a388009a54c9ff77631ee1edef17aa6  ./notes/scripts/q28_scalar_control.py
a268235398abb86301add9b8fbe9c9ebebe5cf4549a4b8d66232dbab0871e453  ./notes/scripts/q28_ward_sign.py
65c20137c42c76abed034e7c5d44c8d864783e3e42f38ef5de176419e4409910  ./notes/scripts/q29_review_running.py
bebcdeb5337fdc4a5d4c2e5df0d8fcdf7e82c7a93aa87fbc480d89d2e7c32540  ./notes/scripts/q29_review_tt.py
d70b726ab740f6b3df5bedb9685dc765b0b74d4155344b56f593b5e808493399  ./notes/scripts/q29_review_ward.py
3caf1d89ba79f86fb429b9757a6e6a363179612dd44d05384a87cbd9332e89de  ./notes/scripts/q32_checks.py
e5efdee57804807a635a2bd67f6d66d3bb79e2ad8173dfd92b868d583175e74e  ./notes/study-ope-clauses-2026-11-27.md
3ff8c53e67b706d714505905810d63e1337fe91c61d3238288e9ab446452e267  ./tools/compare_kernel.py
deade7bf129282700787e233dc4a2893519d20c5f23a80810bd411408a6a3ae7  ./tools/kernel-compare/q27-renames.json
5e297da654b25f2924eb791e75e872307558c0568afcbf5c45989c920d25752b  ./tools/kernel-compare/roots.py
a53de8fbecc303f90ed6acdae5412665dc6df90d5c856e15de0610be080d33cb  ./tools/kernel-compare/run_compare.sh
4e2c5fcd36994b9dd2624ecbd88e9283dabdf928f8b0776ab921403fb4ba5b56  ./verify-logs/isym-connected.log
784d9f73b20dc3ed36c50b965470a42b15c03d41b7fd150e913fd01c8895b57d  ./verify-logs/q25-o2-build-2026-11-27.md
551bf6cb4152eb88dc75e62d52b308c6362cc29df7341ca8b0632d89e641b817  ./verify-logs/q25-o2-recheck-2026-11-27.md
449b756184b457e1d89e3e5772fc9d1d5361597ad1569ded9472babd170f4420  ./verify-logs/q26-target-snapshot-2026-11-27.md
d2501fd455eb10feecc57fb0d799230e51cbd61d0ef319154db2ff8563c0f429  ./verify-logs/q27-clean-names-2026-11-27.md
48bf02a763692c7642d39e37b3d1627f8d53435965dcb1fd88c6288598e0e97f  ./verify-logs/q29-ope-laws-2026-11-27.md
e70a98417d731bdef7751b1053e89826191ffe1b170efcca5dc554d25cd51646  ./verify-logs/q31-target-snapshot-v4-2026-11-27.md
560a9b9e0fff82d0752a5510514e5d5a7f0bfec26f3f330e00e483910c3e42c8  ./verify-logs/v2-controls.log
```
sha256 of this list: `e65a85cb6912c30557b23d7844ceb8d32c808104a6d982a227979f2192c7554d`. Compared with the round-2
list: changed `CHANGELOG.md`, `CONTRIBUTING.md`, `CREDITS.md`, `README.md`, `TRANSPARENCY.md`,
`YangMillsTarget/Statement.lean`, `notes/constants-check-2026-11-13.md`, `notes/study-ope-clauses-2026-11-27.md`;
added `notes/check-references-2026-11-27.md`, `notes/review-target-v4-prepublication-2026-11-27.md`,
`notes/scripts/q32_checks.py`, `verify-logs/q31-target-snapshot-v4-2026-11-27.md`.

FINAL-SNAP3: PASS
