-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/BeforeQ42.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Controls.ShortDistance

/-! # Control: the Target before and after Q42 Part II (one connected two-point function)

Q36 step S4 (decision D3, user 2026-11-29) removed `QFTCandidate.connectedTwo Θ r` from `Statement.lean`; its two
uses now read `T.connectedPair Θ Θ r` (in `TraceLawNextOrder`) and
`T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r` (in `StressAndInteraction`).

This file keeps verbatim copies of the four definitions of the statement chain as they stood before (branch `q36`),
with `connectedTwoBase T` (`Controls.ShortDistance`, the removed definition) in place of `T.connectedTwo`:
`TraceLawNextOrderBeforeQ42`, `StressAndInteractionBeforeQ42`, `IsYangMillsBeforeQ42`,
`MillenniumYangMillsBeforeQ42`. It proves each new definition equivalent to its old copy, through
`connectedPair_self : T.connectedPair Θ Θ r = connectedTwoBase T Θ r`. So the edit changes the kernel terms, not the
meaning: `millennium_iff_beforeQ42 : MillenniumYangMills ↔ MillenniumYangMillsBeforeQ42`.

Target v6 (adopted 2026-12-10): the comparison is with Target v5 as frozen in `Controls.V5` (`StressAndInteractionV5`,
`IsYangMillsV5`, `MillenniumYangMillsV5`), since v6 changes Part C (Q283, Q284) and Part B (Q285); Q42 Part II
was an edit of v4/v5 wording, so its check belongs with v5. The step v5 → v6 is in `Controls.V5`.

Mutant (recorded in `verify-logs/q36-s4-2026-11-29.md`): with law 2's coefficient `−102/121` changed to
`−101/121` in the copy of `StressAndInteraction`, the same proof of `stressAndInteraction_iff_beforeQ42` does not
build. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.BeforeQ42
open Function Filter Set Topology
open YangMills.Controls.ShortDistance (connectedTwoBase connectedPair_self)
open YangMills.Controls.V5 (StressAndInteractionV5 IsYangMillsV5 MillenniumYangMillsV5)

/-! ## The definitions before Q42 Part II (verbatim from `q36`, `connectedTwo` → `connectedTwoBase`) -/

/-- `QFTCandidate.TraceLawNextOrder` before Q42 Part II. -/
def TraceLawNextOrderBeforeQ42 (T : QFTCandidate) (Θ : T.labels.carrier) (A a : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (Real.log r⁻¹ / Real.log (Real.log r⁻¹)) •
      ((r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • connectedTwoBase T Θ r - ((A : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 ((a * A : ℝ) : ℂ))

/-- `QFTCandidate.StressAndInteraction` before Q42 Part II. -/
def StressAndInteractionBeforeQ42 (T : QFTCandidate) (g : GaugeGroup) : Prop :=
  ∃ (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
    T.WardTranslation Tij σ ∧
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • connectedTwoBase T (∑ i, Tij i i) r) (𝓝[>] 0)
      (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) ∧
    T.NotWickOfFree (∑ i, Tij i i) ∧
    -- the trace is Hermitian and a Lorentz scalar
    T.theory.adjointLabel (∑ i, Tij i i) = ∑ i, Tij i i ∧
    (∀ s : T.theory.poincare.Symmetry, T.theory.poincare.onLabels s (∑ i, Tij i i) = ∑ i, Tij i i) ∧
    -- the full stress-tensor two-point function at short distance: `dim g` free gluons, `C_T = 4/π⁴` each,
    -- no logarithm (the stress tensor is not renormalized)
    (∀ i j k l : Axis, Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij i j) (Tij k l) r) (𝓝[>] 0)
      (𝓝 ((4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * ShortDistance.ttStructure i j k l : ℝ) : ℂ))) ∧
    -- the next term of the trace law, fixed by the two-loop β-function: `−b₁/b₀² = −102/121`
    TraceLawNextOrderBeforeQ42 T (∑ i, Tij i i) (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121))

/-- `IsYangMills` before Q42 Part II. -/
structure IsYangMillsBeforeQ42 (g : GaugeGroup) (T : QFTCandidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ R : WilsonLatticeOrigin g T, R.Valid
  physics : StressAndInteractionBeforeQ42 T g

/-- `MillenniumYangMills` before Q42 Part II. -/
def MillenniumYangMillsBeforeQ42 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMillsBeforeQ42 g T ∧ T.MassGap

/-! ## New = old -/

theorem traceLawNextOrder_iff_beforeQ42 (T : QFTCandidate) (Θ : T.labels.carrier) (A a : ℝ) :
    T.TraceLawNextOrder Θ A a ↔ TraceLawNextOrderBeforeQ42 T Θ A a := by
  unfold QFTCandidate.TraceLawNextOrder TraceLawNextOrderBeforeQ42
  simp only [connectedPair_self]

theorem stressAndInteraction_iff_beforeQ42 (T : QFTCandidate) (g : GaugeGroup) :
    StressAndInteractionV5 T g ↔ StressAndInteractionBeforeQ42 T g := by
  unfold StressAndInteractionV5 StressAndInteractionBeforeQ42
  simp only [connectedPair_self, traceLawNextOrder_iff_beforeQ42]

theorem isYangMills_iff_beforeQ42 (g : GaugeGroup) (T : QFTCandidate) :
    IsYangMillsV5 g T ↔ IsYangMillsBeforeQ42 g T :=
  ⟨fun h => ⟨h.qft, h.lattice, (stressAndInteraction_iff_beforeQ42 T g).1 h.physics⟩,
    fun h => ⟨h.qft, h.lattice, (stressAndInteraction_iff_beforeQ42 T g).2 h.physics⟩⟩

theorem millennium_iff_beforeQ42 : MillenniumYangMillsV5 ↔ MillenniumYangMillsBeforeQ42 := by
  unfold MillenniumYangMillsV5 MillenniumYangMillsBeforeQ42
  simp only [isYangMills_iff_beforeQ42]

end YangMills.Controls.BeforeQ42
