-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/V5.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Controls.TrivialAndFreeFail

/-! # Target v5, frozen, and its comparison with Target v6 (adopted 2026-12-10)

Target v6 (adopted 2026-12-10) changes three things in `YangMillsTarget.Statement` (v5 = the Target until then):

* **Q283** (a weakening): Part C's conjunct `T.NotWickOfFree (∑ i, Tij i i)` becomes `T.NotWickTheory`, in place.
* **Q284** (a strengthening): Part C gains `T.WardRotation Tij σ` as its LAST conjunct.
* **Q285** with the G8 fix F1 (Q287): Part B may use any faithful unitary representation of the group whose trace
  sees every automorphism: `lattice : ∃ g' : GaugeGroup, Nonempty (g.image ≃ₜ* g'.image) ∧
  g'.TraceSeesAutomorphisms ∧ ∃ R : WilsonLatticeOrigin g' T, R.Valid`. This is a weakening at the level of the
  problem only: for a presentation `g` whose trace is blind to an outer automorphism (SU(3) in `3 ⊕ 3̄`), `g' := g`
  is not admitted, so v5's clause for `g` does not give v6's clause for `g`.

Neither version implies the other (Q283 and Q285 weaken, Q284 strengthens). This file keeps verbatim copies of the
v5 definitions that changed (`StressAndInteractionV5`, `IsYangMillsV5`, `MillenniumYangMillsV5`; `NotWickOfFree`
itself is in `Controls.TrivialAndFreeFail`), and proves the exact comparisons:

* `stressAndInteractionNoRotation_of_v5` (Q283's sanity S2 for Part C): v5 Part C ⇒ Part C with the v6 Wick clause
  and no rotation clause (`StressAndInteractionNoRotation`, which is the v6 Part C without its last conjunct).
* `stressAndInteraction_toNoRotation` (Q284's `StressAndInteractionV6.toV5`, retargeted): v6 Part C ⇒
  `StressAndInteractionNoRotation` (drop the rotation clause): the rotation clause admits no new witness.
* `stressAndInteraction_of_v5Rot`: v5 Part C with the rotation clause appended (`StressAndInteractionV5Rot`, the
  Part C of Q284's draft) ⇒ v6 Part C.
* `isYangMills_of_v5Rot` (clause level, for a presentation whose trace sees every automorphism) and
  `millennium_of_v5Rot` (problem level, assuming `AdmissiblePresentationsExist`: every compact connected simple
  group has such a presentation; STATED, not proved [argued in the G8 note: Out acts faithfully on the Dynkin
  diagram]): v5 plus the rotation clause ⇒ v6. This is Q283 S2 and Q285's `millennium_of_v5`, merged;
  Q285's `isYangMills_of_v5` (clause level, every presentation) is false after F1 and is not stated.
-/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.V5
open Function Filter Set Topology

/-! ## The v5 definitions (verbatim from `ym-target/YangMillsTarget/Statement.lean`, Target v5) -/

/-- `QFTCandidate.StressAndInteraction` of Target v5 (verbatim, `T` explicit). -/
def StressAndInteractionV5 (T : QFTCandidate) (g : GaugeGroup) : Prop :=
  ∃ (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
    T.WardTranslation Tij σ ∧
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r) (𝓝[>] 0)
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
    T.TraceLawNextOrder (∑ i, Tij i i) (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121))

/-- `IsYangMills` of Target v5: Part B in the given representation `g` itself, Part C of v5. -/
structure IsYangMillsV5 (g : GaugeGroup) (T : QFTCandidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ R : WilsonLatticeOrigin g T, R.Valid
  physics : StressAndInteractionV5 T g

/-- `MillenniumYangMills` of Target v5. -/
def MillenniumYangMillsV5 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMillsV5 g T ∧ T.MassGap

/-! ## Intermediate forms of Part C -/

/-- Part C with the v6 Wick clause and without the rotation clause (= the v6 Part C without its last conjunct;
= Q283's `StressAndInteractionV6`). -/
def StressAndInteractionNoRotation (T : QFTCandidate) (g : GaugeGroup) : Prop :=
  ∃ (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
    T.WardTranslation Tij σ ∧
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r) (𝓝[>] 0)
      (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) ∧
    T.NotWickTheory ∧
    T.theory.adjointLabel (∑ i, Tij i i) = ∑ i, Tij i i ∧
    (∀ s : T.theory.poincare.Symmetry, T.theory.poincare.onLabels s (∑ i, Tij i i) = ∑ i, Tij i i) ∧
    (∀ i j k l : Axis, Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij i j) (Tij k l) r) (𝓝[>] 0)
      (𝓝 ((4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * ShortDistance.ttStructure i j k l : ℝ) : ℂ))) ∧
    T.TraceLawNextOrder (∑ i, Tij i i) (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121))

/-- v5 Part C with the rotation clause appended last (= the Part C of Q284's draft, `drafts/q284`). -/
def StressAndInteractionV5Rot (T : QFTCandidate) (g : GaugeGroup) : Prop :=
  ∃ (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
    T.WardTranslation Tij σ ∧
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r) (𝓝[>] 0)
      (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) ∧
    T.NotWickOfFree (∑ i, Tij i i) ∧
    T.theory.adjointLabel (∑ i, Tij i i) = ∑ i, Tij i i ∧
    (∀ s : T.theory.poincare.Symmetry, T.theory.poincare.onLabels s (∑ i, Tij i i) = ∑ i, Tij i i) ∧
    (∀ i j k l : Axis, Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij i j) (Tij k l) r) (𝓝[>] 0)
      (𝓝 ((4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * ShortDistance.ttStructure i j k l : ℝ) : ℂ))) ∧
    T.TraceLawNextOrder (∑ i, Tij i i) (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121)) ∧
    T.WardRotation Tij σ

/-- `IsYangMills` of v5 with the rotation clause added to Part C. -/
structure IsYangMillsV5Rot (g : GaugeGroup) (T : QFTCandidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ R : WilsonLatticeOrigin g T, R.Valid
  physics : StressAndInteractionV5Rot T g

/-- `MillenniumYangMills` of v5 with the rotation clause added to Part C. -/
def MillenniumYangMillsV5Rot : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMillsV5Rot g T ∧ T.MassGap

/-! ## Comparisons (proved) -/

variable {T : QFTCandidate} {g : GaugeGroup}

/-- **Q283, S2 (Part C).** v5 Part C ⇒ Part C with the v6 Wick clause (no rotation clause): a weakening. -/
theorem stressAndInteractionNoRotation_of_v5 (h : StressAndInteractionV5 T g) :
    StressAndInteractionNoRotation T g := by
  obtain ⟨Tij, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨Tij, σ, h1, h2, h3, h4, QFTCandidate.notWickTheory_of_notWickOfFree T _ h5, h6, h7, h8, h9⟩

/-- **Q284, `StressAndInteractionV6.toV5` (retargeted).** v6 Part C ⇒ v6 Part C without the rotation clause: the
rotation clause lets in no new witness. -/
theorem stressAndInteraction_toNoRotation (h : T.StressAndInteraction g) :
    StressAndInteractionNoRotation T g := by
  obtain ⟨Tij, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨Tij, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- v5 Part C plus the rotation clause ⇒ v6 Part C. -/
theorem stressAndInteraction_of_v5Rot (h : StressAndInteractionV5Rot T g) : T.StressAndInteraction g := by
  obtain ⟨Tij, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨Tij, σ, h1, h2, h3, h4, QFTCandidate.notWickTheory_of_notWickOfFree T _ h5, h6, h7, h8, h9, h10⟩

/-- v5 Part C plus the rotation clause ⇒ v5 Part C (drop the last conjunct). -/
theorem stressAndInteractionV5_of_v5Rot (h : StressAndInteractionV5Rot T g) : StressAndInteractionV5 T g := by
  obtain ⟨Tij, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨Tij, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Part C depends on the group only through the dimension of its Lie algebra. -/
theorem stressAndInteraction_congr {g₁ g₂ : GaugeGroup}
    (hdim : Module.finrank ℝ g₁.lieAlgebra = Module.finrank ℝ g₂.lieAlgebra) :
    T.StressAndInteraction g₁ ↔ T.StressAndInteraction g₂ := by
  unfold QFTCandidate.StressAndInteraction
  rw [hdim]

/-- **Q283 S2 + Q285, merged, clause level.** v5 with the rotation clause ⇒ v6, for a presentation `g` whose trace
sees every automorphism (Part B: take `g' := g`). -/
theorem isYangMills_of_v5Rot (hadm : g.TraceSeesAutomorphisms) (h : IsYangMillsV5Rot g T) : IsYangMills g T :=
  ⟨h.qft, ⟨g, ⟨ContinuousMulEquiv.refl _⟩, hadm, h.lattice⟩, stressAndInteraction_of_v5Rot h.physics⟩

/-- Every compact connected simple group has a presentation whose trace sees every automorphism, with the same Lie
algebra dimension (STATED, TRUE [argued, G8 Q287 F1]: SU(N): the defining one; Spin(4k+2): a half-spin; Spin(4k):
`S₊ ⊕ V`; Spin(8): `S₊ ⊕ 2V`; E₆: `27`; Out = 1: any faithful one). -/
def AdmissiblePresentationsExist : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image →
    ∃ g'' : GaugeGroup, g''.IsSimple ∧ ConnectedSpace g''.image ∧ Nonempty (g.image ≃ₜ* g''.image) ∧
      g''.TraceSeesAutomorphisms ∧ Module.finrank ℝ g''.lieAlgebra = Module.finrank ℝ g.lieAlgebra

/-- v5 with the rotation clause, applied to an admissible presentation `g''` of `g`, gives v6 for `g`. -/
theorem isYangMills_of_v5Rot_presentation {g'' : GaugeGroup} (he : Nonempty (g.image ≃ₜ* g''.image))
    (hadm : g''.TraceSeesAutomorphisms)
    (hdim : Module.finrank ℝ g''.lieAlgebra = Module.finrank ℝ g.lieAlgebra) (h : IsYangMillsV5Rot g'' T) :
    IsYangMills g T :=
  ⟨h.qft, ⟨g'', he, hadm, h.lattice⟩, (stressAndInteraction_congr hdim).1 (stressAndInteraction_of_v5Rot h.physics)⟩

/-- v5 with the rotation clause ⇒ v5. -/
theorem isYangMillsV5_of_v5Rot (h : IsYangMillsV5Rot g T) : IsYangMillsV5 g T :=
  ⟨h.qft, h.lattice, stressAndInteractionV5_of_v5Rot h.physics⟩

/-- **Q285's `millennium_of_v5` (after F1), merged with the rotation clause.** Problem level, given that admissible
presentations exist. -/
theorem millennium_of_v5Rot (hex : AdmissiblePresentationsExist) (h : MillenniumYangMillsV5Rot) :
    MillenniumYangMills := by
  intro g hg hc
  obtain ⟨g'', hs'', hc'', he, hadm, hdim⟩ := hex g hg hc
  obtain ⟨T, hT, hgap⟩ := h g'' hs'' hc''
  exact ⟨T, isYangMills_of_v5Rot_presentation he hadm hdim hT, hgap⟩

theorem millenniumV5_of_v5Rot (h : MillenniumYangMillsV5Rot) : MillenniumYangMillsV5 := by
  intro g hg hc
  obtain ⟨T, hT, hgap⟩ := h g hg hc
  exact ⟨T, isYangMillsV5_of_v5Rot hT, hgap⟩

end YangMills.Controls.V5
