-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/Representations.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Controls.V5
import YangMillsTarget.Controls.ConnectedGroups

/-! # Controls for the representation choice of Target v6 (Q285; adopted 2026-12-10)

From `drafts/q285/Representations.lean` (study `notes/study-Q285-representations-v6-2026-12-10.md` §3.2). Target v6
changes one field of `IsYangMills`: Part B may use any faithful unitary representation of the group, i.e. a
`GaugeGroup` `g'` with `g.image ≃ₜ* g'.image` (`ContinuousMulEquiv`).

0. G8 (Q287) fix F1: the chosen `g'` must satisfy `GaugeGroup.TraceSeesAutomorphisms` (every trace-preserving
   continuous automorphism is inner); otherwise SU(3) in `3 ⊕ 3̄` hides the C-odd sector from `closed`.
   `notTraceSees_of_outer` (PROVED, the bite of the condition): a trace-preserving non-inner automorphism violates
   it. The concrete mutant (SU(3) in `3 ⊕ 3̄` fails the condition: charge conjugation `diag(U, Ū) ↦ diag(Ū, U)` is
   trace-preserving and not inner) is NOT formalized: the package has no SU(3) `GaugeGroup` yet. `SU2TraceSees`
   (STATED, TRUE): SU(2) in its defining representation satisfies the condition (Out = 1).
1. `isYangMills_of_v5`, `millennium_of_v5` of the draft: after F1, `isYangMills_of_v5` is false (for `g = 3 ⊕ 3̄`,
   `g' := g` is not admitted); with Q284's rotation clause merged in, the forms that hold are
   `Controls.V5.isYangMills_of_v5Rot` (presentations that see every automorphism) and
   `Controls.V5.millennium_of_v5Rot` (problem level, under the STATED `Controls.V5.AdmissiblePresentationsExist`).
   PROVED there.
2. `RepChoiceNontrivial` (the new freedom is real; intended witness SU(2) in `fund` and in `fund ⊕ 1`). STATED.
3. `SwapSU2SO3` (MUTANT, must be FALSE): NOT included: it needs `so3Group` (`targets/NonSCReduction.lean`), which
   is not part of the Target package; copying it in is a separate step (byte-identical copy, `check_copies`).
4. `SwapSU2Pm` (MUTANT, must be FALSE; the cheap form of 3): SU(2) is not isomorphic to the disconnected
   `pmGroup = {u ∈ U(2) : det u = ±1}` (same Lie algebra su(2)). PROVED (`notSwapSU2Pm`): a homeomorphism carries
   connectedness, and `pmGroup.image` is not connected.
5. `IsYangMillsCongr` (the clause is a property of the group, given equal Lie algebra dimensions). PROVED
   (`isYangMillsCongr`): Part B composes the isomorphisms, Part C rewrites the dimension, Part A does not mention the
   group; the automorphism condition is about `g'` only. (The dimension hypothesis is redundant mathematically;
   proving that in Lean is optional.)

`Controls/ConnectedGroups.lean` does NOT change. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.Representations
open YangMills YangMills.Controls.ConnectedGroups

/-! ## 0. The automorphism condition of F1 -/

/-- The bite of `TraceSeesAutomorphisms`: a trace-preserving automorphism that is not inner violates it. -/
theorem notTraceSees_of_outer (g' : GaugeGroup) (φ : g'.image ≃ₜ* g'.image)
    (htr : ∀ u : g'.image, (φ u).1.1.trace = u.1.1.trace)
    (hout : ¬ ∃ h : g'.image, ∀ u : g'.image, φ u = h * u * h⁻¹) : ¬ g'.TraceSeesAutomorphisms :=
  fun hs => hout (hs φ htr)

/-- (STATED, TRUE) SU(2) in its defining representation sees every automorphism (SU(2) has no outer ones). -/
def SU2TraceSees : Prop := su2Group.TraceSeesAutomorphisms

/-! ## 2. The representation choice is a real freedom (stated) -/

/-- (2) Two presentations of different matrix size of one simple group, isomorphic as topological groups (intended
witness: SU(2) in `fund` and in `fund ⊕ 1`). -/
def RepChoiceNontrivial : Prop :=
  ∃ g g' : GaugeGroup, g.IsSimple ∧ g.n ≠ g'.n ∧ Nonempty (g.image ≃ₜ* g'.image)

/-! ## 4. The group cannot be traded for a disconnected one with the same Lie algebra (proved) -/

/-- (4) MUTANT, must be false: SU(2) and the disconnected `pmGroup` (same Lie algebra) are isomorphic. -/
def SwapSU2Pm : Prop := Nonempty (su2Group.image ≃ₜ* pmGroup.image)

def NotSwapSU2Pm : Prop := ¬ SwapSU2Pm

theorem notSwapSU2Pm : NotSwapSU2Pm := by
  intro h
  obtain ⟨e⟩ := h
  haveI : ConnectedSpace su2Group.image := connected_of_su suSub fun _ => Iff.rfl
  exact pm_not_connected (Function.Surjective.connectedSpace e.toHomeomorph.surjective e.toHomeomorph.continuous)

/-! ## 5. The clause depends only on the group (proved) -/

/-- (5) Transport of `IsYangMills` along an isomorphism. -/
def IsYangMillsCongr : Prop :=
  ∀ (g₁ g₂ : GaugeGroup) (T : QFTCandidate), Nonempty (g₁.image ≃ₜ* g₂.image) →
    Module.finrank ℝ g₁.lieAlgebra = Module.finrank ℝ g₂.lieAlgebra →
    (IsYangMills g₁ T ↔ IsYangMills g₂ T)

theorem isYangMillsCongr : IsYangMillsCongr := by
  intro g₁ g₂ T he hdim
  obtain ⟨e⟩ := he
  constructor
  · rintro ⟨hA, ⟨g', ⟨e'⟩, hadm, hB⟩, hC⟩
    exact ⟨hA, ⟨g', ⟨e.symm.trans e'⟩, hadm, hB⟩, (Controls.V5.stressAndInteraction_congr hdim).1 hC⟩
  · rintro ⟨hA, ⟨g', ⟨e'⟩, hadm, hB⟩, hC⟩
    exact ⟨hA, ⟨g', ⟨e.trans e'⟩, hadm, hB⟩, (Controls.V5.stressAndInteraction_congr hdim).2 hC⟩

end YangMills.Controls.Representations
