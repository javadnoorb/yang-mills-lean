-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/WardRotation.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Controls.V5

/-! # Controls for the v6 rotation Ward identity `WardRotation` (Q284; adopted 2026-12-10)

From `drafts/q284/WardRotationV6.lean` (study `notes/study-Q284-rotation-ward-v6-2026-12-10.md` §4). The clause
itself (`planeMotion`, `QFTCandidate.rotationFlux`, `QFTCandidate.WardRotation`) is now in
`YangMillsTarget.Statement`, as the last conjunct of `StressAndInteraction`.

**Proved:** `StressAndInteractionV6.toV5` of the draft, retargeted to the merged v6:
`Controls.V5.stressAndInteraction_toNoRotation` (v6 Part C ⇒ v6 Part C without the rotation clause; the draft's
"v5" is v5 with Q283's Wick clause), restated here as `ToNoRotation`/`toNoRotation`.

**Stated only (proofs owed; the draft's unproved theorems become named `Prop`s):**
* `WardRotationOrbitalOnly` (mutant clause; must be FALSE for every theory with a non-scalar field; false for free
  Maxwell numerically, `drafts/q284/q284_rotation_ward_maxwell.py`; no free-Maxwell `QFTCandidate` exists in Lean).
* `SpinTrivialOfOrbitalOnly` (TRUE; algebra: a bump `χ`, the clause, the mutant, `mul_zero`).
* `WardRotationNeg` (TRUE; `(−T, −σ)` symmetry; `multilinear` at separated points, `integral_neg`, a null set).
* `ExistsProperLorentzPlaneMotion`, `ExistsPlaneFamily` (TRUE; non-vacuity of the quantifier over `ρ`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.WardRotationV6
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators ContDiff
open YangMills.Controls.V5

/-! ## v6 Part C ⇒ v6 Part C without the rotation clause (proved) -/

/-- The rotation clause admits no new witness: dropping it weakens Part C. -/
def ToNoRotation : Prop :=
  ∀ (g : GaugeGroup) (T : QFTCandidate), T.StressAndInteraction g → StressAndInteractionNoRotation T g

theorem toNoRotation : ToNoRotation := by
  intro g T h
  exact stressAndInteraction_toNoRotation h

/-! ## The mutant clause: `T` generating orbital rotations only -/

/-- MUTANT: the rotation flux vanishes (no spin term). False for free Maxwell (numerically, `B = F_ab`, max
|flux| = 6.1e-2 against |RHS − flux| ≤ 3e-14 for the true clause; `B = T_kl`: 1.9e-2) and expected false for
Yang–Mills (`B = T_kl`, `q = T_mn`). -/
def WardRotationOrbitalOnly (T : QFTCandidate) (Tij : Axis → Axis → T.labels.carrier) : Prop :=
  ∀ (n : ℕ) (B : T.labels.carrier) (q : Fin n → T.labels.carrier) (x₀ : Spacetime) (xs : Fin n → Spacetime)
    (a b : Axis) (χ : Spacetime → ℝ),
    a ≠ timeAxis → a ≠ b →
    Injective (Fin.cons x₀ xs : Fin (n+1) → Spacetime) → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ y in 𝓝 x₀, χ y = 1) → (∀ k, ∀ᶠ y in 𝓝 (xs k), χ y = 0) →
    T.rotationFlux Tij B q x₀ xs a b χ = 0

/-- CONTROL (TRUE; stated, owed; algebra only): the clause and the mutant together force every field to be rotation-
and boost-invariant to first order inside every correlation. So the mutant is incompatible with the clause in any
theory with a non-scalar field (in Yang–Mills: `T` itself, by law 1's spin-2 structure). Proof plan: choose `χ` (a
smooth bump, `ContDiffBump`, equal to 1 near `x₀` and 0 near each `xs k`; it exists since the points are distinct),
apply the clause, rewrite the flux by the mutant, `mul_zero`. -/
def SpinTrivialOfOrbitalOnly : Prop :=
  ∀ (T : QFTCandidate) (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ),
    T.WardRotation Tij σ → WardRotationOrbitalOnly T Tij →
    ∀ (n : ℕ) (B : T.labels.carrier) (q : Fin n → T.labels.carrier) (x₀ : Spacetime) (xs : Fin n → Spacetime)
      (a b : Axis) (ρ : ℝ → T.theory.poincare.Symmetry),
      a ≠ timeAxis → a ≠ b →
      (∀ s, (T.theory.poincare.coordinates (ρ s)).2 = 0 ∧
        ∀ x, (T.theory.poincare.coordinates (ρ s)).1.val.val x = planeMotion a b s x) →
      Injective (Fin.cons x₀ xs : Fin (n+1) → Spacetime) →
      HasDerivAt (fun s : ℝ => T.schwingerAt (Fin.cons (T.theory.poincare.onLabels (ρ s) B) q) (Fin.cons x₀ xs))
        0 0

/-- CONTROL (TRUE; stated, owed): sign symmetry, as for `WardTranslation`: `(−T, −σ)` satisfies the clause if
`(T, σ)` does (needs `multilinear` at separated points and `integral_neg`; the excluded points are a null set). -/
def WardRotationNeg : Prop :=
  ∀ (T : QFTCandidate), T.QFTAxioms → ∀ (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ),
    T.WardRotation Tij σ → T.WardRotation (fun i j => -Tij i j) (-σ)

/-! ## Non-vacuity of the quantifier over `ρ` (stated, owed) -/

/-- CONTROL (TRUE; stated, owed): `planeMotion a b s` is a proper orthochronous Lorentz transformation (det 1 by
`cos² + sin² = 1` resp. `cosh² − sinh² = 1`; it preserves `minkowskiSquare`; it maps `forwardCone` onto itself, for
boosts because `cosh s ≥ |sinh s|`). -/
def ExistsProperLorentzPlaneMotion : Prop :=
  ∀ (a b : Axis) (s : ℝ), a ≠ timeAxis → a ≠ b →
    ∃ Λ : ProperLorentz, ∀ x, Λ.val.val x = planeMotion a b s x

/-- CONTROL (TRUE; stated, owed; from the previous one and `coordinates.symm`): every Poincaré action has the
families `ρ` the clause quantifies over. -/
def ExistsPlaneFamily : Prop :=
  ∀ (H : HilbertSpace) (Labels : FieldLabels) (P : PoincareAction H Labels) (a b : Axis),
    a ≠ timeAxis → a ≠ b →
    ∃ ρ : ℝ → P.Symmetry, ∀ s, (P.coordinates (ρ s)).2 = 0 ∧
      ∀ x, (P.coordinates (ρ s)).1.val.val x = planeMotion a b s x

end YangMills.Controls.WardRotationV6
