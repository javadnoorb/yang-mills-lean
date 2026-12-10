-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/TrivialAndFreeFail.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Statement

/-! # Negative controls for `IsYangMills`

Two kinds of witness that must FAIL the definition, for every gauge group with simple Lie algebra:

1. `not_of_connected_zero`: a theory whose connected two-point functions all vanish at small separations. This covers
   the trivial theory and every theory built from constant (gauge-blind) lattice insertions: their Euclidean
   functions are products of constants, so connected functions vanish. It fails Part C's trace law, because the
   amplitude `3 dim g / π⁴` is nonzero for a simple group.
2. `not_of_wick`: a theory whose Euclidean functions are all Wick polynomials of finitely many generalized free
   fields (Gaussian fields with any two-point functions) fails Part C's `NotWickTheory` (its hypothesis is, verbatim,
   the negation of `NotWickTheory`).

Target v6 (Q283) moved the v5 clause `NotWickOfFree Θ` (the trace ALONE is not a Wick polynomial) out of the Target;
it lives here under its old name (`QFTCandidate.NotWickOfFree`), with `notWickTheory_of_notWickOfFree`: the v5 clause
implies the v6 clause (v6 is a weakening).

These are consistency checks on the definition, not deep theorems: they show that the clauses mean what the
docstring of `YangMillsTarget.Statement` says, for these two witnesses. -/

set_option autoImplicit false
noncomputable section

namespace YangMills.QFTCandidate
open Function

/-- **The v5 clause** (Target v5, moved here by Q283): the field `Θ` is not a Wick polynomial of finitely many
generalized free fields: no such representation reproduces all its Euclidean functions at distinct points. -/
def NotWickOfFree (T : QFTCandidate) (Θ : T.labels.carrier) : Prop :=
  ¬ ∃ (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) (P : WickPolynomial k),
    ∀ (n : ℕ) (y : Fin n → Spacetime), Injective y →
      T.schwingerAt (fun _ : Fin n => Θ) y = wickCorrelationOf W (fun _ => P) y

/-- **v5 clause ⇒ v6 clause.** A joint Wick representation `(k, W, P)` of the theory gives the field `Θ` the
representation `(k, W, P Θ)`. -/
theorem notWickTheory_of_notWickOfFree (T : QFTCandidate) (Θ : T.labels.carrier) (h : T.NotWickOfFree Θ) :
    T.NotWickTheory := by
  rintro ⟨k, W, P, hP⟩
  exact h ⟨k, W, P Θ, fun n y hy => hP n _ y hy⟩

end YangMills.QFTCandidate

namespace YangMills.Controls
open Filter Topology

/-- A simple gauge group has a nonzero Lie algebra. -/
theorem finrank_pos_of_isSimple (g : GaugeGroup) (hg : g.IsSimple) : 0 < Module.finrank ℝ g.lieAlgebra := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := hg.1
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨X, hX⟩, fun h => hXY ?_⟩
  have : X = 0 := by simpa using congrArg Subtype.val h
  simp [this]

/-- **Control 1.** Vanishing connected two-point functions at small separations fail `IsYangMills`. -/
theorem not_of_connected_zero (g : GaugeGroup) (hg : g.IsSimple) (T : QFTCandidate)
    (h : ∀ Θ : T.labels.carrier, ∀ᶠ r in 𝓝[>] (0 : ℝ), T.connectedPair Θ Θ r = 0) : ¬ IsYangMills g T := by
  rintro ⟨_, _, ⟨Tij, σ, _, _, _, hlim, _⟩⟩
  have hzero : Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h (∑ i, Tij i i)] with r hr
    simp [hr]
  have heq := tendsto_nhds_unique hlim hzero
  have hpos : (0 : ℝ) < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 := by
    have := finrank_pos_of_isSimple g hg
    positivity
  have : (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) = 0 := by exact_mod_cast heq
  linarith

/-- **Control 1, Part C alone.** Vanishing connected two-point functions at small separations fail Part C (v6: used
where no `IsYangMills` witness can be assembled, e.g. `Controls.OrderOfLimits.blind_not_validIn`, since Part B now
also asks `TraceSeesAutomorphisms` of the chosen representation). -/
theorem not_partC_of_connected_zero (g : GaugeGroup) (hg : g.IsSimple) (T : QFTCandidate)
    (h : ∀ Θ : T.labels.carrier, ∀ᶠ r in 𝓝[>] (0 : ℝ), T.connectedPair Θ Θ r = 0) : ¬ T.StressAndInteraction g := by
  rintro ⟨Tij, σ, _, _, _, hlim, _⟩
  have hzero : Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h (∑ i, Tij i i)] with r hr
    simp [hr]
  have heq := tendsto_nhds_unique hlim hzero
  have hpos : (0 : ℝ) < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 := by
    have := finrank_pos_of_isSimple g hg
    positivity
  have : (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) = 0 := by exact_mod_cast heq
  linarith

/-- **Control 2.** A theory whose Euclidean functions are Wick polynomials (one per field) of finitely many
generalized free fields fails `IsYangMills`. -/
theorem not_of_wick (g : GaugeGroup) (T : QFTCandidate)
    (h : ∃ (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) (P : T.labels.carrier → WickPolynomial k),
      ∀ (n : ℕ) (a : Fin n → T.labels.carrier) (y : Fin n → Spacetime), Function.Injective y →
        T.schwingerAt a y = QFTCandidate.wickCorrelationOf W (fun i => P (a i)) y) : ¬ IsYangMills g T := by
  rintro ⟨_, _, ⟨Tij, σ, _, _, _, _, hwick, _⟩⟩
  obtain ⟨k, W, P, hP⟩ := h
  exact hwick ⟨k, W, P, hP⟩

end YangMills.Controls
