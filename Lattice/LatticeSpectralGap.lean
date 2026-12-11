-- YangMillsTarget snapshot of `lattice/LatticeSpectralGap.lean` (working repository); text identical to the source except this line and the import lines.
import Gns
import Volume

/-! # A spectral gap for Wilson lattice gauge theory at strong coupling, unconditional

`strongCouplingSpectralGap`: for `0 ≤ β ≤ β₀` (a universal `β₀ > 0`), every gauge group and every
inversion-invariant single-link probability measure, there is a Hilbert space `H` with an infinite-volume
transfer operator `T` (the limit of the finite-lattice reflection-positivity forms: `TransferLimit`, Transfer.lean),
symmetric, with `‖T‖ ≤ 1`, a unit vector `Ω` fixed by `T`, and `‖T w‖ ≤ c β ‖w‖` for every `w ⊥ Ω`, where `c β₀ < 1`:
the spectrum of `T` on the complement of the vacuum lies in `[-cβ, cβ]`, a gap of at least `-log(cβ)` in lattice
units. From `Gns.spectral_gap_of_expectations` and `Volume.expectations_converge`.
Not included: `T ≥ 0` (link reflection positivity). Fixed lattice spacing, small β only. -/

namespace YangMills.Strong
open MeasureTheory

theorem strongCouplingSpectralGap : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ),
      0 ≤ β → β ≤ β₀ →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (L : TransferLimit g haar β H), ‖L.T‖ ≤ 1 ∧ ∀ w : H, inner ℂ L.Ω w = 0 → ‖L.T w‖ ≤ c * β * ‖w‖ := by
  obtain ⟨β₀, c, h0, hc, hcb, h⟩ := spectral_gap_of_expectations
  have hv : 0 < volBeta := by unfold volBeta animalConst; positivity
  refine ⟨min β₀ volBeta, c, lt_min h0 hv, hc, lt_of_le_of_lt ?_ hcb, ?_⟩
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
  · intro g haar _ _ β hβ hβ'
    exact h g haar β hβ (hβ'.trans (min_le_left _ _))
      (expectations_converge g haar hβ (hβ'.trans (min_le_right _ _)))

end YangMills.Strong

#print axioms YangMills.Strong.strongCouplingSpectralGap
