-- YangMillsTarget snapshot of `lattice/PositiveSpec.lean` (working repository); text identical to the source except this line and the import lines.
import LatticeSpectralGap

/-! # Positivity of the transfer operator (link reflection positivity): the statements

Written as statements before any proof.

`TransferLimit g haar β H` (Transfer.lean) is an infinite-volume transfer operator `T` for one time step, pinned
down on a dense set by the limits of the finite-lattice reflection-positivity forms. `Transfer.lean` proves
reflection positivity for the SITE reflection (through a time slice of sites), which gives `⟨x, T^(2k) x⟩ ≥ 0`
and the symmetry of `T`, but not `T ≥ 0`. Positivity of `T` itself is the content of reflection positivity for
the LINK reflection (through the plane halfway between two time slices; Osterwalder–Seiler 1978), which holds for
the Wilson action with `β ≥ 0`. With `T ≥ 0` and the gap, `H = -log T` is a genuine nonnegative Hamiltonian on
the complement of the vacuum with spectrum in `[-log(cβ), ∞)`.

Targets:
* `TransferPositive`: every infinite-volume transfer operator at `β ≥ 0` is positive, `⟨x, T x⟩ ≥ 0`. Stated for
  EVERY `TransferLimit`, so it is a statement about the lattice measure, not about one construction; not vacuous,
  since `strongCouplingSpectralGap` constructs a `TransferLimit` for `0 ≤ β ≤ β₀`.
* `StrongCouplingPositiveGap`: `strongCouplingSpectralGap` with positivity added.

Hypotheses: `haar` a left-invariant probability measure (on the compact group: the Haar measure), invariant
under inversion. Left invariance is NECESSARY: the first version of this file assumed only
inversion invariance, and a counterexample was found (`g = U(2)`, `haar` uniform on
`{diag(1,-1), R, R⁻¹}` with `R` the rotation by `π/2`, `A` = the (2,1) entry of one spatial link at `t = 0`:
`⟨J A, T J A⟩ = -4β/81 + O(β²) < 0`), because the expected crossing time link `E[V]` is then Hermitian but
not positive.

Not said: anything for `β < 0` (link reflection positivity fails there in general), the continuum. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open MeasureTheory

/-- **Target 1.** -/
def TransferPositive : Prop :=
  ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
    [haar.IsMulLeftInvariant] (β : ℝ),
    0 ≤ β → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : TransferLimit g haar β H) (x : H),
      0 ≤ (inner ℂ x (L.T x)).re

/-- **Target 2.** The strong-coupling spectral gap with a positive transfer operator. -/
def StrongCouplingPositiveGap : Prop :=
  ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
    [haar.IsMulLeftInvariant] (β : ℝ),
      0 ≤ β → β ≤ β₀ →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (L : TransferLimit g haar β H), ‖L.T‖ ≤ 1 ∧ (∀ x : H, 0 ≤ (inner ℂ x (L.T x)).re) ∧
          ∀ w : H, inner ℂ L.Ω w = 0 → ‖L.T w‖ ≤ c * β * ‖w‖

end YangMills.Strong
