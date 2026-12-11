-- YangMillsTarget snapshot of `lattice/Volume.lean` (working repository); text identical to the source except this line and the import lines.
import Transfer

/-! # The infinite-volume limit of strong-coupling Wilson lattice gauge theory

Setting: as in `StrongCoupling.lean` / `Transfer.lean` (periodic lattice `(ℤ/l)⁴`, gauge group a closed subgroup
of `U(n+1)`, Wilson action, FIXED lattice spacing, `0 ≤ β ≤ volBeta`). No continuum limit.

## Proved (no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`)

* `expectation_near_box`: for a local observable `A` of `ℤ⁴` with support in the cube of radius `ρ`
  (`A.InBox ρ`), every `d` and every side `l ≥ 2 (ρ + d) + 2`:
  `|⟨A⟩_l - boxExpect (ρ + d) A| ≤ 24 |supp A| ‖A‖ (cβ)^d`, where `boxExpect r A` is the expectation of `A` with
  FREE boundary conditions in the cube of radius `r` of `ℤ⁴`, a number that does not depend on `l`.
* `expectation_cauchy`, `expectation_cauchy_explicit`: `|⟨A⟩_l - ⟨A⟩_l'| ≤ 48 |supp A| ‖A‖ (cβ)^d` for
  `l, l' ≥ 2 (ρ + d) + 2`.
* `expectation_tendsto`: `⟨A⟩_l → infExpect A` as `l → ∞`; `expectation_rate`: the rate.
* `rpForm_tendsto`: `rpForm (2m) (A.onTorus (2m)) (B.onTorus (2m) ∘ timeShift k) → rpLimit A B k` as `m → ∞`,
  the limit that `TransferLimit.limit` asks for (`rpLimit A B k = infExpect (rpObs A B k)`).

## Method (no cluster expansion; nonnegative activities only)

The two volumes are not compared directly. On ONE torus of side `l`, the Wilson law is compared with the law
whose weight keeps only the plaquettes of a set `B` (`free_boundary_bound`): two independent copies `(U, U')`,
the first with the full weight, the second with the weight of `B`; the product weight is `∏_p (1 + τ_p)` with
`τ_p = (1 + ρ_p(U)) (1 + ρ_p(U')) - 1` for `p ∈ B` and `τ_p = ρ_p(U)` otherwise, all nonnegative; the term of a
plaquette set `Q` vanishes by the exchange `U ↔ U'` on the links of the plaquettes of `Q` attached to `supp A`,
unless one of those lies outside `B`; such `Q` contain a connected set of at least `d` plaquettes touching
`supp A`; partial sums are at most the full sum (`polymer_ratio_bound`), and the connected sets are counted by
`linkers_sum_le`. With `B` the image of the cube of `ℤ⁴`, the truncated expectation is an integral over the
links of the cube and is the same number on every torus in which the cube embeds (`integral_unroll`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open Function Filter Set MeasureTheory TopologicalSpace YangMills.Controls
open scoped Topology BigOperators Classical ComplexConjugate

/-! ## 1. Abstract: a polymer system with nonnegative activities -/

section AbstractPolymer
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- The sets containing a member of `𝒢` weigh at most `Σ_{Γ ∈ 𝒢} ε^{|Γ|}` times the full sum. -/
theorem polymer_bad_sum_le (W : Finset I → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hW : ∀ Q, 0 ≤ W Q)
    (hsd : ∀ Q Γ : Finset I, Γ ⊆ Q → W Q ≤ ε ^ Γ.card * W (Q \ Γ)) (𝒢 : Finset (Finset I)) :
    ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => ∃ Γ ∈ 𝒢, Γ ⊆ Q), W Q ≤
      (∑ Γ ∈ 𝒢, ε ^ Γ.card) * ∑ Q : Finset I, W Q := by
  have h1 : ∀ Γ : Finset I,
      ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => Γ ⊆ Q), W Q ≤
        ε ^ Γ.card * ∑ Q : Finset I, W Q := by
    intro Γ
    calc ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => Γ ⊆ Q), W Q
        ≤ ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => Γ ⊆ Q), ε ^ Γ.card * W (Q \ Γ) :=
          Finset.sum_le_sum fun Q hQ => hsd Q Γ (Finset.mem_filter.mp hQ).2
      _ = ε ^ Γ.card * ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => Γ ⊆ Q), W (Q \ Γ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hε _)
          rw [← Finset.sum_image (f := W) (g := fun Q : Finset I => Q \ Γ)
            (fun Q hQ Q' hQ' h => by
              have a := (Finset.mem_filter.mp hQ).2
              have b := (Finset.mem_filter.mp hQ').2
              have h' : Q \ Γ = Q' \ Γ := h
              rw [← Finset.sdiff_union_of_subset a, ← Finset.sdiff_union_of_subset b, h'])]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun Q _ _ => hW Q
  have h0 : ∀ (Q Γ : Finset I), 0 ≤ (if Γ ⊆ Q then W Q else 0) := by
    intro Q Γ; split_ifs
    · exact hW Q
    · exact le_rfl
  calc ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => ∃ Γ ∈ 𝒢, Γ ⊆ Q), W Q
      ≤ ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => ∃ Γ ∈ 𝒢, Γ ⊆ Q),
          ∑ Γ ∈ 𝒢, (if Γ ⊆ Q then W Q else 0) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨Γ, hΓ, hsub⟩ := (Finset.mem_filter.mp hQ).2
        calc W Q = (if Γ ⊆ Q then W Q else 0) := by rw [if_pos hsub]
          _ ≤ _ := Finset.single_le_sum (f := fun Γ => if Γ ⊆ Q then W Q else 0)
              (fun Γ _ => h0 Q Γ) hΓ
    _ ≤ ∑ Q : Finset I, ∑ Γ ∈ 𝒢, (if Γ ⊆ Q then W Q else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun Q _ _ => Finset.sum_nonneg fun Γ _ => h0 Q Γ
    _ = ∑ Γ ∈ 𝒢, ∑ Q : Finset I, (if Γ ⊆ Q then W Q else 0) := Finset.sum_comm
    _ = ∑ Γ ∈ 𝒢, ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => Γ ⊆ Q), W Q :=
        Finset.sum_congr rfl fun Γ _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ Γ ∈ 𝒢, ε ^ Γ.card * ∑ Q : Finset I, W Q := Finset.sum_le_sum fun Γ _ => h1 Γ
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- **Ratio bound for a polymer system with nonnegative activities.** Activities `0 ≤ τ_i ≤ ε` on a finite
measure space, a bounded observable `F` whose polymer terms vanish for every set of polymers containing no
member of `𝒢`: then `|∫ ∏ (1 + τ_i) F| ≤ ‖F‖ (Σ_{Γ ∈ 𝒢} ε^{|Γ|}) ∫ ∏ (1 + τ_i)`. -/
theorem polymer_ratio_bound (π : Measure Ω) [IsFiniteMeasure π] (τ : I → Ω → ℝ)
    (hτm : ∀ i, Measurable (τ i)) (ε : ℝ) (hε : 0 ≤ ε) (h0 : ∀ i z, 0 ≤ τ i z)
    (h1 : ∀ i z, τ i z ≤ ε) (F : Ω → ℂ) (hF : Measurable F) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ z, ‖F z‖ ≤ b) (𝒢 : Finset (Finset I))
    (hvan : ∀ Q : Finset I, (∀ Γ ∈ 𝒢, ¬ Γ ⊆ Q) →
      ∫ z, ((∏ i ∈ Q, τ i z : ℝ) : ℂ) * F z ∂π = 0) :
    ‖∫ z, ((∏ i, (1 + τ i z) : ℝ) : ℂ) * F z ∂π‖ ≤
      b * (∑ Γ ∈ 𝒢, ε ^ Γ.card) * ∫ z, ∏ i, (1 + τ i z) ∂π := by
  have hpm : ∀ Q : Finset I, Measurable fun z => ∏ i ∈ Q, τ i z := fun Q =>
    Finset.measurable_prod _ fun i _ => hτm i
  have hp0 : ∀ (Q : Finset I) z, 0 ≤ ∏ i ∈ Q, τ i z := fun Q z =>
    Finset.prod_nonneg fun i _ => h0 i z
  have hple : ∀ (Q : Finset I) z, ∏ i ∈ Q, τ i z ≤ ε ^ Q.card := fun Q z => by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => h0 i z) (fun i _ => h1 i z)
  have hpi : ∀ Q : Finset I, Integrable (fun z => ∏ i ∈ Q, τ i z) π := fun Q =>
    Integrable.of_bound (hpm Q).aestronglyMeasurable (ε ^ Q.card) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp0 Q z)]; exact hple Q z)
  let W : Finset I → ℝ := fun Q => ∫ z, ∏ i ∈ Q, τ i z ∂π
  let T : Finset I → ℂ := fun Q => ∫ z, ((∏ i ∈ Q, τ i z : ℝ) : ℂ) * F z ∂π
  have hW0 : ∀ Q, 0 ≤ W Q := fun Q => integral_nonneg (hp0 Q)
  have hsd : ∀ Q Γ : Finset I, Γ ⊆ Q → W Q ≤ ε ^ Γ.card * W (Q \ Γ) := by
    intro Q Γ h
    change ∫ z, ∏ i ∈ Q, τ i z ∂π ≤ ε ^ Γ.card * ∫ z, ∏ i ∈ Q \ Γ, τ i z ∂π
    rw [← integral_const_mul]
    refine integral_mono (hpi Q) ((hpi (Q \ Γ)).const_mul _) fun z => ?_
    have e : ∏ i ∈ Q, τ i z = (∏ i ∈ Γ, τ i z) * ∏ i ∈ Q \ Γ, τ i z :=
      (Finset.prod_sdiff h).symm.trans (mul_comm _ _)
    change ∏ i ∈ Q, τ i z ≤ ε ^ Γ.card * ∏ i ∈ Q \ Γ, τ i z
    rw [e]
    exact mul_le_mul_of_nonneg_right (hple Γ z) (hp0 _ z)
  have hnorm : ∀ (Q : Finset I) z, ‖((∏ i ∈ Q, τ i z : ℝ) : ℂ) * F z‖ ≤ b * ∏ i ∈ Q, τ i z := by
    intro Q z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 Q z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb z) (hp0 Q z)
  have hint : ∀ Q : Finset I, Integrable (fun z => ((∏ i ∈ Q, τ i z : ℝ) : ℂ) * F z) π := fun Q =>
    Integrable.mono' ((hpi Q).const_mul b)
      ((Complex.measurable_ofReal.comp (hpm Q)).mul hF).aestronglyMeasurable
      (Eventually.of_forall (hnorm Q))
  have hT : ∀ Q, ‖T Q‖ ≤ b * W Q := by
    intro Q
    calc ‖T Q‖ ≤ ∫ z, b * ∏ i ∈ Q, τ i z ∂π :=
          norm_integral_le_of_norm_le ((hpi Q).const_mul _) (Eventually.of_forall (hnorm Q))
      _ = _ := integral_const_mul _ _
  have hexp : ∀ z, ∏ i, (1 + τ i z) = ∑ Q : Finset I, ∏ i ∈ Q, τ i z := fun z => by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have hden : ∫ z, ∏ i, (1 + τ i z) ∂π = ∑ Q : Finset I, W Q := by
    simp only [hexp]
    exact integral_finsetSum _ fun Q _ => hpi Q
  have hnum : ∫ z, ((∏ i, (1 + τ i z) : ℝ) : ℂ) * F z ∂π = ∑ Q : Finset I, T Q := by
    have hw : ∀ z, ((∏ i, (1 + τ i z) : ℝ) : ℂ) * F z =
        ∑ Q : Finset I, ((∏ i ∈ Q, τ i z : ℝ) : ℂ) * F z := by
      intro z
      rw [hexp, ← Finset.sum_mul]
      push_cast
      rfl
    simp only [hw]
    exact integral_finsetSum _ fun Q _ => hint Q
  rw [hnum, hden]
  calc ‖∑ Q : Finset I, T Q‖ ≤ ∑ Q : Finset I, ‖T Q‖ := norm_sum_le _ _
    _ = ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => ∃ Γ ∈ 𝒢, Γ ⊆ Q), ‖T Q‖ := by
        refine (Finset.sum_filter_of_ne fun Q _ hQ => ?_).symm
        by_contra hno
        push Not at hno
        exact hQ (by rw [show T Q = 0 from hvan Q hno, norm_zero])
    _ ≤ ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => ∃ Γ ∈ 𝒢, Γ ⊆ Q), b * W Q :=
        Finset.sum_le_sum fun Q _ => hT Q
    _ = b * ∑ Q ∈ Finset.univ.filter (fun Q : Finset I => ∃ Γ ∈ 𝒢, Γ ⊆ Q), W Q :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ b * ((∑ Γ ∈ 𝒢, ε ^ Γ.card) * ∑ Q : Finset I, W Q) :=
        mul_le_mul_of_nonneg_left (polymer_bad_sum_le W ε hε hW0 hsd 𝒢) hb0
    _ = _ := by ring

/-- The coordinates along an injection: a marginal of a product of probability measures. -/
theorem comp_injective_preserving {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : κ → ι) (hf : Injective f) :
    MeasurePreserving (fun (U : ι → X) (k : κ) => U (f k)) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : κ => μ) := by
  have hm : Measurable fun (U : ι → X) (k : κ) => U (f k) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (U : ι → X) (k : κ) => U (f k)) ⁻¹' (Set.pi univ s) =
      Set.pi univ (Function.extend f s fun _ => univ) := by
    ext U
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro h e
      by_cases he : ∃ k, f k = e
      · obtain ⟨k, rfl⟩ := he
        rw [hf.extend_apply]; exact h k
      · rw [Function.extend_apply' _ _ _ he]; trivial
    · intro h k
      have := h (f k)
      rwa [hf.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  calc ∏ e, μ (Function.extend f s (fun _ => univ) e)
      = ∏ e ∈ Finset.univ.image f, μ (Function.extend f s (fun _ => univ) e) := by
        refine (Finset.prod_subset (Finset.subset_univ _) fun e _ he => ?_).symm
        have : ¬ ∃ k, f k = e := fun ⟨k, hk⟩ =>
          he (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
        rw [Function.extend_apply' _ _ _ this]
        exact measure_univ
    _ = ∏ k, μ (Function.extend f s (fun _ => univ) (f k)) :=
        Finset.prod_image fun a _ b _ h => hf h
    _ = ∏ k, μ (s k) := Finset.prod_congr rfl fun k _ => by rw [hf.extend_apply]

end AbstractPolymer

/-! ## 2. One torus: the Wilson law against the law of a set of plaquettes -/

section FreeBoundary
variable {g : GaugeGroup} {l : ℕ+}

/-- The weight that keeps only the plaquettes of `B`: `∏_{p ∈ B} (1 + ρ_p)`. -/
def freeWeight (β : ℝ) (B : Finset (Plaq l)) (U : Configuration g l) : ℝ :=
  ∏ p ∈ B, (1 + activity β U p)

theorem freeWeight_measurable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (B : Finset (Plaq l)) :
    Measurable fun U : Configuration g l => freeWeight β B U :=
  Finset.measurable_prod _ fun p _ => (activity_measurable g l β p).const_add 1

theorem one_le_freeWeight {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Plaq l)) (U : Configuration g l) :
    1 ≤ freeWeight β B U := by
  unfold freeWeight
  calc (1:ℝ) = ∏ _p ∈ B, (1:ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
        (fun p _ => by linarith [activity_nonneg hβ U p])

theorem freeWeight_le {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Plaq l)) (U : Configuration g l) :
    freeWeight β B U ≤ Real.exp (2 * β) ^ B.card := by
  unfold freeWeight
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun p _ => by linarith [activity_nonneg hβ U p])
    (fun p _ => by linarith [activity_le hβ U p])

theorem freeWeight_integrable (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (B : Finset (Plaq l)) :
    Integrable (fun U : Configuration g l => freeWeight β B U) (prior g l haar) :=
  Integrable.of_bound (freeWeight_measurable g l β B).aestronglyMeasurable
    (Real.exp (2 * β) ^ B.card) (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (one_le_freeWeight hβ B U))]
      exact freeWeight_le hβ B U)

theorem freeWeight_integral_pos (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (B : Finset (Plaq l)) :
    0 < ∫ U : Configuration g l, freeWeight β B U ∂prior g l haar := by
  have h := integral_mono (integrable_const (1:ℝ)) (freeWeight_integrable g l hβ haar B)
    (fun U => one_le_freeWeight hβ B U)
  have h1 : ∫ _U : Configuration g l, (1:ℝ) ∂prior g l haar = 1 := by simp
  rw [h1] at h
  linarith

theorem freeWeight_mul_integrable (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (B : Finset (Plaq l))
    (A : Configuration g l → ℂ) (hAm : Measurable A) (a : ℝ) (ha : ∀ U, ‖A U‖ ≤ a) :
    Integrable (fun U : Configuration g l => (freeWeight β B U : ℂ) * A U) (prior g l haar) :=
  integrable_bdd _ _ ((Complex.measurable_ofReal.comp (freeWeight_measurable g l β B)).mul hAm)
    (Real.exp (2 * β) ^ B.card * a) fun U => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans (one_le_freeWeight hβ B U))]
      exact mul_le_mul (freeWeight_le hβ B U) (ha U) (norm_nonneg _) (by positivity)

/-- Expectations in the Wilson law as ratios for the weight `∏_p (1 + ρ_p)` over all plaquettes. -/
theorem expectation_eq_freeWeight (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (F : Configuration g l → ℂ) :
    ∫ U, F U ∂wilsonLaw g l β haar =
      (∫ U, (freeWeight β Finset.univ U : ℂ) * F U ∂prior g l haar) /
        ((∫ U : Configuration g l, freeWeight β Finset.univ U ∂prior g l haar : ℝ) : ℂ) := by
  have hc : ((Real.exp (-(2 * β) * Fintype.card (Plaq l)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have e2 : ∀ U : Configuration g l, weight β U =
      Real.exp (-(2 * β) * Fintype.card (Plaq l)) * freeWeight β Finset.univ U := fun U =>
    weight_eq_prod β U
  have e1 : ∀ U : Configuration g l, (weight β U : ℂ) * F U =
      ((Real.exp (-(2 * β) * Fintype.card (Plaq l)) : ℝ) : ℂ) *
        ((freeWeight β Finset.univ U : ℂ) * F U) := by
    intro U; rw [e2]; push_cast; ring
  rw [integral_wilsonLaw]
  unfold partition
  simp only [e1]
  simp only [e2]
  rw [integral_const_mul, integral_const_mul, Complex.ofReal_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ hc, div_eq_inv_mul]

/-- The activity of a plaquette in the system of two copies, the second of which only has the plaquettes
of `B`. -/
def tau (β : ℝ) (B : Finset (Plaq l)) (p : Plaq l)
    (z : Configuration g l × Configuration g l) : ℝ :=
  if p ∈ B then sig β z p else activity β z.1 p

theorem tau_measurable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (B : Finset (Plaq l)) (p : Plaq l) :
    Measurable fun z : Configuration g l × Configuration g l => tau β B p z := by
  by_cases h : p ∈ B
  · simp only [tau, if_pos h]; exact sig_measurable g l β p
  · simp only [tau, if_neg h]; exact (activity_measurable g l β p).comp measurable_fst

theorem tau_nonneg {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Plaq l)) (p : Plaq l)
    (z : Configuration g l × Configuration g l) : 0 ≤ tau β B p z := by
  unfold tau; split_ifs
  · exact sig_nonneg hβ z p
  · exact activity_nonneg hβ z.1 p

theorem tau_le {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Plaq l)) (p : Plaq l)
    (z : Configuration g l × Configuration g l) : tau β B p z ≤ Real.exp (4 * β) - 1 := by
  unfold tau; split_ifs
  · exact sig_le hβ z p
  · have h1 := activity_le hβ z.1 p
    have h2 : Real.exp (2 * β) ≤ Real.exp (4 * β) := Real.exp_le_exp.mpr (by linarith)
    linarith

theorem prod_one_add_tau (β : ℝ) (B : Finset (Plaq l)) (z : Configuration g l × Configuration g l) :
    ∏ p : Plaq l, (1 + tau β B p z) = freeWeight β Finset.univ z.1 * freeWeight β B z.2 := by
  have h : freeWeight β B z.2 =
      ∏ p : Plaq l, (if p ∈ B then 1 + activity β z.2 p else 1) := by
    unfold freeWeight
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h]
  unfold freeWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold tau sig
  split_ifs <;> ring

/-- **Vanishing of a term by the exchange symmetry.** The term of `Q` vanishes unless `Q` contains a
connected set of at least `d` plaquettes with a plaquette on `SA`, when every plaquette outside `B` is at
distance at least `d` from `SA`. -/
theorem free_term_eq_zero (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (Q : Finset (Plaq l)) (SA : Finset (Link l))
    (A : Configuration g l → ℂ) (hAm : Measurable A) (hA : DependsOn A (SA : Set (Link l)))
    (B : Finset (Plaq l)) (d : ℕ)
    (hB : ∀ p, p ∉ B → ∀ e ∈ SA, ∀ x ∈ linkSites e, ∀ t, InPlaq p t → d ≤ siteDist x t)
    (hno : ∀ Γ ∈ linkers SA d, ¬ Γ ⊆ Q) :
    ∫ z, ((∏ p ∈ Q, tau β B p z : ℝ) : ℂ) * (A z.1 - A z.2) ∂prior2 g l haar = 0 := by
  let L : Link l → Prop := swapLinks Q SA
  set Φ : Configuration g l × Configuration g l → ℂ :=
    fun z => ((∏ p ∈ Q, tau β B p z : ℝ) : ℂ) * (A z.1 - A z.2) with hΦ
  have hΦm : Measurable Φ :=
    (Complex.measurable_ofReal.comp
      (Finset.measurable_prod _ fun p _ => tau_measurable g l β B p)).mul
      ((hAm.comp measurable_fst).sub (hAm.comp measurable_snd))
  have hatt : ∀ p, Attached Q SA p → p ∈ B := by
    intro p hat
    by_contra hpB
    obtain ⟨q, ⟨e, he, heq⟩, w, hw⟩ := hat.walk
    obtain ⟨Γ, hΓ, hsub⟩ := exists_linker Q SA (plaqLinks p) d
      (fun e he f hf x hx y hy => hB p hpB e he x hx y (inPlaq_of_link hf y hy)) w hw he heq
      (f := (p.1, p.2.val.1)) (by simp [plaqLinks]) (by simp [plaqLinks])
    exact hno Γ hΓ hsub
  have htau : ∀ z : Configuration g l × Configuration g l, ∀ p ∈ Q,
      tau β B p (swapOn L z) = tau β B p z := by
    intro z p hp
    by_cases hat : Attached Q SA p
    · have h : ∀ e ∈ plaqLinks p, L e := fun e he => Or.inr ⟨p, hat, he⟩
      have e1 : activity β (swapOn L z).1 p = activity β z.2 p :=
        activity_congr β _ _ p fun e he => by simp [swapOn, h e he]
      have e2 : activity β (swapOn L z).2 p = activity β z.1 p :=
        activity_congr β _ _ p fun e he => by simp [swapOn, h e he]
      simp only [tau, if_pos (hatt p hat), sig]
      rw [e1, e2]; ring
    · have h : ∀ e ∈ plaqLinks p, ¬ L e := by
        intro e he hLe
        rcases hLe with hSA | ⟨p', hp', he'⟩
        · exact hat (.base p hp ⟨e, hSA, he⟩)
        · exact hat (.step p' p hp' hp ⟨e, he', he⟩)
      have e1 : activity β (swapOn L z).1 p = activity β z.1 p :=
        activity_congr β _ _ p fun e he => by simp [swapOn, h e he]
      have e2 : activity β (swapOn L z).2 p = activity β z.2 p :=
        activity_congr β _ _ p fun e he => by simp [swapOn, h e he]
      simp only [tau, sig]
      rw [e1, e2]
  have hodd : ∀ z, Φ (swapOn L z) = -Φ z := by
    intro z
    have a1 : A (swapOn L z).1 = A z.2 := hA fun e he => by
      have : L e := Or.inl (Finset.mem_coe.mp he)
      simp [swapOn, this]
    have a2 : A (swapOn L z).2 = A z.1 := hA fun e he => by
      have : L e := Or.inl (Finset.mem_coe.mp he)
      simp [swapOn, this]
    simp only [hΦ]
    rw [a1, a2, Finset.prod_congr rfl (htau z)]
    ring
  have mp := swapOn_preserving g l haar L
  have h1 := integral_map (μ := prior2 g l haar) mp.measurable.aemeasurable (f := Φ)
    hΦm.aestronglyMeasurable
  rw [mp.map_eq] at h1
  simp only [hodd] at h1
  rw [integral_neg] at h1
  exact self_eq_neg.mp h1

/-- **The Wilson law against the law of the plaquettes of `B`**, on one periodic lattice: if every plaquette
outside `B` is at distance at least `d` from the support `SA` of `A`, the two expectations of `A` differ by
at most `2 ‖A‖ Σ_Γ (e^{4β} - 1)^{|Γ|}`, the sum over the connected sets of at least `d` plaquettes with a
plaquette on `SA`. -/
theorem free_boundary_bound (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (SA : Finset (Link l)) (A : Configuration g l → ℂ)
    (hAm : Measurable A) (hA : DependsOn A (SA : Set (Link l))) (a : ℝ) (ha : ∀ U, ‖A U‖ ≤ a)
    (B : Finset (Plaq l)) (d : ℕ)
    (hB : ∀ p, p ∉ B → ∀ e ∈ SA, ∀ x ∈ linkSites e, ∀ t, InPlaq p t → d ≤ siteDist x t) :
    ‖∫ U, A U ∂wilsonLaw g l β haar -
        (∫ U, (freeWeight β B U : ℂ) * A U ∂prior g l haar) /
          ((∫ U : Configuration g l, freeWeight β B U ∂prior g l haar : ℝ) : ℂ)‖ ≤
      2 * a * ∑ Γ ∈ linkers SA d, (Real.exp (4 * β) - 1) ^ Γ.card := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 1)
  have hε0 : 0 ≤ Real.exp (4 * β) - 1 := by
    linarith [Real.one_le_exp (by positivity : (0:ℝ) ≤ 4 * β)]
  have icU : Integrable (fun U : Configuration g l => (freeWeight β Finset.univ U : ℂ))
      (prior g l haar) := (freeWeight_integrable g l hβ haar Finset.univ).ofReal
  have icB : Integrable (fun U : Configuration g l => (freeWeight β B U : ℂ)) (prior g l haar) :=
    (freeWeight_integrable g l hβ haar B).ofReal
  have iAU := freeWeight_mul_integrable g l hβ haar Finset.univ A hAm a ha
  have iAB := freeWeight_mul_integrable g l hβ haar B A hAm a ha
  have hDu := freeWeight_integral_pos g l hβ haar (Finset.univ : Finset (Plaq l))
  have hDf := freeWeight_integral_pos g l hβ haar B
  have key := polymer_ratio_bound (prior2 g l haar) (fun p z => tau β B p z)
    (fun p => tau_measurable g l β B p) (Real.exp (4 * β) - 1) hε0
    (fun p z => tau_nonneg hβ B p z) (fun p z => tau_le hβ B p z) (fun z => A z.1 - A z.2)
    ((hAm.comp measurable_fst).sub (hAm.comp measurable_snd)) (2 * a) (by linarith)
    (fun z => (norm_sub_le _ _).trans (by linarith [ha z.1, ha z.2])) (linkers SA d)
    (fun Q hQ => free_term_eq_zero g l β haar Q SA A hAm hA B d hB hQ)
  have hnum : ∫ z, ((∏ p, (1 + tau β B p z) : ℝ) : ℂ) * (A z.1 - A z.2) ∂prior2 g l haar =
      (∫ U, (freeWeight β Finset.univ U : ℂ) * A U ∂prior g l haar) *
          ((∫ U : Configuration g l, freeWeight β B U ∂prior g l haar : ℝ) : ℂ) -
        ((∫ U : Configuration g l, freeWeight β Finset.univ U ∂prior g l haar : ℝ) : ℂ) *
          ∫ U, (freeWeight β B U : ℂ) * A U ∂prior g l haar := by
    have e : ∀ z : Configuration g l × Configuration g l,
        ((∏ p, (1 + tau β B p z) : ℝ) : ℂ) * (A z.1 - A z.2) =
          ((freeWeight β Finset.univ z.1 : ℂ) * A z.1) * (freeWeight β B z.2 : ℂ) -
            (freeWeight β Finset.univ z.1 : ℂ) * ((freeWeight β B z.2 : ℂ) * A z.2) := by
      intro z; rw [prod_one_add_tau]; push_cast; ring
    simp only [e]
    rw [integral_sub (iAU.mul_prod icB) (icU.mul_prod iAB),
      integral_prod_mul (fun U : Configuration g l => (freeWeight β Finset.univ U : ℂ) * A U)
        (fun U : Configuration g l => (freeWeight β B U : ℂ)),
      integral_prod_mul (fun U : Configuration g l => (freeWeight β Finset.univ U : ℂ))
        (fun U : Configuration g l => (freeWeight β B U : ℂ) * A U),
      integral_complex_ofReal, integral_complex_ofReal]
  have hden : ∫ z, ∏ p, (1 + tau β B p z) ∂prior2 g l haar =
      (∫ U : Configuration g l, freeWeight β Finset.univ U ∂prior g l haar) *
        ∫ U : Configuration g l, freeWeight β B U ∂prior g l haar := by
    simp only [prod_one_add_tau]
    exact integral_prod_mul _ _
  rw [hnum, hden] at key
  rw [expectation_eq_freeWeight]
  generalize (∫ U, (freeWeight β Finset.univ U : ℂ) * A U ∂prior g l haar) = Nu at key ⊢
  generalize (∫ U, (freeWeight β B U : ℂ) * A U ∂prior g l haar) = Nf at key ⊢
  generalize (∫ U : Configuration g l, freeWeight β Finset.univ U ∂prior g l haar) = Du at key hDu ⊢
  generalize (∫ U : Configuration g l, freeWeight β B U ∂prior g l haar) = Df at key hDf ⊢
  have hDu' : (Du : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDu.ne'
  have hDf' : (Df : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDf.ne'
  have hq : Nu / (Du : ℂ) - Nf / (Df : ℂ) = (Nu * Df - Du * Nf) / ((Du : ℂ) * Df) := by
    field_simp
  rw [hq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hDu, abs_of_pos hDf, div_le_iff₀ (by positivity)]
  calc ‖Nu * (Df : ℂ) - (Du : ℂ) * Nf‖ ≤ _ := key
    _ = _ := by ring

end FreeBoundary

/-! ## 3. The cube of `ℤ⁴` and its image in a periodic lattice -/

section Box
variable {g : GaugeGroup}

/-- A plaquette of `ℤ⁴`. -/
abbrev ZPlaq := (Axis → ℤ) × Directions

/-- The plaquette of the periodic lattice under a plaquette of `ℤ⁴`. -/
def projPlaq (l : ℕ+) (p : ZPlaq) : Plaq l := (fun a => ((p.1 a : ℤ) : ZMod l.val), p.2)

theorem cast_add_single (l : ℕ+) (x : Axis → ℤ) (i : Axis) (c : ℤ) :
    (fun a => (((x + Pi.single i c : Axis → ℤ) a : ℤ) : ZMod l.val)) =
      (fun a => ((x a : ℤ) : ZMod l.val)) + Pi.single i (c : ZMod l.val) := by
  funext a
  by_cases h : a = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The activity of a plaquette as a function of its four link variables. -/
def plaqAct (g : GaugeGroup) (β : ℝ) (q : g.image × g.image × g.image × g.image) : ℝ :=
  Real.exp (β * (1 + ((q.1 * (q.2.1 * (q.2.2.1⁻¹ * q.2.2.2⁻¹))).val.val.trace).re /
    ((g.n + 1 : ℕ) : ℝ))) - 1

theorem plaqAct_continuous (g : GaugeGroup) (β : ℝ) : Continuous (plaqAct g β) := by
  unfold plaqAct
  fun_prop

/-- The activity of a plaquette of `ℤ⁴` in a field on `ℤ⁴`. -/
def zact (β : ℝ) (W : ZLink → g.image) (p : ZPlaq) : ℝ :=
  plaqAct g β (W (p.1, p.2.val.1), W (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
    W (p.1 + Pi.single p.2.val.2 1, p.2.val.1), W (p.1, p.2.val.2))

theorem activity_projPlaq {l : ℕ+} (β : ℝ) (U : Configuration g l) (p : ZPlaq) :
    activity β U (projPlaq l p) = zact β (unroll U) p := by
  have h := fun i : Axis => cast_add_single l p.1 i 1
  simp only [Int.cast_one] at h
  unfold activity plaqTrace plaquette zact plaqAct unroll projPlaq projLink
  simp only [h]

theorem zact_measurable (g : GaugeGroup) (β : ℝ) (p : ZPlaq) :
    Measurable fun W : ZLink → g.image => zact β W p := by
  have hm : Measurable fun W : ZLink → g.image =>
      (W (p.1, p.2.val.1), W (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
        W (p.1 + Pi.single p.2.val.2 1, p.2.val.1), W (p.1, p.2.val.2)) :=
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  exact (plaqAct_continuous g β).measurable.comp hm

/-- The plaquettes of `ℤ⁴` with base point in the cube `[-r, r]⁴`. -/
def zbox (r : ℕ) : Finset ZPlaq :=
  (Fintype.piFinset fun _ : Axis => Finset.Icc (-(r : ℤ)) r) ×ˢ Finset.univ

/-- The links of `ℤ⁴` with base point in the cube `[-r, r + 1]⁴`: they include all links of the plaquettes
of `zbox r`. -/
def zboxLinks (r : ℕ) : Finset ZLink :=
  (Fintype.piFinset fun _ : Axis => Finset.Icc (-(r : ℤ)) (r + 1)) ×ˢ Finset.univ

theorem mem_zbox {r : ℕ} {p : ZPlaq} : p ∈ zbox r ↔ ∀ a, -(r : ℤ) ≤ p.1 a ∧ p.1 a ≤ r := by
  simp [zbox, Fintype.mem_piFinset]

theorem mem_zboxLinks {r : ℕ} {e : ZLink} :
    e ∈ zboxLinks r ↔ ∀ a, -(r : ℤ) ≤ e.1 a ∧ e.1 a ≤ r + 1 := by
  simp [zboxLinks, Fintype.mem_piFinset]

theorem add_single_mem_zboxLinks {r : ℕ} {x : Axis → ℤ} (hx : ∀ a, -(r : ℤ) ≤ x a ∧ x a ≤ r)
    (i j : Axis) : ((x + Pi.single i 1, j) : ZLink) ∈ zboxLinks r := by
  rw [mem_zboxLinks]
  intro a
  have := hx a
  by_cases h : a = i
  · subst h; simp only [Pi.add_apply, Pi.single_eq_same]; omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne h]; omega

theorem zact_congr (β : ℝ) (r : ℕ) (W W' : ZLink → g.image) (h : ∀ e ∈ zboxLinks r, W e = W' e)
    (p : ZPlaq) (hp : p ∈ zbox r) : zact β W p = zact β W' p := by
  have hx := mem_zbox.mp hp
  have h1 := h (p.1, p.2.val.1) (mem_zboxLinks.mpr fun a =>
    show -(r : ℤ) ≤ p.1 a ∧ p.1 a ≤ r + 1 from ⟨(hx a).1, by have := (hx a).2; omega⟩)
  have h2 := h _ (add_single_mem_zboxLinks hx p.2.val.1 p.2.val.2)
  have h3 := h _ (add_single_mem_zboxLinks hx p.2.val.2 p.2.val.1)
  have h4 := h (p.1, p.2.val.2) (mem_zboxLinks.mpr fun a =>
    show -(r : ℤ) ≤ p.1 a ∧ p.1 a ≤ r + 1 from ⟨(hx a).1, by have := (hx a).2; omega⟩)
  unfold zact
  rw [h1, h2, h3, h4]

/-- The weight of the plaquettes of the cube, for a field on `ℤ⁴`. -/
def zfree (β : ℝ) (r : ℕ) (W : ZLink → g.image) : ℝ := ∏ p ∈ zbox r, (1 + zact β W p)

theorem zfree_measurable (g : GaugeGroup) (β : ℝ) (r : ℕ) :
    Measurable fun W : ZLink → g.image => zfree β r W :=
  Finset.measurable_prod _ fun p _ => (zact_measurable g β p).const_add 1

theorem zfree_dependsOn (g : GaugeGroup) (β : ℝ) (r : ℕ) :
    DependsOn (fun W : ZLink → g.image => zfree β r W) (zboxLinks r : Set ZLink) := by
  intro W W' h
  unfold zfree
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [zact_congr β r W W' (fun e he => h e (Finset.mem_coe.mpr he)) p hp]

theorem intCast_inj_of_mem (l : ℕ+) (r : ℕ) (h : 2 * r + 2 ≤ l.val) {x y : ℤ}
    (hx : -(r : ℤ) ≤ x ∧ x ≤ r + 1) (hy : -(r : ℤ) ≤ y ∧ y ≤ r + 1)
    (he : ((x : ℤ) : ZMod l.val) = ((y : ℤ) : ZMod l.val)) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have hl : ((2 * r + 2 : ℕ) : ℤ) ≤ (l.val : ℤ) := by exact_mod_cast h
  push_cast at hl
  have := Int.eq_zero_of_abs_lt_dvd he (by rw [abs_lt]; constructor <;> omega)
  omega

theorem v_projLink_injOn (l : ℕ+) (r : ℕ) (h : 2 * r + 2 ≤ l.val) :
    Set.InjOn (projLink l) (zboxLinks r : Set ZLink) := by
  intro e he f hf hef
  have he' := mem_zboxLinks.mp (Finset.mem_coe.mp he)
  have hf' := mem_zboxLinks.mp (Finset.mem_coe.mp hf)
  have h1 : (fun a => ((e.1 a : ℤ) : ZMod l.val)) = fun a => ((f.1 a : ℤ) : ZMod l.val) :=
    congrArg Prod.fst hef
  have h2 : e.2 = f.2 := (congrArg Prod.snd hef : (projLink l e).2 = (projLink l f).2)
  refine Prod.ext (funext fun a => ?_) h2
  exact intCast_inj_of_mem l r h (he' a) (hf' a) (congrFun h1 a)

theorem projPlaq_injOn (l : ℕ+) (r : ℕ) (h : 2 * r + 2 ≤ l.val) :
    ∀ p ∈ zbox r, ∀ q ∈ zbox r, projPlaq l p = projPlaq l q → p = q := by
  intro p hp q hq hpq
  have hp' := mem_zbox.mp hp
  have hq' := mem_zbox.mp hq
  have h1 : (fun a => ((p.1 a : ℤ) : ZMod l.val)) = fun a => ((q.1 a : ℤ) : ZMod l.val) :=
    congrArg Prod.fst hpq
  have h2 : p.2 = q.2 := (congrArg Prod.snd hpq : (projPlaq l p).2 = (projPlaq l q).2)
  refine Prod.ext (funext fun a => ?_) h2
  exact intCast_inj_of_mem l r h ⟨(hp' a).1, by have := (hp' a).2; omega⟩
    ⟨(hq' a).1, by have := (hq' a).2; omega⟩ (congrFun h1 a)

/-- On a periodic lattice in which the cube embeds, the weight of the image of the cube is the weight of
the cube evaluated on the periodic field. -/
theorem freeWeight_image (l : ℕ+) (r : ℕ) (h : 2 * r + 2 ≤ l.val) (β : ℝ) (U : Configuration g l) :
    freeWeight β ((zbox r).image (projPlaq l)) U = zfree β r (unroll U) := by
  unfold freeWeight zfree
  rw [Finset.prod_image (projPlaq_injOn l r h)]
  simp only [activity_projPlaq]

/-- A field on `ℤ⁴` from a field on the links of `S` (the identity elsewhere). -/
def zext (S : Finset ZLink) (V : S → g.image) : ZLink → g.image :=
  fun e => if h : e ∈ S then V ⟨e, h⟩ else 1

theorem zext_measurable (g : GaugeGroup) (S : Finset ZLink) :
    Measurable (zext S : (S → g.image) → ZLink → g.image) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e ∈ S
  · simp only [zext, dif_pos h]; exact measurable_pi_apply _
  · simp only [zext, dif_neg h]; exact measurable_const

/-- **Integrals of local functions do not depend on the periodic lattice**: a function of the links of a
finite set `S` of `ℤ⁴` that embeds in the lattice of side `l` has the same integral against the product
measure as against the product measure on `S`. -/
theorem integral_unroll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (l : ℕ+) (S : Finset ZLink)
    (hinj : Set.InjOn (projLink l) (S : Set ZLink)) (G : (ZLink → g.image) → E) (hG : Measurable G)
    (hd : DependsOn G (S : Set ZLink)) :
    ∫ U, G (unroll U) ∂prior g l haar = ∫ V, G (zext S V) ∂(Measure.pi fun _ : S => haar) := by
  have hf : Injective fun s : S => projLink l s.1 := fun s t hst =>
    Subtype.ext (hinj (Finset.mem_coe.mpr s.2) (Finset.mem_coe.mpr t.2) hst)
  have mp := comp_injective_preserving haar (fun s : S => projLink l s.1) hf
  have h := integral_map (μ := prior g l haar) mp.measurable.aemeasurable
    (f := fun V : S → g.image => G (zext S V)) (hG.comp (zext_measurable g S)).aestronglyMeasurable
  rw [mp.map_eq] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  refine hd fun e he => ?_
  simp [zext, unroll, Finset.mem_coe.mp he]

end Box

/-! ## 4. Comparison with the cube, uniformly in the side; the limit -/

section Limit
variable {g : GaugeGroup}

/-- The support lies in the cube of radius `ρ` (both ends of every link have coordinates in `[-ρ, ρ]`). -/
def LocalObs.InBox (A : LocalObs g) (ρ : ℕ) : Prop :=
  ∀ e ∈ A.supp, ∀ a, -(ρ : ℤ) ≤ e.1 a ∧ e.1 a + (if a = e.2 then 1 else 0) ≤ ρ

theorem LocalObs.exists_inBox (A : LocalObs g) : ∃ ρ, A.InBox ρ := by
  refine ⟨A.supp.sup (fun e : ZLink => Finset.univ.sup fun a : Axis => (e.1 a).natAbs) + 1,
    fun e he a => ?_⟩
  have h1 : (e.1 a).natAbs ≤ Finset.univ.sup fun a : Axis => (e.1 a).natAbs :=
    Finset.le_sup (f := fun a : Axis => (e.1 a).natAbs) (Finset.mem_univ a)
  have h2 : (Finset.univ.sup fun a : Axis => (e.1 a).natAbs) ≤
      A.supp.sup (fun e : ZLink => Finset.univ.sup fun a : Axis => (e.1 a).natAbs) :=
    Finset.le_sup (f := fun e : ZLink => Finset.univ.sup fun a : Axis => (e.1 a).natAbs) he
  push_cast
  split_ifs <;> constructor <;> omega

/-- A plaquette of the periodic lattice that is not in the image of the cube of radius `ρ + d` has all
its corners at distance at least `d` from the image of every site of the cube of radius `ρ`. No condition
on the side. -/
theorem far_of_not_mem_box (l : ℕ+) (ρ d : ℕ) (X : Axis → ℤ) (hX : ∀ a, -(ρ : ℤ) ≤ X a ∧ X a ≤ ρ)
    (p : Plaq l) (hp : p ∉ (zbox (ρ + d)).image (projPlaq l)) (t : Site l) (ht : InPlaq p t) :
    d ≤ siteDist (fun a => ((X a : ℤ) : ZMod l.val)) t := by
  by_contra hlt
  push Not at hlt
  apply hp
  have hv : ∀ a, (((X a : ℤ) : ZMod l.val) - t a).valMinAbs.natAbs < d := fun a =>
    lt_of_le_of_lt (Finset.le_sup
      (f := fun a : Axis => (((X a : ℤ) : ZMod l.val) - t a).valMinAbs.natAbs) (Finset.mem_univ a)) hlt
  choose m hm1 hm2 using fun a => inPlaq_coord ht a
  refine Finset.mem_image.mpr
    ⟨(fun a => X a - (((X a : ℤ) : ZMod l.val) - t a).valMinAbs - m a, p.2), ?_, ?_⟩
  · rw [mem_zbox]
    intro a
    have h1 := hv a
    have h2 := hm1 a
    have h3 := hX a
    dsimp only
    push_cast
    constructor <;> omega
  · refine Prod.ext (funext fun a => ?_) rfl
    change (((X a - (((X a : ℤ) : ZMod l.val) - t a).valMinAbs - m a : ℤ)) : ZMod l.val) = p.1 a
    push_cast
    rw [hm2 a]
    ring

/-- The numerator of the free-boundary expectation in the cube of radius `r` of `ℤ⁴`. -/
def boxNum (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (r : ℕ) (A : LocalObs g) : ℂ :=
  ∫ V, ((zfree β r (zext (zboxLinks r) V) : ℝ) : ℂ) * A.fn (zext (zboxLinks r) V)
    ∂(Measure.pi fun _ : zboxLinks r => haar)

/-- The partition function with free boundary conditions in the cube of radius `r` of `ℤ⁴`. -/
def boxDen (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (r : ℕ) : ℝ :=
  ∫ V : zboxLinks r → g.image, zfree β r (zext (zboxLinks r) V)
    ∂(Measure.pi fun _ : zboxLinks r => haar)

/-- **The expectation with free boundary conditions in the cube of radius `r` of `ℤ⁴`**: no periodic
lattice enters its definition. -/
def boxExpect (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (r : ℕ) (A : LocalObs g) : ℂ :=
  boxNum g haar β r A / (boxDen g haar β r : ℂ)

/-- The range of couplings: `β ≤ 1 / (16 K)`, `K` the lattice-animal constant of the plaquette graph. -/
def volBeta : ℝ := 1 / (16 * animalConst 24)

/-- The rate: the bounds are in powers of `volRate * β`. -/
def volRate : ℝ := 8 * animalConst 24

theorem one_le_animalConst (Δ : ℕ) : (1:ℝ) ≤ animalConst Δ := le_max_left _ _

theorem volBeta_pos : 0 < volBeta := by
  have := one_le_animalConst 24
  unfold volBeta; positivity

theorem volRate_pos : 0 < volRate := by
  have := one_le_animalConst 24
  unfold volRate; positivity

theorem volRate_mul_volBeta : volRate * volBeta = 1 / 2 := by
  have := one_le_animalConst 24
  unfold volRate volBeta
  field_simp
  norm_num

theorem exp_four_sub_one_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ8 : 8 * β ≤ 1 / 2) :
    Real.exp (4 * β) - 1 ≤ 8 * β := by
  have h1 : Real.exp (4 * β) * (1 - 4 * β) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(4 * β)))
      (Real.exp_pos (4 * β)).le
    have h2 : Real.exp (4 * β) * Real.exp (-(4 * β)) = 1 := by rw [← Real.exp_add]; simp
    rw [h2] at h
    calc Real.exp (4 * β) * (1 - 4 * β) = Real.exp (4 * β) * (-(4 * β) + 1) := by ring
      _ ≤ 1 := h
  have h3 : (Real.exp (4 * β) - 1 - 8 * β) * (1 - 4 * β) ≤ 0 := by
    nlinarith [mul_nonneg hβ0 (by linarith : (0:ℝ) ≤ 1 - 8 * β)]
  linarith [nonpos_of_mul_nonpos_left h3 (by linarith : (0:ℝ) < 1 - 4 * β)]

/-- **The periodic lattice against the cube with free boundary conditions.** For `0 ≤ β ≤ volBeta`, a local
observable `A` with support in the cube of radius `ρ`, every `d` and every side `l ≥ 2 (ρ + d) + 2`:
`|⟨A⟩_l - ⟨A⟩_{cube of radius ρ + d, free}| ≤ 24 |supp A| ‖A‖ (volRate β)^d`. The second expectation does not
depend on `l`. -/
theorem expectation_near_box (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) (A : LocalObs g) (ρ : ℕ) (hρ : A.InBox ρ) (d : ℕ)
    (l : ℕ+) (hl : 2 * (ρ + d) + 2 ≤ l.val) :
    ‖∫ U, A.onTorus l U ∂wilsonLaw g l β haar - boxExpect g haar β (ρ + d) A‖ ≤
      24 * A.supp.card * A.bound * (volRate * β) ^ d := by
  have hb : 0 ≤ A.bound := (norm_nonneg _).trans (A.le_bound fun _ => 1)
  have hK1 := one_le_animalConst 24
  have h16 : 16 * animalConst 24 * β ≤ 1 := by
    have h := (le_div_iff₀ (by positivity)).mp hβ'
    linarith
  have hβ8 : 8 * β ≤ 1 / 2 := by nlinarith
  have hε0 : 0 ≤ Real.exp (4 * β) - 1 := by
    linarith [Real.one_le_exp (by positivity : (0:ℝ) ≤ 4 * β)]
  have hε := exp_four_sub_one_le hβ hβ8
  have hKε : animalConst 24 * (Real.exp (4 * β) - 1) ≤ 1 / 2 := by nlinarith
  have hsupp : ∀ e ∈ A.supp, e ∈ zboxLinks (ρ + d) := by
    intro e he
    refine mem_zboxLinks.mpr fun a => ?_
    have := hρ e he a
    push_cast
    split_ifs at this <;> constructor <;> omega
  have hB : ∀ p, p ∉ (zbox (ρ + d)).image (projPlaq l) → ∀ e ∈ A.supp.image (projLink l),
      ∀ x ∈ linkSites e, ∀ t, InPlaq p t → d ≤ siteDist x t := by
    intro p hp e he x hx t ht
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp he
    simp only [linkSites, projLink, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact far_of_not_mem_box l ρ d E.1 (fun a => by
        have := hρ E hE a
        split_ifs at this <;> constructor <;> omega) p hp t ht
    · have e1 := cast_add_single l E.1 E.2 1
      simp only [Int.cast_one] at e1
      rw [← e1]
      exact far_of_not_mem_box l ρ d (E.1 + Pi.single E.2 1) (fun a => by
        have := hρ E hE a
        by_cases h : a = E.2
        · subst h
          simp only [Pi.add_apply, Pi.single_eq_same]
          rw [if_pos rfl] at this
          constructor <;> omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne h]
          rw [if_neg h] at this
          constructor <;> omega) p hp t ht
  have h1 := free_boundary_bound g haar l hβ (A.supp.image (projLink l)) (A.onTorus l)
    (A.onTorus_measurable l) (A.onTorus_dependsOn l) A.bound (fun U => A.le_bound _)
    ((zbox (ρ + d)).image (projPlaq l)) d hB
  have hinj := v_projLink_injOn l (ρ + d) hl
  have hN : ∫ U, (freeWeight β ((zbox (ρ + d)).image (projPlaq l)) U : ℂ) * A.onTorus l U
      ∂prior g l haar = boxNum g haar β (ρ + d) A := by
    have h := integral_unroll g haar l (zboxLinks (ρ + d)) hinj
      (fun W => ((zfree β (ρ + d) W : ℝ) : ℂ) * A.fn W)
      ((Complex.measurable_ofReal.comp (zfree_measurable g β (ρ + d))).mul A.measurable)
      (fun W W' hW => by
        have e1 : zfree β (ρ + d) W = zfree β (ρ + d) W' := zfree_dependsOn g β (ρ + d) hW
        have e2 : A.fn W = A.fn W' := A.dependsOn fun e he =>
          hW e (Finset.mem_coe.mpr (hsupp e (Finset.mem_coe.mp he)))
        change ((zfree β (ρ + d) W : ℝ) : ℂ) * A.fn W = ((zfree β (ρ + d) W' : ℝ) : ℂ) * A.fn W'
        rw [e1, e2])
    unfold boxNum
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [freeWeight_image l (ρ + d) hl, LocalObs.onTorus]
  have hD : ∫ U : Configuration g l, freeWeight β ((zbox (ρ + d)).image (projPlaq l)) U
      ∂prior g l haar = boxDen g haar β (ρ + d) := by
    have h := integral_unroll g haar l (zboxLinks (ρ + d)) hinj
      (fun W => zfree β (ρ + d) W) (zfree_measurable g β (ρ + d)) (zfree_dependsOn g β (ρ + d))
    unfold boxDen
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [freeWeight_image l (ρ + d) hl]
  rw [hN, hD] at h1
  have h2 := linkers_sum_le (animalConst 24) (Real.exp (4 * β) - 1)
    (fun v n => animalBound_of_neighborSet (plaqGraph l) 24
      (fun p => plaqGraph_neighborSet_ncard_le p) v n)
    (by linarith) hε0 hKε (A.supp.image (projLink l)) d
  have h3 : (animalConst 24 * (Real.exp (4 * β) - 1)) ^ d ≤ (volRate * β) ^ d := by
    unfold volRate
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hε0) (by nlinarith) d
  have hcard : ((A.supp.image (projLink l)).card : ℝ) ≤ A.supp.card := by
    exact_mod_cast Finset.card_image_le
  unfold boxExpect
  calc _ ≤ 2 * A.bound * ∑ Γ ∈ linkers (A.supp.image (projLink l)) d,
          (Real.exp (4 * β) - 1) ^ Γ.card := h1
    _ ≤ 2 * A.bound * (12 * (A.supp.image (projLink l)).card *
          (animalConst 24 * (Real.exp (4 * β) - 1)) ^ d) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 2 * A.bound * (12 * A.supp.card * (volRate * β) ^ d) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hcard (by norm_num)) h3
          (pow_nonneg (mul_nonneg (by linarith) hε0) _) (by positivity)
    _ = _ := by ring

/-- **Two periodic lattices.** For `0 ≤ β ≤ volBeta`, `A` with support in the cube of radius `ρ`, and sides
`l, l' ≥ 2 (ρ + d) + 2`: `|⟨A⟩_l - ⟨A⟩_l'| ≤ 48 |supp A| ‖A‖ (volRate β)^d`. -/
theorem expectation_cauchy_explicit (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) (A : LocalObs g) (ρ : ℕ)
    (hρ : A.InBox ρ) (d : ℕ) (l l' : ℕ+) (hl : 2 * (ρ + d) + 2 ≤ l.val)
    (hl' : 2 * (ρ + d) + 2 ≤ l'.val) :
    ‖∫ U, A.onTorus l U ∂wilsonLaw g l β haar - ∫ U, A.onTorus l' U ∂wilsonLaw g l' β haar‖ ≤
      48 * A.supp.card * A.bound * (volRate * β) ^ d := by
  have h1 := expectation_near_box g haar hβ hβ' A ρ hρ d l hl
  have h2 := expectation_near_box g haar hβ hβ' A ρ hρ d l' hl'
  calc ‖∫ U, A.onTorus l U ∂wilsonLaw g l β haar - ∫ U, A.onTorus l' U ∂wilsonLaw g l' β haar‖
      = ‖(∫ U, A.onTorus l U ∂wilsonLaw g l β haar - boxExpect g haar β (ρ + d) A) -
          (∫ U, A.onTorus l' U ∂wilsonLaw g l' β haar - boxExpect g haar β (ρ + d) A)‖ := by
        congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith

theorem volRate_mul_lt_one {β : ℝ} (hβ' : β ≤ volBeta) : volRate * β < 1 :=
  calc volRate * β ≤ volRate * volBeta := mul_le_mul_of_nonneg_left hβ' volRate_pos.le
    _ = 1 / 2 := volRate_mul_volBeta
    _ < 1 := by norm_num

theorem expectation_cauchySeq (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) (A : LocalObs g) :
    CauchySeq fun l : ℕ+ => ∫ U, A.onTorus l U ∂wilsonLaw g l β haar := by
  obtain ⟨ρ, hρ⟩ := A.exists_inBox
  have hx0 : 0 ≤ volRate * β := mul_nonneg volRate_pos.le hβ
  have hx1 := volRate_mul_lt_one hβ'
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht : Tendsto (fun d : ℕ => 48 * A.supp.card * A.bound * (volRate * β) ^ d) atTop
      (𝓝 (48 * A.supp.card * A.bound * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul _
  rw [mul_zero] at ht
  obtain ⟨d, hd⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨⟨2 * (ρ + d) + 2, by omega⟩, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (expectation_cauchy_explicit g haar hβ hβ' A ρ hρ d m n hm hn) hd

/-- **The infinite-volume expectation** of a local observable: the limit over the sides of the periodic
lattices (a junk value when the limit does not exist; it exists for `0 ≤ β ≤ volBeta`). -/
def infExpect (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (A : LocalObs g) : ℂ :=
  limUnder atTop fun l : ℕ+ => ∫ U, A.onTorus l U ∂wilsonLaw g l β haar

/-- **The infinite-volume limit at strong coupling**: for `0 ≤ β ≤ volBeta` the expectation of every local
observable on the periodic lattice of side `l` converges as `l → ∞`. -/
theorem expectation_tendsto (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) (A : LocalObs g) :
    Tendsto (fun l : ℕ+ => ∫ U, A.onTorus l U ∂wilsonLaw g l β haar) atTop
      (𝓝 (infExpect g haar β A)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (expectation_cauchySeq g haar hβ hβ' A))

/-- The rate of convergence to the infinite-volume expectation. -/
theorem expectation_rate (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) (A : LocalObs g) (ρ : ℕ) (hρ : A.InBox ρ) (d : ℕ)
    (l : ℕ+) (hl : 2 * (ρ + d) + 2 ≤ l.val) :
    ‖∫ U, A.onTorus l U ∂wilsonLaw g l β haar - infExpect g haar β A‖ ≤
      48 * A.supp.card * A.bound * (volRate * β) ^ d := by
  have h := (tendsto_const_nhds (x := ∫ U, A.onTorus l U ∂wilsonLaw g l β haar)).sub
    (expectation_tendsto g haar hβ hβ' A)
  refine le_of_tendsto h.norm ?_
  filter_upwards [eventually_ge_atTop (⟨2 * (ρ + d) + 2, by omega⟩ : ℕ+)] with l' hl'
  exact expectation_cauchy_explicit g haar hβ hβ' A ρ hρ d l l' hl hl'

/-- The infinite-volume expectation of the constant `1` is `1`. -/
theorem infExpect_one (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) : infExpect g haar β (LocalObs.one g) = 1 := by
  refine tendsto_nhds_unique (expectation_tendsto g haar hβ hβ' (LocalObs.one g)) ?_
  refine tendsto_const_nhds.congr fun l => ?_
  haveI := wilsonLaw_prob g l β haar
  simp [LocalObs.onTorus, LocalObs.one]

end Limit

/-! ## 5. The limits of the reflection-positivity forms -/

section RPLimit
variable {g : GaugeGroup}

/-- The time reflection of a site of `ℤ⁴`. -/
def zreflSite (x : Axis → ℤ) : Axis → ℤ := fun a => if a = 3 then -x a else x a

/-- The time reflection of a link of `ℤ⁴` (as `reflLink`). -/
def v_zreflLink (e : ZLink) : ZLink :=
  if e.2 = 3 then (zreflSite e.1 - Pi.single 3 1, 3) else (zreflSite e.1, e.2)

/-- The time reflection of a field on `ℤ⁴` (as `reflect`). -/
def v_zreflect (W : ZLink → g.image) : ZLink → g.image :=
  fun e => if e.2 = 3 then (W (v_zreflLink e))⁻¹ else W (v_zreflLink e)

/-- Translation of a link of `ℤ⁴` by `k` units of time. -/
def v_zshiftLink (k : ℕ) (e : ZLink) : ZLink := (e.1 + Pi.single 3 (k : ℤ), e.2)

/-- Time translation of a field on `ℤ⁴` (as `timeShift`). -/
def v_zshift (k : ℕ) (W : ZLink → g.image) : ZLink → g.image := fun e => W (v_zshiftLink k e)

theorem v_projLink_zreflLink (l : ℕ+) (e : ZLink) :
    projLink l (v_zreflLink e) = reflLink (projLink l e) := by
  by_cases h : e.2 = 3
  · simp only [v_zreflLink, reflLink, projLink, if_pos h]
    refine Prod.ext (funext fun a => ?_) rfl
    by_cases ha : a = 3
    · subst ha; simp [zreflSite, reflSite]
    · simp [zreflSite, reflSite, ha]
  · simp only [v_zreflLink, reflLink, projLink, if_neg h]
    refine Prod.ext (funext fun a => ?_) rfl
    by_cases ha : a = 3
    · subst ha; simp [zreflSite, reflSite]
    · simp [zreflSite, reflSite, ha]

theorem v_unroll_reflect {l : ℕ+} (U : Configuration g l) :
    unroll (reflect U) = v_zreflect (unroll U) := by
  funext e
  change reflect U (projLink l e) =
    if e.2 = 3 then (U (projLink l (v_zreflLink e)))⁻¹ else U (projLink l (v_zreflLink e))
  rw [v_projLink_zreflLink]
  rfl

theorem v_unroll_timeShift {l : ℕ+} (k : ℕ) (U : Configuration g l) :
    unroll (timeShift k U) = v_zshift k (unroll U) := by
  funext e
  change U (shiftLink k (projLink l e)) = U (projLink l (v_zshiftLink k e))
  congr 1
  have h := cast_add_single l e.1 3 (k : ℤ)
  simp only [Int.cast_natCast] at h
  simp only [shiftLink, projLink, v_zshiftLink]
  rw [h]

theorem v_zreflect_measurable (g : GaugeGroup) :
    Measurable (v_zreflect : (ZLink → g.image) → ZLink → g.image) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e.2 = 3
  · simp only [v_zreflect, if_pos h]; exact (measurable_pi_apply _).inv
  · simp only [v_zreflect, if_neg h]; exact measurable_pi_apply _

theorem v_zshift_measurable (g : GaugeGroup) (k : ℕ) :
    Measurable (v_zshift k : (ZLink → g.image) → ZLink → g.image) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- **The local observable of a matrix element**: `conj (A ∘ θ) · (B shifted by k)`, as a local observable
of `ℤ⁴`. On every periodic lattice its expectation is the reflection-positivity form of `A` and the
translate of `B` (`rpForm_eq_expectation`). -/
def rpObs (A B : LocalObs g) (k : ℕ) : LocalObs g where
  supp := A.supp.image v_zreflLink ∪ B.supp.image (v_zshiftLink k)
  fn := fun W => conj (A.fn (v_zreflect W)) * B.fn (v_zshift k W)
  measurable := (Complex.continuous_conj.measurable.comp
    (A.measurable.comp (v_zreflect_measurable g))).mul (B.measurable.comp (v_zshift_measurable g k))
  dependsOn := by
    intro W W' h
    have e1 : A.fn (v_zreflect W) = A.fn (v_zreflect W') := A.dependsOn fun e he => by
      have h' := h (v_zreflLink e) (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_coe.mp he))))
      simp only [v_zreflect, h']
    have e2 : B.fn (v_zshift k W) = B.fn (v_zshift k W') := B.dependsOn fun e he =>
      h (v_zshiftLink k e) (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_coe.mp he))))
    change conj (A.fn (v_zreflect W)) * B.fn (v_zshift k W) =
      conj (A.fn (v_zreflect W')) * B.fn (v_zshift k W')
    rw [e1, e2]
  bound := A.bound * B.bound
  le_bound := fun W => by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (A.le_bound _) (B.le_bound _) (norm_nonneg _)
      ((norm_nonneg _).trans (A.le_bound W))

/-- The reflection-positivity form of two local observables on a periodic lattice is the expectation of
ONE local observable of `ℤ⁴`, the same for every side. -/
theorem rpForm_eq_expectation (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (l : ℕ+)
    (A B : LocalObs g) (k : ℕ) :
    rpForm g l β haar (A.onTorus l) (B.onTorus l ∘ timeShift k) =
      ∫ U, (rpObs A B k).onTorus l U ∂wilsonLaw g l β haar := by
  unfold rpForm
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [LocalObs.onTorus, rpObs, Function.comp_apply, v_unroll_reflect, v_unroll_timeShift]

/-- **The infinite-volume matrix element** `⟨A, T^k B⟩`: the infinite-volume expectation of
`conj (A ∘ θ) · (B shifted by k)`. -/
def rpLimit (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (A B : LocalObs g) (k : ℕ) : ℂ :=
  infExpect g haar β (rpObs A B k)

/-- **The limits that `TransferLimit.limit` asks for exist**: for `0 ≤ β ≤ volBeta`, all local observables
`A`, `B` and every `k`, the reflection-positivity forms on the periodic lattices of side `2m` converge, as
`m → ∞`, to `rpLimit g haar β A B k`. (No slab condition is needed for the convergence.) -/
theorem rpForm_tendsto (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) (A B : LocalObs g) (k : ℕ) :
    Tendsto (fun m : ℕ+ => rpForm g (2 * m) β haar (A.onTorus (2 * m))
      (B.onTorus (2 * m) ∘ timeShift k)) atTop (𝓝 (rpLimit g haar β A B k)) := by
  have h := expectation_tendsto g haar hβ hβ' (rpObs A B k)
  have h2 : Tendsto (fun m : ℕ+ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by
      have e : ((2 * m : ℕ+)).val = 2 * m.val := rfl
      change m.val ≤ ((2 * m : ℕ+)).val
      omega) tendsto_id
  exact (h.comp h2).congr fun m => (rpForm_eq_expectation g haar β (2 * m) A B k).symm

/-- The rate for the matrix elements: `rpObs A B k` has support of size at most `|supp A| + |supp B|` and
bound `‖A‖ ‖B‖`. -/
theorem rpForm_rate (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) (A B : LocalObs g) (k : ℕ) (ρ : ℕ)
    (hρ : (rpObs A B k).InBox ρ) (d : ℕ) (m : ℕ+) (hm : ρ + d + 1 ≤ m.val) :
    ‖rpForm g (2 * m) β haar (A.onTorus (2 * m)) (B.onTorus (2 * m) ∘ timeShift k) -
        rpLimit g haar β A B k‖ ≤
      48 * (rpObs A B k).supp.card * (A.bound * B.bound) * (volRate * β) ^ d := by
  rw [rpForm_eq_expectation]
  have e : ((2 * m : ℕ+)).val = 2 * m.val := rfl
  exact expectation_rate g haar hβ hβ' (rpObs A B k) ρ hρ d (2 * m) (by rw [e]; omega)

/-- Convergence along the even sides `2m`: for `0 ≤ β ≤ volBeta` this is, for every local observable, the
statement `ExpectationsConverge g haar β` of `Gns.lean` unfolded. -/
theorem expectation_tendsto_even (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) (A : LocalObs g) :
    Tendsto (fun m : ℕ+ => ∫ U, A.onTorus (2 * m) U ∂wilsonLaw g (2 * m) β haar) atTop
      (𝓝 (infExpect g haar β A)) := by
  have h2 : Tendsto (fun m : ℕ+ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by
      have e : ((2 * m : ℕ+)).val = 2 * m.val := rfl
      change m.val ≤ ((2 * m : ℕ+)).val
      omega) tendsto_id
  exact (expectation_tendsto g haar hβ hβ' A).comp h2

/-- **`ExpectationsConverge` of `Gns.lean`, unfolded, for `0 ≤ β ≤ volBeta`**: the term
`expectations_converge g haar hβ hβ'` has type `ExpectationsConverge g haar β` (by `Iff.rfl`-unfolding of that
definition). -/
theorem expectations_converge (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ volBeta) :
    ∀ A : LocalObs g, ∃ z : ℂ,
      Tendsto (fun m : ℕ+ => ∫ U, A.onTorus (2 * m) U ∂wilsonLaw g (2 * m) β haar) atTop (𝓝 z) :=
  fun A => ⟨_, expectation_tendsto_even g haar hβ hβ' A⟩

end RPLimit

/-! ## 6. The statements in existential form -/

/-- **Expectations of local observables are Cauchy in the side of the periodic lattice**, at strong
coupling, with constants independent of the group, the single-link measure and the observable. -/
theorem expectation_cauchy : ∃ β₀ c K : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < K ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ),
      0 ≤ β → β ≤ β₀ →
      ∀ (A : LocalObs g) (ρ : ℕ), A.InBox ρ → ∀ (d : ℕ) (l l' : ℕ+),
        2 * (ρ + d) + 2 ≤ l.val → 2 * (ρ + d) + 2 ≤ l'.val →
        ‖∫ U, A.onTorus l U ∂wilsonLaw g l β haar - ∫ U, A.onTorus l' U ∂wilsonLaw g l' β haar‖ ≤
          K * A.supp.card * A.bound * (c * β) ^ d :=
  ⟨volBeta, volRate, 48, volBeta_pos, volRate_pos, by norm_num,
    by rw [volRate_mul_volBeta]; norm_num,
    fun g haar _ _ hβ hβ' A ρ hρ d l l' hl hl' =>
      expectation_cauchy_explicit g haar hβ hβ' A ρ hρ d l l' hl hl'⟩

/-- **Existence of the infinite-volume limit at strong coupling**, for every local observable; and of the
limits of the reflection-positivity forms, which are what `TransferLimit.limit` requires. -/
theorem infinite_volume_limit : ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ),
      0 ≤ β → β ≤ β₀ →
      (∀ A : LocalObs g, ∃ L : ℂ,
        Tendsto (fun l : ℕ+ => ∫ U, A.onTorus l U ∂wilsonLaw g l β haar) atTop (𝓝 L)) ∧
      (∀ (A B : LocalObs g) (k : ℕ), ∃ L : ℂ,
        Tendsto (fun m : ℕ+ => rpForm g (2 * m) β haar (A.onTorus (2 * m))
          (B.onTorus (2 * m) ∘ timeShift k)) atTop (𝓝 L)) :=
  ⟨volBeta, volBeta_pos, fun g haar _ _ hβ hβ' =>
    ⟨fun A => ⟨_, expectation_tendsto g haar hβ hβ' A⟩,
      fun A B k => ⟨_, rpForm_tendsto g haar hβ hβ' A B k⟩⟩⟩

end YangMills.Strong

#print axioms YangMills.Strong.expectation_near_box
#print axioms YangMills.Strong.expectation_cauchy
#print axioms YangMills.Strong.expectation_tendsto
#print axioms YangMills.Strong.rpForm_tendsto
#print axioms YangMills.Strong.infinite_volume_limit
#print axioms YangMills.Strong.expectations_converge
#print axioms YangMills.Strong.rpForm_rate
