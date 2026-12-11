-- YangMillsTarget snapshot of `lattice/PositiveCone.lean` (working repository); text identical to the source except this line and the import lines.
import PositiveSpec

/-! # Link reflection positivity, abstract part: a cone of positive weights

For a product probability measure on `ι → X`, a measure-preserving map `Θ` and a set `P` of coordinates such
that `Θ` on `P` only reads coordinates outside `P`, a weight `q` is `Good` when
`∫ q · conj (f ∘ Θ) · f ≥ 0` for every bounded measurable `f` of the coordinates in `P`. The constant `1` is
good (independence), and good weights are closed under sums, nonnegative multiples, bounded pointwise
limits, multiplication by `conj (k ∘ Θ) · k`, and multiplication by `exp (c · Re tr (N ∘ Θ · N⁻¹))`
(`c ≥ 0`, `N` a group-valued function of the coordinates in `P`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open Function Filter Set MeasureTheory TopologicalSpace YangMills.Controls
open scoped Topology BigOperators Classical ComplexConjugate

/-- A nonnegative real complex number. -/
def PosC (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

theorem PosC.add {z w : ℂ} (hz : PosC z) (hw : PosC w) : PosC (z + w) :=
  ⟨by rw [Complex.add_re]; linarith [hz.1, hw.1], by rw [Complex.add_im, hz.2, hw.2, add_zero]⟩

theorem PosC.real_mul {z : ℂ} (hz : PosC z) {c : ℝ} (hc : 0 ≤ c) : PosC ((c : ℂ) * z) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc hz.1
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hz.2, mul_zero]

theorem PosC.ofReal {r : ℝ} (hr : 0 ≤ r) : PosC (r : ℂ) :=
  ⟨by rw [Complex.ofReal_re]; exact hr, Complex.ofReal_im r⟩

theorem PosC.zero : PosC 0 := ⟨le_refl _, rfl⟩

theorem PosC.of_tendsto {u : ℕ → ℂ} {z : ℂ} (h : Tendsto u atTop (𝓝 z)) (hu : ∀ n, PosC (u n)) :
    PosC z := by
  refine ⟨ge_of_tendsto ((Complex.continuous_re.tendsto z).comp h) (Eventually.of_forall fun n => (hu n).1),
    ?_⟩
  have h2 := (Complex.continuous_im.tendsto z).comp h
  have e : Complex.im ∘ u = fun _ => (0 : ℝ) := funext fun n => (hu n).2
  rw [e] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

section Cone
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]
variable (μ : Measure X) (Θ : (ι → X) → ι → X) (P : Set ι)

/-- The good weights. -/
def Good (q : (ι → X) → ℂ) : Prop :=
  Measurable q ∧ (∃ B : ℝ, ∀ Z, ‖q Z‖ ≤ B) ∧
    ∀ f : (ι → X) → ℂ, Measurable f → (∃ b : ℝ, ∀ Z, ‖f Z‖ ≤ b) → DependsOn f P →
      PosC (∫ Z, q Z * (conj (f (Θ Z)) * f Z) ∂(Measure.pi fun _ : ι => μ))

variable {μ Θ P}

theorem good_integrable [IsProbabilityMeasure μ] (hΘm : Measurable Θ) {r f : (ι → X) → ℂ}
    (hr : Measurable r) {B b : ℝ} (hB : ∀ Z, ‖r Z‖ ≤ B) (hf : Measurable f) (bf : ∀ Z, ‖f Z‖ ≤ b) :
    Integrable (fun Z => r Z * (conj (f (Θ Z)) * f Z)) (Measure.pi fun _ : ι => μ) := by
  refine integrable_bdd _ _ (hr.mul ((Complex.continuous_conj.measurable.comp (hf.comp hΘm)).mul hf))
    (B * (b * b)) fun Z => ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have hb : 0 ≤ b := (norm_nonneg _).trans (bf Z)
  exact mul_le_mul (hB Z) (mul_le_mul (bf _) (bf _) (norm_nonneg _) hb) (by positivity)
    ((norm_nonneg _).trans (hB Z))

theorem good_one [IsProbabilityMeasure μ]
    (hΘ : MeasurePreserving Θ (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ))
    (hP : ∀ U V : ι → X, ∀ e ∈ P, Θ (mix P U V) e = Θ V e) : Good μ Θ P (fun _ => 1) := by
  refine ⟨measurable_const, ⟨1, fun _ => by simp⟩, ?_⟩
  rintro f hf ⟨b, bf⟩ df
  have hP' : ∀ U V : ι → X, ∀ e ∈ P, Θ (mix P U V) e = mix (∅ : Set ι) U (Θ V) e := by
    intro U V e he
    rw [hP U V e he]
    simp [mix]
  have h := rp_abstract μ Θ hΘ P ∅ hP' f f hf hf b b bf bf df df
  simp only [one_mul]
  rw [h]
  have hc : ∀ U : ι → X, condOn μ ∅ f U = ∫ V, f V ∂(Measure.pi fun _ : ι => μ) := by
    intro U
    unfold condOn
    congr 1
    funext V
    congr 1
    funext e
    simp [mix]
  simp only [hc]
  rw [integral_const, Complex.conj_mul']
  simp only [probReal_univ, one_smul]
  rw [← Complex.ofReal_pow]
  exact PosC.ofReal (by positivity)

theorem good_zero : Good μ Θ P (fun _ => 0) := by
  refine ⟨measurable_const, ⟨0, fun _ => by simp⟩, ?_⟩
  intro f _ _ _
  simp only [zero_mul, integral_zero]
  exact PosC.zero

theorem Good.add [IsProbabilityMeasure μ] (hΘm : Measurable Θ) {q q' : (ι → X) → ℂ}
    (hq : Good μ Θ P q) (hq' : Good μ Θ P q') : Good μ Θ P (fun Z => q Z + q' Z) := by
  obtain ⟨m1, ⟨B, hB⟩, h1⟩ := hq
  obtain ⟨m2, ⟨B', hB'⟩, h2⟩ := hq'
  refine ⟨m1.add m2, ⟨B + B', fun Z => (norm_add_le _ _).trans (add_le_add (hB Z) (hB' Z))⟩, ?_⟩
  rintro f hf ⟨b, bf⟩ df
  simp only [add_mul]
  rw [integral_add (good_integrable hΘm m1 hB hf bf) (good_integrable hΘm m2 hB' hf bf)]
  exact (h1 f hf ⟨b, bf⟩ df).add (h2 f hf ⟨b, bf⟩ df)

theorem Good.smul {q : (ι → X) → ℂ} (hq : Good μ Θ P q) {c : ℝ} (hc : 0 ≤ c) :
    Good μ Θ P (fun Z => (c : ℂ) * q Z) := by
  obtain ⟨m1, ⟨B, hB⟩, h1⟩ := hq
  refine ⟨measurable_const.mul m1, ⟨c * B, fun Z => ?_⟩, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hB Z) hc
  rintro f hf hb df
  simp only [mul_assoc]
  rw [integral_const_mul]
  exact (h1 f hf hb df).real_mul hc

theorem Good.sum [IsProbabilityMeasure μ] (hΘm : Measurable Θ) {κ : Type*} (s : Finset κ)
    (q : κ → (ι → X) → ℂ) (h : ∀ k ∈ s, Good μ Θ P (q k)) :
    Good μ Θ P (fun Z => ∑ k ∈ s, q k Z) := by
  have e : (fun Z => ∑ k ∈ s, q k Z) = ∑ k ∈ s, q k := by
    funext Z
    rw [Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction q (Good μ Θ P) (fun a b ha hb => ha.add hΘm hb) good_zero h

theorem Good.mul_elem [IsProbabilityMeasure μ] (hΘm : Measurable Θ) {q k : (ι → X) → ℂ}
    (hq : Good μ Θ P q) (hk : Measurable k) (bk : ∃ b : ℝ, ∀ Z, ‖k Z‖ ≤ b) (dk : DependsOn k P) :
    Good μ Θ P (fun Z => q Z * (conj (k (Θ Z)) * k Z)) := by
  obtain ⟨m1, ⟨B, hB⟩, h1⟩ := hq
  obtain ⟨c, hc⟩ := bk
  refine ⟨m1.mul ((Complex.continuous_conj.measurable.comp (hk.comp hΘm)).mul hk),
    ⟨B * (c * c), fun Z => ?_⟩, ?_⟩
  · rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h0 : 0 ≤ c := (norm_nonneg _).trans (hc Z)
    exact mul_le_mul (hB Z) (mul_le_mul (hc _) (hc _) (norm_nonneg _) h0) (by positivity)
      ((norm_nonneg _).trans (hB Z))
  rintro f hf ⟨b, bf⟩ df
  have hkf : ∀ Z, ‖k Z * f Z‖ ≤ c * b := fun Z => by
    rw [norm_mul]
    exact mul_le_mul (hc Z) (bf Z) (norm_nonneg _) ((norm_nonneg _).trans (hc Z))
  have h := h1 (fun Z => k Z * f Z) (hk.mul hf) ⟨c * b, hkf⟩ (by
    intro U V h
    simp only [dk h, df h])
  convert h using 2
  funext Z
  simp only [map_mul]
  ring

theorem Good.of_tendsto [IsProbabilityMeasure μ] (hΘm : Measurable Θ) {q : (ι → X) → ℂ}
    {qn : ℕ → (ι → X) → ℂ} (hqn : ∀ n, Good μ Θ P (qn n)) (hq : Measurable q) (B : ℝ)
    (hB : ∀ n Z, ‖qn n Z‖ ≤ B) (hlim : ∀ Z, Tendsto (fun n => qn n Z) atTop (𝓝 (q Z))) :
    Good μ Θ P q := by
  have hBq : ∀ Z, ‖q Z‖ ≤ B := fun Z =>
    le_of_tendsto' ((continuous_norm.tendsto _).comp (hlim Z)) fun n => hB n Z
  refine ⟨hq, ⟨B, hBq⟩, ?_⟩
  rintro f hf ⟨b, bf⟩ df
  refine PosC.of_tendsto (u := fun n => ∫ Z, qn n Z * (conj (f (Θ Z)) * f Z) ∂(Measure.pi fun _ : ι => μ))
    ?_ fun n => (hqn n).2.2 f hf ⟨b, bf⟩ df
  refine tendsto_integral_of_dominated_convergence (fun _ => B * (b * b)) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun Z => ?_) (Eventually.of_forall fun Z => ?_)
  · exact ((hqn n).1.mul ((Complex.continuous_conj.measurable.comp (hf.comp hΘm)).mul hf)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hb : 0 ≤ b := (norm_nonneg _).trans (bf Z)
    exact mul_le_mul (hB n Z) (mul_le_mul (bf _) (bf _) (norm_nonneg _) hb) (by positivity)
      ((norm_nonneg _).trans (hB n Z))
  · exact (hlim Z).mul tendsto_const_nhds

theorem norm_one_add_div_pow_le (w : ℂ) (n : ℕ) : ‖(1 + w / n) ^ n‖ ≤ Real.exp ‖w‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, norm_one]
    exact Real.one_le_exp (norm_nonneg w)
  rw [norm_pow]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ‖1 + w / n‖ ≤ Real.exp (‖w‖ / n) := by
    calc ‖1 + w / n‖ ≤ ‖(1 : ℂ)‖ + ‖w / n‖ := norm_add_le _ _
      _ = ‖w‖ / n + 1 := by rw [norm_one, norm_div, Complex.norm_natCast]; ring
      _ ≤ _ := Real.add_one_le_exp _
  calc ‖1 + w / n‖ ^ n ≤ Real.exp (‖w‖ / n) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
    _ = Real.exp ‖w‖ := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

end Cone

/-! ### The exponential of a crossing plaquette -/

section Trace
variable {ι : Type*} [Fintype ι] {g : GaugeGroup}
variable {μ : Measure g.image} {Θ : (ι → g.image) → ι → g.image} {P : Set ι}

theorem entry_measurable (a b : Fin (g.n + 1)) : Measurable fun u : g.image => u.1.1 a b :=
  ((continuous_subtype_val.comp continuous_subtype_val).matrix_elem a b).measurable

theorem re_trace_measurable : Measurable fun u : g.image => u.1.1.trace.re :=
  (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val).matrix_trace).measurable

theorem re_trace_mul_inv (u v : g.image) :
    (((u * v⁻¹).1.1.trace.re : ℝ) : ℂ) = ∑ a, ∑ b, ((1 / 2 : ℝ) : ℂ) *
      (u.1.1 a b * conj (v.1.1 a b) + conj (u.1.1 a b) * v.1.1 a b) := by
  have e : (u * v⁻¹).1.1 = u.1.1 * star v.1.1 := rfl
  rw [e, Complex.re_eq_add_conj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, map_sum, map_mul,
    Complex.conj_conj, Complex.star_def]
  rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

theorem Good.mul_one_add_trace [IsProbabilityMeasure μ] (hΘm : Measurable Θ) {r : (ι → g.image) → ℂ}
    (hr : Good μ Θ P r) {N : (ι → g.image) → g.image} (hN : Measurable N) (dN : DependsOn N P)
    {t : ℝ} (ht : 0 ≤ t) :
    Good μ Θ P (fun Z => r Z * (1 + (t : ℂ) * (((N (Θ Z) * (N Z)⁻¹).1.1.trace.re : ℝ) : ℂ))) := by
  let k1 : Fin (g.n + 1) → Fin (g.n + 1) → (ι → g.image) → ℂ := fun a b Z => conj ((N Z).1.1 a b)
  let k2 : Fin (g.n + 1) → Fin (g.n + 1) → (ι → g.image) → ℂ := fun a b Z => (N Z).1.1 a b
  have hk2 : ∀ a b, Measurable (k2 a b) := fun a b => (entry_measurable a b).comp hN
  have hk1 : ∀ a b, Measurable (k1 a b) := fun a b => Complex.continuous_conj.measurable.comp (hk2 a b)
  have bk2 : ∀ a b, ∃ c : ℝ, ∀ Z, ‖k2 a b Z‖ ≤ c := fun a b =>
    ⟨1, fun Z => entry_norm_bound_of_unitary (N Z).val.2 a b⟩
  have bk1 : ∀ a b, ∃ c : ℝ, ∀ Z, ‖k1 a b Z‖ ≤ c := fun a b =>
    ⟨1, fun Z => by rw [RCLike.norm_conj]; exact entry_norm_bound_of_unitary (N Z).val.2 a b⟩
  have dk2 : ∀ a b, DependsOn (k2 a b) P := fun a b U V h => by simp only [k2, dN h]
  have dk1 : ∀ a b, DependsOn (k1 a b) P := fun a b U V h => by simp only [k1, dN h]
  have e : (fun Z => r Z * (1 + (t : ℂ) * (((N (Θ Z) * (N Z)⁻¹).1.1.trace.re : ℝ) : ℂ))) =
      fun Z => r Z + ∑ a, ∑ b, (((t / 2 : ℝ) : ℂ) * (r Z * (conj (k1 a b (Θ Z)) * k1 a b Z)) +
        ((t / 2 : ℝ) : ℂ) * (r Z * (conj (k2 a b (Θ Z)) * k2 a b Z))) := by
    funext Z
    rw [re_trace_mul_inv, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [k1, k2, Complex.conj_conj]
    push_cast
    ring
  rw [e]
  refine hr.add hΘm (Good.sum hΘm _ _ fun a _ => Good.sum hΘm _ _ fun b _ => ?_)
  exact ((hr.mul_elem hΘm (hk1 a b) (bk1 a b) (dk1 a b)).smul (by linarith)).add hΘm
    ((hr.mul_elem hΘm (hk2 a b) (bk2 a b) (dk2 a b)).smul (by linarith))

theorem Good.mul_exp_trace [IsProbabilityMeasure μ] (hΘm : Measurable Θ) {q : (ι → g.image) → ℂ}
    (hq : Good μ Θ P q) {N : (ι → g.image) → g.image} (hN : Measurable N) (dN : DependsOn N P)
    {c : ℝ} (hc : 0 ≤ c) :
    Good μ Θ P (fun Z => q Z * ((Real.exp (c * (N (Θ Z) * (N Z)⁻¹).1.1.trace.re) : ℝ) : ℂ)) := by
  set x : (ι → g.image) → ℂ := fun Z => (((N (Θ Z) * (N Z)⁻¹).1.1.trace.re : ℝ) : ℂ) with hx
  -- powers
  have hpow : ∀ (n j : ℕ), Good μ Θ P (fun Z => q Z * (1 + ((c / n : ℝ) : ℂ) * x Z) ^ j) := by
    intro n j
    induction j with
    | zero =>
      simp only [pow_zero, mul_one]
      exact hq
    | succ j ih =>
      have := ih.mul_one_add_trace hΘm hN dN (t := c / n) (by positivity)
      convert this using 2 with Z
      rw [pow_succ]
      ring
  obtain ⟨mq, ⟨B, hB⟩, -⟩ := hq
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ => 1))
  have hxb : ∀ Z, ‖(c : ℂ) * x Z‖ ≤ c * ((g.n + 1 : ℕ) : ℝ) := by
    intro Z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    simp only [hx, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (trace_norm_le g _)
  have hMm : Measurable fun Z => N (Θ Z) * (N Z)⁻¹ := (hN.comp hΘm).mul hN.inv
  refine Good.of_tendsto hΘm (qn := fun n Z => q Z * (1 + ((c / n : ℝ) : ℂ) * x Z) ^ n)
    (fun n => hpow n n) ?_ (B * Real.exp (c * ((g.n + 1 : ℕ) : ℝ))) ?_ ?_
  · exact mq.mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      ((re_trace_measurable.comp hMm).const_mul c)))
  · intro n Z
    rw [norm_mul]
    have e : (1 + ((c / n : ℝ) : ℂ) * x Z) = 1 + (c : ℂ) * x Z / n := by push_cast; ring
    rw [e]
    refine mul_le_mul (hB Z) ((norm_one_add_div_pow_le _ n).trans (Real.exp_le_exp.mpr (hxb Z)))
      (norm_nonneg _) hB0
  · intro Z
    have e : ∀ n : ℕ, (1 + ((c / n : ℝ) : ℂ) * x Z) = 1 + (c : ℂ) * x Z / n := fun n => by
      push_cast; ring
    simp only [e]
    have h := Complex.tendsto_one_add_div_pow_exp ((c : ℂ) * x Z)
    have e2 : Complex.exp ((c : ℂ) * x Z) = ((Real.exp (c * (N (Θ Z) * (N Z)⁻¹).1.1.trace.re) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [e2] at h
    exact h.const_mul (q Z)

end Trace

/-! ### Signed permutations of the coordinates preserve the product measure -/

theorem signedPerm_preserving {ι X : Type*} [Fintype ι] [MeasurableSpace X] [Group X] [MeasurableInv X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsInvInvariant] (σ : ι ≃ ι) (b : ι → Prop) :
    MeasurePreserving (fun (Z : ι → X) i => if b i then (Z (σ i))⁻¹ else Z (σ i))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have hm : Measurable (fun (Z : ι → X) i => if b i then (Z (σ i))⁻¹ else Z (σ i)) := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : b i
    · simp only [if_pos h]; exact (measurable_pi_apply _).inv
    · simp only [if_neg h]; exact measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (Z : ι → X) i => if b i then (Z (σ i))⁻¹ else Z (σ i)) ⁻¹' (Set.pi univ s) =
      Set.pi univ fun j => if b (σ.symm j) then (s (σ.symm j))⁻¹ else s (σ.symm j) := by
    ext Z
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro h j
      have := h (σ.symm j)
      rw [σ.apply_symm_apply] at this
      by_cases hb : b (σ.symm j)
      · rw [if_pos hb] at this ⊢; exact Set.mem_inv.mpr this
      · rw [if_neg hb] at this ⊢; exact this
    · intro h i
      have := h (σ i)
      rw [σ.symm_apply_apply] at this
      by_cases hb : b i
      · rw [if_pos hb] at this ⊢; exact Set.mem_inv.mp this
      · rw [if_neg hb] at this ⊢; exact this
  rw [hpre, Measure.pi_pi]
  have h1 : ∀ i, μ (if b i then (s i)⁻¹ else s i) = μ (s i) := by
    intro i
    by_cases hb : b i
    · rw [if_pos hb, Measure.measure_inv]
    · rw [if_neg hb]
  exact (Equiv.prod_comp σ.symm (fun i => μ (if b i then (s i)⁻¹ else s i))).trans
    (Finset.prod_congr rfl fun i _ => h1 i)

end YangMills.Strong
