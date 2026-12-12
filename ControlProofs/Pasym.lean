-- YangMillsTarget snapshot of `targets/Pasym.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Statement
import YangMillsTarget.Controls.NotWickTheory

/-! # Lemma P_asym and the Target's controls C3 and C4

* `PasymStatement`, `pasym`: a finite expansion in `rⁿ log^ℓ(1/r)` (real `n`, `ℓ ≥ 0`) plus a remainder
  `O(r^N log^L(1/r))` with `N > −8` never has the trace-law limit `A ≠ 0`.
* `traceLawExcludesPowerLaws_proof`, `notOfPowerLaw_proof`: the Target's stated-only controls C3 and C4
  (`YangMills.Controls.NotWickV6.TraceLawExcludesPowerLaws`, `…NotOfPowerLaw`), proved without editing the Target.

The declarations keep the namespace `YangMills.Targets.LemmaG` of the files they were first written in.

The proof of P_asym. Put `r = e^{-u}` (`u → ∞`, `log(1/r) = u`). The remainder times `r⁸ log²(1/r)` is
`O(e^{-(8+N)u} u^{L+2}) → 0`, so `Σ cᵢ e^{-(8+nᵢ)u} u^{ℓᵢ+2} → A`. Group the terms by the pair `(8+nᵢ, ℓᵢ+2)` and keep
the pairs with nonzero total coefficient. If the smallest exponent `a` is positive, every term tends to `0`, so `A = 0`.
Otherwise take, among the pairs with first entry `a`, the largest power `b ≥ 2`: every other term is `o(e^{-au}u^b)` and
`e^{-au}u^b → ∞`, so the sum divided by `e^{-au}u^b` tends both to `0` (the sum converges) and to the nonzero
coefficient of the leading pair. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Targets.LemmaG
open MeasureTheory Filter Topology Function Asymptotics

/-- **Lemma P_asym (TRUE).** A finite expansion in `rⁿ log^ℓ(1/r)` (real `n`, `ℓ ≥ 0`) plus a remainder
`O(r^N log^L(1/r))` with `N > −8` never has the trace-law limit `A ≠ 0`. (C3 is the case `ℓ = 0`, zero remainder.) -/
def PasymStatement : Prop :=
  ∀ (A : ℝ), A ≠ 0 → ∀ (m : ℕ) (c : Fin m → ℂ) (n : Fin m → ℝ) (ℓ : Fin m → ℕ) (N : ℝ) (L : ℕ) (f : ℝ → ℂ),
    -8 < N →
    (fun r : ℝ => f r - ∑ i, c i * ((r ^ (n i) * (Real.log r⁻¹) ^ (ℓ i) : ℝ) : ℂ)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ N * (Real.log r⁻¹) ^ L) →
    ¬ Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • f r) (𝓝[>] 0) (𝓝 ((A : ℝ) : ℂ))

/-! ## Lemma P_asym -/

/-- `tm p u = e^{-p.1 u} u^{p.2}`. -/
def tm (p : ℝ × ℕ) (u : ℝ) : ℝ := Real.exp (-(p.1 * u)) * u ^ p.2

theorem tm_pos (p : ℝ × ℕ) {u : ℝ} (hu : 0 < u) : 0 < tm p u :=
  mul_pos (Real.exp_pos _) (pow_pos hu _)

theorem tendsto_tm_zero (p : ℝ × ℕ) (hp : 0 < p.1) : Tendsto (tm p) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p.2 : ℝ) p.1 hp
  refine h.congr (fun u => ?_)
  rw [tm, Real.rpow_natCast, neg_mul]
  ring

theorem tendsto_tm_atTop (p : ℝ × ℕ) (hp : p.1 ≤ 0) (hb : p.2 ≠ 0) : Tendsto (tm p) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop hb)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have h1 : 1 ≤ Real.exp (-(p.1 * u)) := Real.one_le_exp (by nlinarith)
  exact le_mul_of_one_le_left (pow_nonneg hu _) h1

theorem tendsto_tm_div (p q : ℝ × ℕ) (h : q.1 < p.1 ∨ (q.1 = p.1 ∧ p.2 < q.2)) :
    Tendsto (fun u => tm p u / tm q u) atTop (𝓝 0) := by
  have key : ∀ u : ℝ, 0 < u →
      tm p u / tm q u = u ^ ((p.2 : ℝ) - (q.2 : ℝ)) * Real.exp (-(p.1 - q.1) * u) := by
    intro u hu
    unfold tm
    rw [Real.rpow_sub hu, Real.rpow_natCast, Real.rpow_natCast, mul_div_mul_comm, ← Real.exp_sub]
    rw [show -(p.1 * u) - -(q.1 * u) = -(p.1 - q.1) * u by ring]
    ring
  rcases h with h | ⟨h1, h2⟩
  · refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p.2 : ℝ) - (q.2 : ℝ)) (p.1 - q.1)
      (sub_pos.2 h)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [key u hu]
  · have h2' : (p.2 : ℝ) < (q.2 : ℝ) := by exact_mod_cast h2
    have hs : 0 < (q.2 : ℝ) - (p.2 : ℝ) := by linarith
    refine (tendsto_rpow_neg_atTop hs).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [key u hu, h1, sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one, neg_sub]

/-- A finite sum `Σ C p e^{-p.1 u} u^{p.2}` with every power `p.2 ≥ 1` converges (as `u → ∞`) only to `0`. -/
theorem core (S : Finset (ℝ × ℕ)) (C : ℝ × ℕ → ℂ) (A : ℂ) (hS : ∀ p ∈ S, p.2 ≠ 0)
    (h : Tendsto (fun u : ℝ => ∑ p ∈ S, C p * ((tm p u : ℝ) : ℂ)) atTop (𝓝 A)) : A = 0 := by
  classical
  obtain ⟨T, hTS, hTC, hT⟩ : ∃ T : Finset (ℝ × ℕ), T ⊆ S ∧ (∀ p ∈ T, C p ≠ 0) ∧
      Tendsto (fun u : ℝ => ∑ p ∈ T, C p * ((tm p u : ℝ) : ℂ)) atTop (𝓝 A) :=
    ⟨S.filter (fun p => C p ≠ 0), Finset.filter_subset _ _, fun p hp => (Finset.mem_filter.1 hp).2,
      h.congr (fun u => (Finset.sum_filter_of_ne (fun p _ hp => left_ne_zero_of_mul hp)).symm)⟩
  rcases T.eq_empty_or_nonempty with he | hne
  · subst he
    simp only [Finset.sum_empty] at hT
    exact tendsto_nhds_unique hT tendsto_const_nhds
  obtain ⟨a, haT, ha_le⟩ : ∃ a ∈ T.image Prod.fst, ∀ p ∈ T, a ≤ p.1 :=
    ⟨_, Finset.min'_mem _ (hne.image Prod.fst),
      fun p hp => Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hp)⟩
  by_cases hpos : 0 < a
  · have h0 : Tendsto (fun u : ℝ => ∑ p ∈ T, C p * ((tm p u : ℝ) : ℂ)) atTop
        (𝓝 (∑ p ∈ T, C p * ((0 : ℝ) : ℂ))) :=
      tendsto_finsetSum _ (fun p hp =>
        ((tendsto_tm_zero p (lt_of_lt_of_le hpos (ha_le p hp))).ofReal).const_mul (C p))
    simp only [Complex.ofReal_zero, mul_zero, Finset.sum_const_zero] at h0
    exact tendsto_nhds_unique hT h0
  push_neg at hpos
  have hne2 : ((T.filter (fun p => p.1 = a)).image Prod.snd).Nonempty := by
    obtain ⟨q, hqT, hqa⟩ := Finset.mem_image.1 haT
    exact ⟨q.2, Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.2 ⟨hqT, hqa⟩)⟩
  obtain ⟨b, hbT, hb_le⟩ : ∃ b ∈ (T.filter (fun p => p.1 = a)).image Prod.snd,
      ∀ p ∈ T, p.1 = a → p.2 ≤ b :=
    ⟨_, Finset.max'_mem _ hne2, fun p hp hpa =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.2 ⟨hp, hpa⟩))⟩
  have hab : (a, b) ∈ T := by
    obtain ⟨q, hq, hqb⟩ := Finset.mem_image.1 hbT
    obtain ⟨hqT, hqa⟩ := Finset.mem_filter.1 hq
    have hq' : q = (a, b) := Prod.ext hqa hqb
    rw [← hq']
    exact hqT
  have hb0 : b ≠ 0 := hS (a, b) (hTS hab)
  have hlead : ∀ p ∈ T.erase (a, b), Tendsto (fun u => tm p u / tm (a, b) u) atTop (𝓝 0) := by
    intro p hp
    obtain ⟨hpne, hpT⟩ := Finset.mem_erase.1 hp
    apply tendsto_tm_div
    rcases (ha_le p hpT).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      rcases (hb_le p hpT heq.symm).lt_or_eq with h2 | h2
      · exact h2
      · exact absurd (Prod.ext heq.symm h2) hpne
  have hG : Tendsto (fun u : ℝ => C (a, b) + ∑ p ∈ T.erase (a, b), C p * ((tm p u / tm (a, b) u : ℝ) : ℂ))
      atTop (𝓝 (C (a, b) + ∑ p ∈ T.erase (a, b), C p * ((0 : ℝ) : ℂ))) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ (fun p hp => ((hlead p hp).ofReal).const_mul (C p)))
  simp only [Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero] at hG
  have hinv : Tendsto (fun u : ℝ => (((tm (a, b) u)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_tm_atTop (a, b) hpos hb0)).ofReal
  have hF := hT.mul hinv
  simp only [Complex.ofReal_zero, mul_zero] at hF
  have heq : (fun u : ℝ => (∑ p ∈ T, C p * ((tm p u : ℝ) : ℂ)) * (((tm (a, b) u)⁻¹ : ℝ) : ℂ)) =ᶠ[atTop]
      (fun u : ℝ => C (a, b) + ∑ p ∈ T.erase (a, b), C p * ((tm p u / tm (a, b) u : ℝ) : ℂ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have ht : tm (a, b) u ≠ 0 := (tm_pos (a, b) hu).ne'
    rw [← Finset.add_sum_erase T _ hab, add_mul, Finset.sum_mul]
    congr 1
    · rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht, Complex.ofReal_one, mul_one]
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [mul_assoc, ← Complex.ofReal_mul, div_eq_mul_inv]
  have hC := tendsto_nhds_unique (hF.congr' heq) hG
  exact absurd hC.symm (hTC (a, b) hab)

/-- Grouping a finite sum by the value of `g`. -/
theorem sum_aggregate {m : ℕ} (c : Fin m → ℂ) (g : Fin m → ℝ × ℕ) (u : ℝ) :
    ∑ i, c i * ((tm (g i) u : ℝ) : ℂ) =
      ∑ p ∈ Finset.univ.image g, (∑ i ∈ Finset.univ.filter (fun i => g i = p), c i) * ((tm p u : ℝ) : ℂ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image g)
    (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [(Finset.mem_filter.1 hi).2]

theorem log_inv_exp_neg (u : ℝ) : Real.log (Real.exp (-u))⁻¹ = u := by
  rw [← Real.exp_neg, neg_neg, Real.log_exp]

/-- `e^{-8u} u² · e^{-au} u^k = tm (8 + a, k + 2) u`. -/
theorem exp_identity (u a : ℝ) (k : ℕ) :
    Real.exp (-u) ^ 8 * u ^ 2 * (Real.exp (-u) ^ a * u ^ k) = tm (8 + a, k + 2) u := by
  show _ = Real.exp (-((8 + a) * u)) * u ^ (k + 2)
  have e8 : Real.exp (-u) ^ 8 = Real.exp (-(8 * u)) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg]
  have ea : Real.exp (-u) ^ a = Real.exp (-(a * u)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have e1 : Real.exp (-((8 + a) * u)) = Real.exp (-(8 * u)) * Real.exp (-(a * u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e8, ea, e1, pow_add]
  ring

/-- **Lemma P_asym**. -/
theorem pasym : PasymStatement := by
  intro A hA m c n ℓ N L f hN hO hlim
  have hφ : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
      Filter.Eventually.of_forall (fun u => Real.exp_pos (-u))⟩
  have h1 : Tendsto (fun u : ℝ => (Real.exp (-u) ^ 8 * u ^ 2 : ℝ) • f (Real.exp (-u))) atTop
      (𝓝 ((A : ℝ) : ℂ)) := by
    refine (hlim.comp hφ).congr (fun u => ?_)
    simp only [Function.comp_apply, log_inv_exp_neg]
  have h2 := hO.comp_tendsto hφ
  have h3 : Tendsto (fun u : ℝ => (Real.exp (-u) ^ 8 * u ^ 2 : ℝ) •
      ((fun r : ℝ => f r - ∑ i, c i * ((r ^ (n i) * (Real.log r⁻¹) ^ (ℓ i) : ℝ) : ℂ)) ∘
        fun u : ℝ => Real.exp (-u)) u) atTop (𝓝 0) := by
    refine ((isBigO_refl (fun u : ℝ => (Real.exp (-u) ^ 8 * u ^ 2 : ℝ)) atTop).smul h2).trans_tendsto ?_
    have hlim0 := tendsto_tm_zero (8 + N, L + 2) (by show (0 : ℝ) < 8 + N; linarith)
    refine hlim0.congr (fun u => ?_)
    simp only [Function.comp_apply, log_inv_exp_neg, smul_eq_mul]
    exact (exp_identity u N L).symm
  have hmain : Tendsto (fun u : ℝ => ∑ i, c i * ((tm (8 + n i, ℓ i + 2) u : ℝ) : ℂ)) atTop
      (𝓝 ((A : ℝ) : ℂ)) := by
    have h4 := h1.sub h3
    rw [sub_zero] at h4
    refine h4.congr (fun u => ?_)
    simp only [Function.comp_apply, log_inv_exp_neg, Complex.real_smul]
    rw [← mul_sub, sub_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← exp_identity u (n i) (ℓ i)]
    push_cast
    ring
  have hS : ∀ p ∈ Finset.univ.image (fun i : Fin m => ((8 + n i, ℓ i + 2) : ℝ × ℕ)), p.2 ≠ 0 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    show ℓ i + 2 ≠ 0
    omega
  have h5 := core _ _ _ hS (hmain.congr (fun u => sum_aggregate c (fun i => ((8 + n i, ℓ i + 2) : ℝ × ℕ)) u))
  exact hA (by exact_mod_cast h5)

/-! ## The Target's controls C3 and C4 -/

/-- **C3** (`Controls.NotWickV6.TraceLawExcludesPowerLaws`, stated in the Target): the case `ℓ = 0`, zero remainder,
of P_asym. -/
theorem traceLawExcludesPowerLaws_proof : YangMills.Controls.NotWickV6.TraceLawExcludesPowerLaws := by
  intro A hA m c d f hf
  refine pasym A hA m c (fun k => -(d k)) (fun _ => 0) 0 0 f (by norm_num) ?_
  refine (isBigO_zero _ _).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hf] with r hr
  rw [hr]
  simp [Real.rpow_eq_pow]

/-- **C4** (`Controls.NotWickV6.NotOfPowerLaw`, stated in the Target): from C3 and `finrank_pos_of_isSimple`. -/
theorem notOfPowerLaw_proof : YangMills.Controls.NotWickV6.NotOfPowerLaw := by
  intro g T hg hpow
  rintro ⟨_, _, ⟨Tij, σ, _, _, _, hlim, _⟩⟩
  obtain ⟨m, c, d, hf⟩ := hpow (∑ i, Tij i i)
  have hpos : (0 : ℝ) < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 := by
    have := YangMills.Controls.finrank_pos_of_isSimple g hg
    positivity
  exact traceLawExcludesPowerLaws_proof _ hpos.ne' m c d _ hf hlim

end YangMills.Targets.LemmaG
