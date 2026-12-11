-- YangMillsTarget snapshot of `lattice/Positive.lean` (working repository); text identical to the source except this line and the import lines.
import PositiveCone

/-! # Positivity of the transfer operator: link reflection positivity (Osterwalder–Seiler)

On the periodic lattice of side `2m`, `θ'` (`lrefl`) is the reflection of the time axis `t ↦ 1 - t`, through
the planes `t = 1/2` and `t = m + 1/2` that cut the time links `0 → 1` and `m → m + 1` (the crossing links).
Since `θ = τ₁ ∘ θ'` (`reflect_eq_timeShift_lrefl`), the form `⟨A, T A⟩ = E[conj (A ∘ θ) · (A ∘ τ₁)]` is
`E[conj (Φ ∘ θ') · Φ]` with `Φ = A ∘ τ₁` a function of the links with both ends at times `1, …, m`.

Proof of `E[conj (Φ ∘ θ') Φ] ≥ 0` (`link_rp_finite`), without gauge fixing:
* every crossing link variable `V` is written `V = h k⁻¹` with `h`, `k` independent Haar variables (`psi`,
  `psi_integral`: right invariance of the Haar measure), and the reflection is lifted to the doubled
  configuration space as `Θ`, which swaps `h` and `k` (`psi_Theta`);
* the energy splits as `E₊ + E₊ ∘ θ' + Σ (crossing plaquettes)` (`wilsonEnergy_lsplit`), and the trace of a
  crossing plaquette is `tr (N ∘ Θ · N⁻¹)` with `N` a function of the positive half (`cross_trace`);
* the cone of `PositiveCone.lean` then gives positivity (`weight_good`), for `β ≥ 0`.
The Hilbert space statement follows by taking limits and closure (`transferPositive`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open Function Filter Set MeasureTheory TopologicalSpace YangMills.Controls
open scoped Topology BigOperators Classical ComplexConjugate

section LinkReflection
variable {l : ℕ+}

/-- The link reflection of a link: `t ↦ 1 - t` on the sites; the time link from `t` to `t + 1` goes to the
time link from `-t` to `1 - t`. -/
def lreflLink (e : Link l) : Link l :=
  if e.2 = 3 then (reflSite e.1, 3) else (reflSite e.1 + Pi.single 3 1, e.2)

theorem lreflLink_snd (e : Link l) : (lreflLink e).2 = e.2 := by
  unfold lreflLink; split_ifs with h <;> simp [h]

theorem lreflLink_lreflLink (e : Link l) : lreflLink (lreflLink e) = e := by
  obtain ⟨x, i⟩ := e
  by_cases h : i = 3
  · subst h; simp [lreflLink, reflSite_reflSite]
  · simp [lreflLink, h, reflSite_add_time, reflSite_reflSite]

/-- **The link reflection `θ'` of a gauge field.** -/
def lrefl {g : GaugeGroup} (U : Configuration g l) : Configuration g l :=
  fun e => if e.2 = 3 then (U (lreflLink e))⁻¹ else U (lreflLink e)

theorem lrefl_measurable (g : GaugeGroup) (l : ℕ+) :
    Measurable (lrefl : Configuration g l → Configuration g l) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e.2 = 3
  · simp only [lrefl, if_pos h]; exact (measurable_pi_apply _).inv
  · simp only [lrefl, if_neg h]; exact measurable_pi_apply _

/-- `θ = τ₁ ∘ θ'`. -/
theorem reflect_eq_timeShift_lrefl {g : GaugeGroup} (U : Configuration g l) :
    reflect U = timeShift 1 (lrefl U) := by
  funext e
  obtain ⟨x, i⟩ := e
  by_cases hi : i = 3
  · subst hi
    simp [reflect, reflLink, timeShift, shiftLink, lrefl, lreflLink, reflSite_add_time]
  · simp [reflect, reflLink, timeShift, shiftLink, lrefl, lreflLink, hi, reflSite_add_time]

/-- The link reflection of a plaquette. -/
def lreflPlaq (p : Plaq l) : Plaq l :=
  (if p.2.val.2 = 3 then reflSite p.1 else reflSite p.1 + Pi.single 3 1, p.2)

theorem lreflPlaq_lreflPlaq (p : Plaq l) : lreflPlaq (lreflPlaq p) = p := by
  obtain ⟨x, d⟩ := p
  by_cases h : d.val.2 = 3
  · simp [lreflPlaq, h, reflSite_reflSite]
  · simp [lreflPlaq, h, reflSite_add_time, reflSite_reflSite]

def lreflPlaqEquiv : Plaq l ≃ Plaq l := Function.Involutive.toPerm lreflPlaq lreflPlaq_lreflPlaq

theorem re_trace_aux_refl {g : GaugeGroup} (a b c d : g.image) :
    (c * (b⁻¹ * (a⁻¹ * d⁻¹⁻¹))).1.1.trace.re = (a * (b * (c⁻¹ * d⁻¹))).1.1.trace.re := by
  have h : c * (b⁻¹ * (a⁻¹ * d⁻¹⁻¹)) = d⁻¹ * ((a * (b * (c⁻¹ * d⁻¹)))⁻¹ * d) := by group
  rw [h, trace_mul_comm' d⁻¹, mul_inv_cancel_right, re_trace_inv]

theorem plaqTrace_lrefl {g : GaugeGroup} (U : Configuration g l) (p : Plaq l) :
    plaqTrace (lrefl U) p = plaqTrace U (lreflPlaq p) := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hi : i ≠ 3 := dir_fst_ne ⟨(i, j), hij⟩
  by_cases hj : j = 3
  · subst hj
    unfold plaqTrace plaquette
    simp only [lrefl, lreflLink, lreflPlaq, if_true, if_neg hi, reflSite_add_space x i hi,
      reflSite_add_time, sub_add_cancel]
    rw [re_trace_aux_refl]
  · have hj' : (j : Axis) ≠ 3 := hj
    have e1 : reflSite x + Pi.single i 1 + Pi.single 3 1 = reflSite x + Pi.single 3 1 + Pi.single i 1 :=
      add_right_comm _ _ _
    have e2 : reflSite x + Pi.single j 1 + Pi.single 3 1 = reflSite x + Pi.single 3 1 + Pi.single j 1 :=
      add_right_comm _ _ _
    unfold plaqTrace plaquette
    simp only [lrefl, lreflLink, lreflPlaq, if_neg hi, if_neg hj', reflSite_add_space x i hi,
      reflSite_add_space x j hj', e1, e2]

/-! ### The energy of the positive half `1 ≤ t ≤ m` and the crossing plaquettes -/

/-- `1` for the plaquettes whose links all have both ends at times `1, …, m`. -/
def lposC (m : ℕ) (p : Plaq l) : ℝ :=
  if p.2.val.2 = 3 then (if 1 ≤ (p.1 3).val ∧ (p.1 3).val + 1 ≤ m then 1 else 0)
  else (if 1 ≤ (p.1 3).val ∧ (p.1 3).val ≤ m then 1 else 0)

/-- The crossing plaquettes: time plaquettes based at times `0` and `m`. -/
def crossP (m : ℕ) (p : Plaq l) : Prop := p.2.val.2 = 3 ∧ ((p.1 3).val = 0 ∨ (p.1 3).val = m)

def crossC (m : ℕ) (p : Plaq l) : ℝ := if crossP m p then 1 else 0

theorem val_add_one_of_lt (a : ZMod l.val) (h : a.val + 1 < l.val) : (a + 1).val = a.val + 1 := by
  have h1 : (1 : ZMod l.val).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
  rw [ZMod.val_add, h1]; exact Nat.mod_eq_of_lt h

theorem val_neg_add_one (a : ZMod l.val) (hl : 2 ≤ l.val) :
    (-a + 1).val = if a.val = 0 then 1 else if a.val = 1 then 0 else l.val + 1 - a.val := by
  have ha := ZMod.val_lt a
  have h1 : (a - 1).val = l.val - 1 - (-a).val := by
    have := val_neg_sub_one (-a); rwa [neg_neg] at this
  have h2 := val_neg' a
  have h3 : -a + 1 = -(a - 1) := by ring
  have h4 := val_neg' (a - 1)
  rw [h3, h4, h1, h2]
  split_ifs <;> omega

theorem lcoeff_add {m : ℕ} (hl : l.val = 2 * m) (hm : 1 ≤ m) (p : Plaq l) :
    lposC m p + lposC m (lreflPlaq p) + crossC m p = 1 := by
  obtain ⟨x, d⟩ := p
  have ha := ZMod.val_lt (x 3)
  by_cases h : d.val.2 = 3
  · have e : (reflSite x : Site l) 3 = -x 3 := by simp [reflSite]
    have hv := val_neg' (x 3)
    have e2 : lreflPlaq ((x, d) : Plaq l) = (reflSite x, d) := by simp [lreflPlaq, h]
    rw [e2]
    simp only [lposC, crossC, crossP, h, e, hv, if_true, true_and]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have e : (reflSite x + Pi.single 3 1 : Site l) 3 = -x 3 + 1 := by simp [reflSite]
    have hv := val_neg_add_one (x 3) (by omega)
    have e2 : lreflPlaq ((x, d) : Plaq l) = (reflSite x + Pi.single 3 1, d) := by simp [lreflPlaq, h]
    rw [e2]
    simp only [lposC, crossC, crossP, h, e, hv, if_false, false_and]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- The energy of the positive half. -/
def lhalf {g : GaugeGroup} (m : ℕ) (U : Configuration g l) : ℝ :=
  ∑ p : Plaq l, lposC m p * (1 - plaqTrace U p)

theorem wilsonEnergy_lsplit {g : GaugeGroup} {m : ℕ} (hl : l.val = 2 * m) (hm : 1 ≤ m)
    (U : Configuration g l) :
    wilsonEnergy U = lhalf m U + lhalf m (lrefl U) + ∑ p : Plaq l, crossC m p * (1 - plaqTrace U p) := by
  have hE : wilsonEnergy U = ∑ p : Plaq l, (1 - plaqTrace U p) := rfl
  have h2 : lhalf m (lrefl U) = ∑ p : Plaq l, lposC m (lreflPlaq p) * (1 - plaqTrace U p) := by
    unfold lhalf
    simp only [plaqTrace_lrefl]
    rw [← Equiv.sum_comp lreflPlaqEquiv fun p => lposC m (lreflPlaq p) * (1 - plaqTrace U p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    change _ = lposC m (lreflPlaq (lreflPlaq p)) * _
    rw [lreflPlaq_lreflPlaq]
    rfl
  rw [hE, h2]
  unfold lhalf
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← add_mul, ← add_mul, lcoeff_add hl hm, one_mul]

/-- The links with both ends at times `1, …, m`. -/
def posL (l : ℕ+) (m : ℕ) : Set (Link l) :=
  {e | if e.2 = 3 then 1 ≤ (e.1 3).val ∧ (e.1 3).val + 1 ≤ m else 1 ≤ (e.1 3).val ∧ (e.1 3).val ≤ m}

theorem lhalf_dependsOn {g : GaugeGroup} {m : ℕ} (hl : l.val = 2 * m) :
    DependsOn (lhalf m : Configuration g l → ℝ) (posL l m) := by
  intro U V h
  unfold lhalf
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : lposC m p = 0
  · rw [hc, zero_mul, zero_mul]
  congr 2
  obtain ⟨x, d⟩ := p
  have hd1 : d.val.1 ≠ 3 := dir_fst_ne d
  have ha := ZMod.val_lt (x 3)
  by_cases hd2 : d.val.2 = 3
  · have hlt : 1 ≤ (x 3).val ∧ (x 3).val + 1 ≤ m := by
      by_contra hcon
      exact hc (by simp only [lposC, if_pos hd2, if_neg hcon])
    have hv := val_add_one_of_lt (x 3) (by omega)
    refine plaqTrace_congr U V (x, d) (h _ ?_) (h _ ?_) (h _ ?_) (h _ ?_)
    · simp only [posL, mem_setOf_eq, if_neg hd1]; omega
    · simp only [posL, mem_setOf_eq, if_pos hd2, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm hd1), add_zero]; omega
    · simp only [posL, mem_setOf_eq, if_neg hd1, hd2, Pi.add_apply, Pi.single_eq_same, hv]; omega
    · simp only [posL, mem_setOf_eq, if_pos hd2]; omega
  · have hle : 1 ≤ (x 3).val ∧ (x 3).val ≤ m := by
      by_contra hcon
      exact hc (by simp only [lposC, if_neg hd2, if_neg hcon])
    refine plaqTrace_congr U V (x, d) (h _ ?_) (h _ ?_) (h _ ?_) (h _ ?_)
    · simp only [posL, mem_setOf_eq, if_neg hd1]; omega
    · simp only [posL, mem_setOf_eq, if_neg hd2, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm hd1), add_zero]; omega
    · simp only [posL, mem_setOf_eq, if_neg hd1, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm hd2), add_zero]; omega
    · simp only [posL, mem_setOf_eq, if_neg hd2]; omega

theorem lhalf_measurable (g : GaugeGroup) (l : ℕ+) (m : ℕ) :
    Measurable (lhalf m : Configuration g l → ℝ) := by
  have hc : Continuous (lhalf m : Configuration g l → ℝ) := by
    unfold lhalf plaqTrace plaquette
    fun_prop
  exact hc.measurable

theorem lhalf_nonneg {g : GaugeGroup} (m : ℕ) (U : Configuration g l) : 0 ≤ lhalf m U :=
  Finset.sum_nonneg fun p _ => mul_nonneg (by unfold lposC; split_ifs <;> norm_num)
    (by linarith [(abs_le.mp (plaqTrace_abs_le U p)).2])

end LinkReflection

/-! ## The doubled configuration space: each crossing link is `h k⁻¹` -/

section Doubled
variable {l : ℕ+}

/-- The configurations of the doubled index set: `inl e` carries the link variable (the `h` part on a crossing
link), `inr e` the `k` part of a crossing link (dummy elsewhere). -/
abbrev XConf (g : GaugeGroup) (l : ℕ+) := Link l ⊕ Link l → g.image

/-- The crossing links: time links from time `0` and from time `m`. -/
def cross (m : ℕ) (e : Link l) : Prop := e.2 = 3 ∧ ((e.1 3).val = 0 ∨ (e.1 3).val = m)

theorem reflSite_fix {m : ℕ} (hl : l.val = 2 * m) (x : Site l) (hx : (x 3).val = 0 ∨ (x 3).val = m) :
    reflSite x = x := by
  funext a
  by_cases h3 : a = 3
  · subst h3
    have e : (reflSite x : Site l) 3 = -x 3 := by simp [reflSite]
    rw [e]
    apply ZMod.val_injective
    rw [val_neg' (x 3)]
    split_ifs <;> omega
  · simp [reflSite, h3]

theorem lreflLink_cross {m : ℕ} (hl : l.val = 2 * m) {e : Link l} (he : cross m e) : lreflLink e = e := by
  obtain ⟨x, i⟩ := e
  obtain ⟨h3, hv⟩ := he
  change i = 3 at h3
  subst h3
  simp [lreflLink, reflSite_fix hl x hv]

theorem cross_lreflLink {m : ℕ} (hl : l.val = 2 * m) (e : Link l) : cross m (lreflLink e) ↔ cross m e := by
  obtain ⟨x, i⟩ := e
  by_cases hi : i = 3
  · subst hi
    have e1 : lreflLink ((x, 3) : Link l) = (reflSite x, 3) := by simp [lreflLink]
    have e2 : (reflSite x : Site l) 3 = -x 3 := by simp [reflSite]
    have hv := val_neg' (x 3)
    have ha := ZMod.val_lt (x 3)
    rw [e1]
    simp only [cross, e2, hv, true_and]
    split_ifs <;> constructor <;> intro h <;> omega
  · have e1 : lreflLink ((x, i) : Link l) = (reflSite x + Pi.single 3 1, i) := by simp [lreflLink, hi]
    rw [e1]
    simp only [cross, hi, false_and]

/-- The permutation of the doubled index set under `Θ`. -/
def lsig (m : ℕ) : Link l ⊕ Link l → Link l ⊕ Link l
  | .inl e => if cross m e then .inr e else .inl (lreflLink e)
  | .inr e => if cross m e then .inl e else .inr e

/-- Where `Θ` inverts. -/
def lsgn (m : ℕ) : Link l ⊕ Link l → Prop
  | .inl e => ¬ cross m e ∧ e.2 = 3
  | .inr _ => False

theorem lsig_lsig {m : ℕ} (hl : l.val = 2 * m) : Involutive (lsig (l := l) m) := by
  rintro (e | e)
  · by_cases he : cross m e
    · simp only [lsig, if_pos he]
    · have h' : ¬ cross m (lreflLink e) := fun h => he ((cross_lreflLink hl e).mp h)
      simp only [lsig, if_neg he, if_neg h', lreflLink_lreflLink]
  · by_cases he : cross m e
    · simp only [lsig, if_pos he]
    · simp only [lsig, if_neg he]

/-- **The lifted reflection `Θ`**: `θ'` on the link variables off the crossing links; on a crossing link it
swaps the two halves `h ↔ k`. -/
def Theta {g : GaugeGroup} (m : ℕ) (Z : XConf g l) : XConf g l :=
  fun i => if lsgn m i then (Z (lsig m i))⁻¹ else Z (lsig m i)

theorem Theta_preserving (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] {m : ℕ} (hl : l.val = 2 * m) :
    MeasurePreserving (Theta m : XConf g l → XConf g l) (Measure.pi fun _ => haar)
      (Measure.pi fun _ => haar) :=
  signedPerm_preserving haar (lsig_lsig hl).toPerm (lsgn m)

variable {g : GaugeGroup}

theorem Theta_inl_cross {m : ℕ} {Z : XConf g l} {e : Link l} (he : cross m e) :
    Theta m Z (.inl e) = Z (.inr e) := by
  unfold Theta
  rw [if_neg (show ¬ lsgn m (.inl e) from fun h => h.1 he)]
  simp only [lsig, if_pos he]

theorem Theta_inr_cross {m : ℕ} {Z : XConf g l} {e : Link l} (he : cross m e) :
    Theta m Z (.inr e) = Z (.inl e) := by
  unfold Theta
  rw [if_neg (show ¬ lsgn m (.inr e) from fun h => h)]
  simp only [lsig, if_pos he]

theorem Theta_inl_time {m : ℕ} {Z : XConf g l} {e : Link l} (he : ¬ cross m e) (h3 : e.2 = 3) :
    Theta m Z (.inl e) = (Z (.inl (lreflLink e)))⁻¹ := by
  unfold Theta
  rw [if_pos (show lsgn m (.inl e) from ⟨he, h3⟩)]
  simp only [lsig, if_neg he]

theorem Theta_inl_space {m : ℕ} {Z : XConf g l} {e : Link l} (h3 : e.2 ≠ 3) :
    Theta m Z (.inl e) = Z (.inl (lreflLink e)) := by
  have he : ¬ cross m e := fun h => h3 h.1
  unfold Theta
  rw [if_neg (show ¬ lsgn m (.inl e) from fun h => h3 h.2)]
  simp only [lsig, if_neg he]

/-- The gauge field of a doubled configuration: `h k⁻¹` on the crossing links. -/
def psi (m : ℕ) (Z : XConf g l) : Configuration g l :=
  fun e => if cross m e then Z (.inl e) * (Z (.inr e))⁻¹ else Z (.inl e)

theorem psi_cross {m : ℕ} {Z : XConf g l} {e : Link l} (he : cross m e) :
    psi m Z e = Z (.inl e) * (Z (.inr e))⁻¹ := if_pos he

theorem psi_ncross {m : ℕ} {Z : XConf g l} {e : Link l} (he : ¬ cross m e) : psi m Z e = Z (.inl e) :=
  if_neg he

theorem psi_measurable (m : ℕ) : Measurable (psi m : XConf g l → Configuration g l) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : cross m e
  · simp only [psi, if_pos h]; exact (measurable_pi_apply _).mul (measurable_pi_apply _).inv
  · simp only [psi, if_neg h]; exact measurable_pi_apply _

/-- `Θ` covers `θ'`. -/
theorem psi_Theta {m : ℕ} (hl : l.val = 2 * m) (Z : XConf g l) : psi m (Theta m Z) = lrefl (psi m Z) := by
  funext e
  by_cases he : cross m e
  · have hfix := lreflLink_cross hl he
    have h3 : e.2 = 3 := he.1
    rw [psi_cross he, Theta_inl_cross he, Theta_inr_cross he]
    simp only [lrefl, if_pos h3, hfix, psi_cross he, mul_inv_rev, inv_inv]
  · have h' : ¬ cross m (lreflLink e) := fun h => he ((cross_lreflLink hl e).mp h)
    rw [psi_ncross he]
    by_cases h3 : e.2 = 3
    · rw [Theta_inl_time he h3]; simp only [lrefl, if_pos h3, psi_ncross h']
    · rw [Theta_inl_space h3]; simp only [lrefl, if_neg h3, psi_ncross h']

def psi2 (m : ℕ) (w : Configuration g l × Configuration g l) : Configuration g l :=
  fun e => if cross m e then w.1 e * (w.2 e)⁻¹ else w.1 e

/-- **Splitting the crossing links**: the product Haar measure is the image of the doubled one under `psi`. -/
theorem psi_integral (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
    [haar.IsMulLeftInvariant] (m : ℕ) (F : Configuration g l → ℂ) (hF : Measurable F) (b : ℝ)
    (bF : ∀ U, ‖F U‖ ≤ b) :
    ∫ U, F U ∂prior g l haar = ∫ Z, F (psi m Z) ∂(Measure.pi fun _ : Link l ⊕ Link l => haar) := by
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : Link l ⊕ Link l => haar)
  have hψ2 : Measurable (psi2 m : Configuration g l × Configuration g l → Configuration g l) := by
    refine measurable_pi_lambda _ fun e => ?_
    by_cases h : cross m e
    · simp only [psi2, if_pos h]
      exact ((measurable_pi_apply e).comp measurable_fst).mul
        ((measurable_pi_apply e).comp measurable_snd).inv
    · simp only [psi2, if_neg h]; exact (measurable_pi_apply e).comp measurable_fst
  have e1 : ∫ Z, F (psi m Z) ∂(Measure.pi fun _ : Link l ⊕ Link l => haar) =
      ∫ w, F (psi2 m w) ∂((prior g l haar).prod (prior g l haar)) :=
    hmp.integral_comp' (fun w => F (psi2 m w))
  have hc : ∀ U K : Configuration g l,
      psi2 m (U, K) = U * (fun e => if cross m e then (K e)⁻¹ else 1) := by
    intro U K
    funext e
    by_cases h : cross m e <;> simp [psi2, h]
  haveI : haar.IsMulRightInvariant := by rw [← haar.inv_eq_self]; infer_instance
  have h2 : ∀ K : Configuration g l, ∫ U, F (psi2 m (U, K)) ∂prior g l haar = ∫ U, F U ∂prior g l haar := by
    intro K
    simp only [hc]
    exact integral_mul_right_eq_self F _
  rw [e1, integral_prod_symm (fun w => F (psi2 m w))
    (integrable_bdd _ (fun w => F (psi2 m w)) (hF.comp hψ2) b fun w => bF _)]
  simp only [h2]
  rw [integral_const]
  simp

/-- The coordinates of the positive half of the doubled space: the links of `posL`, the `h` parts of the
crossing links at time `m`, the `k` parts of the crossing links at time `0`. -/
def posP (m : ℕ) : Link l ⊕ Link l → Prop
  | .inl e => e ∈ posL l m ∨ (e.2 = 3 ∧ (e.1 3).val = m)
  | .inr e => e.2 = 3 ∧ (e.1 3).val = 0

def PP (m : ℕ) : Set (Link l ⊕ Link l) := {i | posP m i}

theorem posL_not_cross {m : ℕ} {e : Link l} (he : e ∈ posL l m) : ¬ cross m e := by
  rintro ⟨h3, hv⟩
  simp only [posL, mem_setOf_eq, if_pos h3] at he
  omega

theorem lsig_not_mem {m : ℕ} (hl : l.val = 2 * m) (hm : 1 ≤ m) (i : Link l ⊕ Link l)
    (hi : i ∈ PP (l := l) m) : lsig m i ∉ PP (l := l) m := by
  rcases i with ⟨x, j⟩ | ⟨x, j⟩
  · have ha := ZMod.val_lt (x 3)
    change posP m (.inl (x, j)) at hi
    simp only [posP, posL, mem_setOf_eq] at hi
    by_cases hc : cross m ((x, j) : Link l)
    · rw [show lsig m (.inl (x, j)) = .inr (x, j) from if_pos hc]
      change ¬ posP m (.inr (x, j))
      obtain ⟨h3, hv⟩ := hc
      change j = 3 at h3
      subst h3
      simp only [posP, if_true, true_and] at hi ⊢
      omega
    · rw [show lsig m (.inl (x, j)) = .inl (lreflLink (x, j)) from if_neg hc]
      change ¬ posP m (.inl (lreflLink (x, j)))
      simp only [posP, posL, mem_setOf_eq, lreflLink_snd]
      by_cases hj : j = 3
      · subst hj
        have hc' : ¬ ((x 3).val = 0 ∨ (x 3).val = m) := fun h => hc ⟨rfl, h⟩
        have e : (lreflLink ((x, 3) : Link l)).1 3 = -x 3 := by simp [lreflLink, reflSite]
        have hv := val_neg' (x 3)
        simp only [if_true, true_and, e, hv] at hi ⊢
        split_ifs at hi ⊢ <;> omega
      · have e : (lreflLink ((x, j) : Link l)).1 3 = -x 3 + 1 := by simp [lreflLink, reflSite, hj]
        have hv := val_neg_add_one (x 3) (by omega)
        simp only [hj, false_and, or_false, e, hv] at hi ⊢
        split_ifs at hi ⊢ <;> omega
  · change posP m (.inr (x, j)) at hi
    obtain ⟨h3, h0⟩ := hi
    have hc : cross m ((x, j) : Link l) := ⟨h3, Or.inl h0⟩
    rw [show lsig m (.inr (x, j)) = .inl (x, j) from if_pos hc]
    change ¬ posP m (.inl (x, j))
    change j = 3 at h3
    change (x 3).val = 0 at h0
    subst h3
    simp only [posP, posL, mem_setOf_eq, if_true, true_and, h0]
    omega

theorem Theta_hP {m : ℕ} (hl : l.val = 2 * m) (hm : 1 ≤ m) :
    ∀ U V : XConf g l, ∀ i ∈ PP (l := l) m, Theta m (mix (PP m) U V) i = Theta m V i := by
  intro U V i hi
  have h := lsig_not_mem hl hm i hi
  simp only [Theta, mix, if_neg h]

/-! ### The crossing plaquettes -/

/-- The group element of the positive half whose reflection, times its inverse, is a crossing plaquette. -/
def Nfun (x : Site l) (i : Axis) : XConf g l → g.image :=
  if (x 3).val = 0 then
    fun Z => (Z (.inr (x, 3)))⁻¹ * (Z (.inl (x + Pi.single 3 1, i)) * Z (.inr (x + Pi.single i 1, 3)))
  else fun Z => (Z (.inl (x, 3)))⁻¹ * (Z (.inl (x, i)) * Z (.inl (x + Pi.single i 1, 3)))

theorem Nfun_measurable (x : Site l) (i : Axis) : Measurable (Nfun (g := g) x i) := by
  unfold Nfun
  split_ifs
  · exact (measurable_pi_apply _).inv.mul ((measurable_pi_apply _).mul (measurable_pi_apply _))
  · exact (measurable_pi_apply _).inv.mul ((measurable_pi_apply _).mul (measurable_pi_apply _))

theorem Nfun_dependsOn {m : ℕ} (hl : l.val = 2 * m) (hm : 1 ≤ m) (x : Site l) (i : Axis) (hi : i ≠ 3)
    (hx : (x 3).val = 0 ∨ (x 3).val = m) : DependsOn (Nfun (g := g) x i) (PP (l := l) m) := by
  have hxi : (x + Pi.single i 1 : Site l) 3 = x 3 := by simp [Pi.single_eq_of_ne (Ne.symm hi)]
  unfold Nfun
  split_ifs with h0
  · have hv1 : (x 3 + 1).val = 1 := by rw [val_add_one_of_lt _ (by omega), h0]
    have m1 : (Sum.inr (x, 3) : Link l ⊕ Link l) ∈ PP (l := l) m := by
      show posP (l := l) m (.inr (x, 3)); exact ⟨rfl, h0⟩
    have m2 : (Sum.inl (x + Pi.single 3 1, i) : Link l ⊕ Link l) ∈ PP (l := l) m := by
      show posP (l := l) m (.inl (x + Pi.single 3 1, i))
      refine Or.inl ?_
      simp only [posL, mem_setOf_eq, if_neg hi, Pi.add_apply, Pi.single_eq_same, hv1]
      omega
    have m3 : (Sum.inr (x + Pi.single i 1, 3) : Link l ⊕ Link l) ∈ PP (l := l) m := by
      show posP (l := l) m (.inr (x + Pi.single i 1, 3))
      exact ⟨rfl, by show ((x + Pi.single i 1 : Site l) 3).val = 0; rw [hxi]; exact h0⟩
    intro Z Z' h
    simp only [h _ m1, h _ m2, h _ m3]
  · have hxm : (x 3).val = m := hx.resolve_left h0
    have m1 : (Sum.inl (x, 3) : Link l ⊕ Link l) ∈ PP (l := l) m := by
      show posP (l := l) m (.inl (x, 3)); exact Or.inr ⟨rfl, hxm⟩
    have m2 : (Sum.inl (x, i) : Link l ⊕ Link l) ∈ PP (l := l) m := by
      show posP (l := l) m (.inl (x, i))
      refine Or.inl ?_
      simp only [posL, mem_setOf_eq, if_neg hi]
      omega
    have m3 : (Sum.inl (x + Pi.single i 1, 3) : Link l ⊕ Link l) ∈ PP (l := l) m := by
      show posP (l := l) m (.inl (x + Pi.single i 1, 3))
      exact Or.inr ⟨rfl, by show ((x + Pi.single i 1 : Site l) 3).val = m; rw [hxi]; exact hxm⟩
    intro Z Z' h
    simp only [h _ m1, h _ m2, h _ m3]

theorem re_trace_cross0 (A C h₀ h₁ k₀ k₁ : g.image) :
    (A * (h₁ * k₁⁻¹ * (C⁻¹ * (h₀ * k₀⁻¹)⁻¹))).1.1.trace.re =
      ((h₀⁻¹ * (A * h₁)) * (k₀⁻¹ * (C * k₁))⁻¹).1.1.trace.re := by
  have e : (h₀⁻¹ * (A * h₁)) * (k₀⁻¹ * (C * k₁))⁻¹ =
      h₀⁻¹ * ((A * (h₁ * k₁⁻¹ * (C⁻¹ * (h₀ * k₀⁻¹)⁻¹))) * h₀) := by group
  rw [e, trace_mul_comm' h₀⁻¹, mul_inv_cancel_right]

theorem re_trace_crossm (A C h₀ h₁ k₀ k₁ : g.image) :
    (A * (h₁ * k₁⁻¹ * (C⁻¹ * (h₀ * k₀⁻¹)⁻¹))).1.1.trace.re =
      ((k₀⁻¹ * (C * k₁)) * (h₀⁻¹ * (A * h₁))⁻¹).1.1.trace.re := by
  have e : (k₀⁻¹ * (C * k₁)) * (h₀⁻¹ * (A * h₁))⁻¹ =
      h₀⁻¹ * ((A * (h₁ * k₁⁻¹ * (C⁻¹ * (h₀ * k₀⁻¹)⁻¹)))⁻¹ * h₀) := by group
  rw [e, trace_mul_comm' h₀⁻¹, mul_inv_cancel_right, re_trace_inv]

/-- **The trace of a crossing plaquette** is `Re tr (N ∘ Θ · N⁻¹)`. -/
theorem cross_trace {m : ℕ} (hl : l.val = 2 * m) (Z : XConf g l) (x : Site l) (i : Axis) (hi : i ≠ 3)
    (hx : (x 3).val = 0 ∨ (x 3).val = m) :
    (plaquette (psi m Z) x i 3).1.1.trace.re = (Nfun x i (Theta m Z) * (Nfun x i Z)⁻¹).1.1.trace.re := by
  have hxi : (x + Pi.single i 1 : Site l) 3 = x 3 := by simp [Pi.single_eq_of_ne (Ne.symm hi)]
  have hc0 : cross m ((x, 3) : Link l) := ⟨rfl, hx⟩
  have hc1 : cross m ((x + Pi.single i 1, 3) : Link l) :=
    ⟨rfl, by show ((x + Pi.single i 1 : Site l) 3).val = 0 ∨ ((x + Pi.single i 1 : Site l) 3).val = m; rw [hxi]; exact hx⟩
  have hn1 : ¬ cross m ((x, i) : Link l) := fun h => hi h.1
  have hn2 : ¬ cross m ((x + Pi.single 3 1, i) : Link l) := fun h => hi h.1
  have hfix := reflSite_fix hl x hx
  unfold plaquette
  rw [psi_ncross hn1, psi_cross hc1, psi_ncross hn2, psi_cross hc0]
  unfold Nfun
  split_ifs with h0
  · beta_reduce
    rw [Theta_inr_cross hc0, Theta_inr_cross hc1, Theta_inl_space (show ((x + Pi.single 3 1, i) : Link l).2 ≠ 3 from hi)]
    simp only [lreflLink, if_neg hi, reflSite_add_time, sub_add_cancel, hfix]
    exact re_trace_cross0 _ _ _ _ _ _
  · beta_reduce
    rw [Theta_inl_cross hc0, Theta_inl_cross hc1, Theta_inl_space (show ((x, i) : Link l).2 ≠ 3 from hi)]
    simp only [lreflLink, if_neg hi, hfix]
    exact re_trace_crossm _ _ _ _ _ _

end Doubled

/-! ## Link reflection positivity on the finite lattice -/

section FiniteRP
variable {l : ℕ+}

theorem stepF (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hl : l.val = 2 * m) (hm : 1 ≤ m) (p : Plaq l) (q : XConf g l → ℂ)
    (hq : Good haar (Theta m) (PP (l := l) m) q) :
    Good haar (Theta m) (PP (l := l) m)
      (fun Z => q Z * ((Real.exp (-β * (crossC m p * (1 - plaqTrace (psi m Z) p))) : ℝ) : ℂ)) := by
  have hΘm := (Theta_preserving g haar hl).measurable
  by_cases hc : crossP m p
  · obtain ⟨x, d⟩ := p
    have hd : d.val.2 = 3 := hc.1
    have hi : d.val.1 ≠ 3 := dir_fst_ne d
    have key : ∀ Z : XConf g l, plaqTrace (psi m Z) (x, d) =
        (Nfun x d.val.1 (Theta m Z) * (Nfun x d.val.1 Z)⁻¹).1.1.trace.re / ((g.n + 1 : ℕ) : ℝ) := by
      intro Z
      unfold plaqTrace
      have := cross_trace hl Z x d.val.1 hi hc.2
      rw [← hd] at this
      rw [← this]
    have e : (fun Z => q Z * ((Real.exp (-β * (crossC m (x, d) * (1 - plaqTrace (psi m Z) (x, d)))) : ℝ) : ℂ)) =
        fun Z => ((Real.exp (-β) : ℝ) : ℂ) * (q Z * ((Real.exp ((β / ((g.n + 1 : ℕ) : ℝ)) *
          (Nfun x d.val.1 (Theta m Z) * (Nfun x d.val.1 Z)⁻¹).1.1.trace.re) : ℝ) : ℂ)) := by
      funext Z
      rw [key Z]
      simp only [crossC, if_pos hc, one_mul]
      rw [show -β * (1 - (Nfun x d.val.1 (Theta m Z) * (Nfun x d.val.1 Z)⁻¹).1.1.trace.re /
          ((g.n + 1 : ℕ) : ℝ)) = -β + (β / ((g.n + 1 : ℕ) : ℝ)) *
          (Nfun x d.val.1 (Theta m Z) * (Nfun x d.val.1 Z)⁻¹).1.1.trace.re by ring, Real.exp_add]
      push_cast
      ring
    rw [e]
    exact (hq.mul_exp_trace hΘm (Nfun_measurable x d.val.1) (Nfun_dependsOn hl hm x d.val.1 hi hc.2)
      (by positivity)).smul (Real.exp_pos _).le
  · have e : (fun Z => q Z * ((Real.exp (-β * (crossC m p * (1 - plaqTrace (psi m Z) p))) : ℝ) : ℂ)) = q := by
      funext Z
      simp [crossC, hc]
    rw [e]
    exact hq

/-- **The Boltzmann weight is good**, for `β ≥ 0`. -/
theorem weight_good (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hl : l.val = 2 * m) (hm : 1 ≤ m) :
    Good haar (Theta m) (PP (l := l) m) (fun Z : XConf g l => ((weight β (psi m Z) : ℝ) : ℂ)) := by
  have hΘ := Theta_preserving g haar hl
  have hΘm := hΘ.measurable
  have h1 : Good haar (Theta m) (PP (l := l) m) (fun _ : XConf g l => (1 : ℂ)) := good_one hΘ (Theta_hP hl hm)
  set k : XConf g l → ℂ := fun Z => ((Real.exp (-β * lhalf m (psi m Z)) : ℝ) : ℂ) with hk_def
  have hk : Measurable k := Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    (((lhalf_measurable g l m).comp (psi_measurable m)).const_mul _))
  have bk : ∃ b : ℝ, ∀ Z, ‖k Z‖ ≤ b := ⟨1, fun Z => by
    simp only [hk_def, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [lhalf_nonneg (g := g) m (psi m Z)])⟩
  have dk : DependsOn k (PP (l := l) m) := by
    intro Z Z' h
    have : lhalf m (psi m Z) = lhalf m (psi m Z') := lhalf_dependsOn hl (fun e he => by
      rw [psi_ncross (posL_not_cross he), psi_ncross (posL_not_cross he)]
      exact h _ (Or.inl he))
    simp only [hk_def, this]
  have h2 := h1.mul_elem hΘm hk bk dk
  set F : Plaq l → XConf g l → ℂ :=
    fun p Z => ((Real.exp (-β * (crossC m p * (1 - plaqTrace (psi m Z) p))) : ℝ) : ℂ) with hF_def
  have hprod : ∀ q, Good haar (Theta m) (PP (l := l) m) q →
      Good haar (Theta m) (PP (l := l) m) (fun Z => q Z * (∏ p, F p) Z) :=
    Finset.prod_induction (s := Finset.univ) F
      (fun f => ∀ q, Good haar (Theta m) (PP (l := l) m) q →
        Good haar (Theta m) (PP (l := l) m) (fun Z => q Z * f Z))
      (fun a b ha hb q hq => by
        have e : (fun Z => q Z * (a * b) Z) = (fun Z => (q Z * a Z) * b Z) := by
          funext Z; rw [Pi.mul_apply, mul_assoc]
        rw [e]
        exact hb _ (ha q hq))
      (fun q hq => by
        have e : (fun Z => q Z * (1 : XConf g l → ℂ) Z) = q := by
          funext Z; rw [Pi.one_apply, mul_one]
        rw [e]
        exact hq)
      (fun p _ q hq => stepF g haar hβ hl hm p q hq)
  have h3 := hprod _ h2
  have e : (fun Z : XConf g l => ((weight β (psi m Z) : ℝ) : ℂ)) =
      fun Z => (1 * (conj (k (Theta m Z)) * k Z)) * (∏ p, F p) Z := by
    funext Z
    rw [Finset.prod_apply]
    simp only [hk_def, hF_def, Complex.conj_ofReal, one_mul]
    have hr : weight β (psi m Z) = Real.exp (-β * lhalf m (psi m (Theta m Z))) *
        Real.exp (-β * lhalf m (psi m Z)) *
          ∏ p, Real.exp (-β * (crossC m p * (1 - plaqTrace (psi m Z) p))) := by
      unfold weight
      rw [wilsonEnergy_lsplit hl hm, psi_Theta hl, mul_add, mul_add, Real.exp_add, Real.exp_add,
        Finset.mul_sum, Real.exp_sum]
      ring
    rw [hr]
    push_cast
    ring
  rw [e]
  exact h3

/-- **Link reflection positivity** on the periodic lattice of side `2m`, `β ≥ 0`, Haar measure:
`E[conj (Φ ∘ θ') · Φ] ≥ 0` for every bounded measurable `Φ` of the links with both ends at times `1, …, m`. -/
theorem link_rp_finite (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hl : l.val = 2 * m)
    (hm : 1 ≤ m) (Φ : Configuration g l → ℂ) (hΦ : Measurable Φ) (a : ℝ) (bΦ : ∀ U, ‖Φ U‖ ≤ a)
    (dΦ : DependsOn Φ (posL l m)) :
    PosC (∫ U, conj (Φ (lrefl U)) * Φ U ∂wilsonLaw g l β haar) := by
  rw [integral_wilsonLaw]
  have hW : ∀ U : Configuration g l, ‖((weight β U : ℝ) : ℂ) * (conj (Φ (lrefl U)) * Φ U)‖ ≤
      Real.exp (|β| * (2 * Fintype.card (Site l × Directions))) * (a * a) := by
    intro U
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (weight_pos β U).le]
    have ha : 0 ≤ a := (norm_nonneg _).trans (bΦ U)
    refine mul_le_mul ?_ (mul_le_mul (bΦ _) (bΦ _) (norm_nonneg _) ha) (by positivity) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    calc -β * wilsonEnergy U ≤ |-β * wilsonEnergy U| := le_abs_self _
      _ = |β| * |wilsonEnergy U| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (wilsonEnergy_bound g l U) (abs_nonneg _)
  have hmeas : Measurable fun U : Configuration g l => ((weight β U : ℝ) : ℂ) * (conj (Φ (lrefl U)) * Φ U) :=
    (Complex.measurable_ofReal.comp (weight_measurable g l β)).mul
      ((Complex.continuous_conj.measurable.comp (hΦ.comp (lrefl_measurable g l))).mul hΦ)
  rw [psi_integral haar m _ hmeas _ hW]
  simp only [← psi_Theta hl]
  have hdep : DependsOn (Φ ∘ psi m) (PP (l := l) m) := by
    intro Z Z' h
    simp only [Function.comp_apply]
    apply dΦ
    intro e he
    rw [psi_ncross (posL_not_cross he), psi_ncross (posL_not_cross he)]
    exact h _ (Or.inl he)
  have hpos := (weight_good g haar hβ hl hm).2.2 (Φ ∘ psi m) (hΦ.comp (psi_measurable m))
    ⟨a, fun Z => bΦ _⟩ hdep
  rw [← Complex.ofReal_inv]
  exact hpos.real_mul (inv_nonneg.mpr (partition_pos g l β haar).le)

end FiniteRP

/-! ## The infinite-volume transfer operator is positive -/

theorem obs_dependsOn_posL {g : GaugeGroup} (A : LocalObs g) (s : ℕ) (hs : A.InSlab s) (m : ℕ+)
    (hm : s + 1 ≤ m.val) :
    DependsOn (A.onTorus (2 * m) ∘ timeShift 1) (posL (2 * m) m.val) := by
  intro U V h
  show A.fn (unroll (timeShift 1 U)) = A.fn (unroll (timeShift 1 V))
  apply A.dependsOn
  intro e he
  show U (shiftLink 1 (projLink (2 * m) e)) = V (shiftLink 1 (projLink (2 * m) e))
  apply h
  obtain ⟨h0, h1⟩ := hs e he
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hl : ((2 * m : ℕ+)).val = 2 * m.val := rfl
  have ht0 : (shiftLink 1 (projLink (2 * m) e)).1 3 =
      ((e.1 3 : ℤ) : ZMod (2 * m : ℕ+).val) + ((1 : ℕ) : ZMod (2 * m : ℕ+).val) := by
    simp only [shiftLink, projLink, Pi.add_apply, Pi.single_eq_same]
  have ht : (shiftLink 1 (projLink (2 * m) e)).1 3 = ((n + 1 : ℕ) : ZMod (2 * m : ℕ+).val) := by
    rw [ht0, hn]
    rw [Int.cast_natCast, Nat.cast_add]
  have hv : ((shiftLink 1 (projLink (2 * m) e)).1 3).val = n + 1 := by
    rw [ht, ZMod.val_natCast_of_lt (by rw [hl]; split_ifs at h1 <;> omega)]
  have h2 : (shiftLink 1 (projLink (2 * m) e)).2 = e.2 := rfl
  simp only [posL, mem_setOf_eq, h2, hv]
  split_ifs at h1 ⊢ <;> omega

theorem finite_pos (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] {β : ℝ} (hβ : 0 ≤ β) (A : LocalObs g) (s : ℕ)
    (hs : A.InSlab s) (m : ℕ+) (hm : (⟨s + 1, Nat.succ_pos _⟩ : ℕ+) ≤ m) :
    PosC (rpForm g (2 * m) β haar (A.onTorus (2 * m)) (A.onTorus (2 * m) ∘ timeShift 1)) := by
  have hm' : s + 1 ≤ m.val := hm
  have hl : ((2 * m : ℕ+)).val = 2 * m.val := rfl
  have e : rpForm g (2 * m) β haar (A.onTorus (2 * m)) (A.onTorus (2 * m) ∘ timeShift 1) =
      ∫ U, conj ((A.onTorus (2 * m) ∘ timeShift 1) (lrefl U)) * (A.onTorus (2 * m) ∘ timeShift 1) U
        ∂wilsonLaw g (2 * m) β haar := by
    unfold rpForm
    simp only [reflect_eq_timeShift_lrefl, Function.comp_apply]
  rw [e]
  exact link_rp_finite g haar hβ hl (by omega) _
    ((A.onTorus_measurable _).comp (timeShift_measurable g _ 1)) A.bound (fun U => A.le_bound _)
    (obs_dependsOn_posL A s hs m hm')

/-- **Target 1: the infinite-volume transfer operator is positive.** -/
theorem transferPositive : TransferPositive := by
  intro g haar _ _ _ β hβ H _ _ L x
  have hclosed : IsClosed {y : H | 0 ≤ (inner ℂ y (L.T y)).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp (continuous_id.inner L.T.continuous))
  have hsub : L.J '' {A | ∃ s, A.InSlab s} ⊆ {y : H | 0 ≤ (inner ℂ y (L.T y)).re} := by
    rintro _ ⟨A, ⟨s, hs⟩, rfl⟩
    have lim := L.limit A A s hs hs 1
    simp only [Function.iterate_one] at lim
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp lim) ?_
    filter_upwards [eventually_ge_atTop (⟨s + 1, Nat.succ_pos _⟩ : ℕ+)] with m hm
    exact (finite_pos g haar hβ A s hs m hm).1
  exact (hclosed.closure_subset_iff.mpr hsub) (L.dense x)

/-- **Target 2: the strong-coupling spectral gap with a positive transfer operator.** -/
theorem strongCouplingPositiveGap : StrongCouplingPositiveGap := by
  obtain ⟨β₀, c, h0, hc, hcb, h⟩ := strongCouplingSpectralGap
  refine ⟨β₀, c, h0, hc, hcb, ?_⟩
  intro g haar _ _ _ β hβ hβ'
  obtain ⟨H, i1, i2, i3, L, hT, hgap⟩ := h g haar β hβ hβ'
  exact ⟨H, i1, i2, i3, L, hT, fun x => transferPositive g haar β hβ H L x, hgap⟩

end YangMills.Strong
