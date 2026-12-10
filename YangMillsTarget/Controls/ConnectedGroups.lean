-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/ConnectedGroups.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Wightman

/-! # Controls for the connectedness hypothesis: statements and proofs

`MillenniumYangMills` quantifies over gauge groups `g` that are simple (`g.IsSimple`) AND connected
(`ConnectedSpace g.image`). The three statements below check that the connectedness hypothesis is reasonable;
their proofs follow in this file (section 2).

1. `SU2Connected` (sanity instance): SU(2) in its defining representation satisfies the hypothesis.
2. `HypothesesSatisfiable` (non-vacuity): some gauge group satisfies BOTH hypotheses of `MillenniumYangMills`,
   so the statement is not vacuously true.
3. `ConnectednessRestricts` (the hypothesis has content): some simple gauge group is excluded by connectedness,
   e.g. the image `{u ∈ U(2) : det u = 1 ∨ det u = -1}` (Lie algebra su(2), two components).

Proofs (section 2):

* `su2Connected`: SU(2) is connected. The map `v ↦ [[α, -β̄], [β, ᾱ]]` (with `α = v₀ + i v₁`, `β = v₂ + i v₃`) sends the
  unit 3-sphere of `ℝ⁴` onto the determinant-one unitaries, and the sphere is connected.
* `hypothesesSatisfiable`: the explicit group `su2Group` (image SU(2), Lie algebra su(2)) is simple and connected.
* `connectednessRestricts`: the explicit group `pmGroup` (image `{u ∈ U(2) : det u = ±1}`, Lie algebra su(2)) is simple and not
  connected (`det = 1` is a proper nonempty clopen subset).

The Lie algebra su(2) = skew-Hermitian traceless `2 × 2` matrices. The `generates` field needs
`det (exp X) = 1` for `X ∈ su(2)`; without `det ∘ exp = exp ∘ trace` in Mathlib we use the quaternionic structure
`J X̄ J⁻¹ = X` (so `det (exp X)` is real, hence `±1`) and halving (`exp X = exp (X/2)²`). Simplicity: with the basis
`e₁, e₂, e₃` (`[e₁, e₂] = 2 e₃` cyclically), `Y + ¼ [eᵢ, [eᵢ, Y]]` is the `eᵢ`-component of `Y`.
-/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.ConnectedGroups

/-! ## 1. The statements -/

/-- `g` is SU(N) in its defining representation: `N = n + 1` and the image is the determinant-one unitaries. -/
def IsSU (g : GaugeGroup) (N : ℕ) : Prop :=
  g.n + 1 = N ∧ ∀ u : UnitaryRepresentation g.n, u ∈ g.image ↔ (u : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ).det = 1

def SU2Connected : Prop := ∀ g : GaugeGroup, IsSU g 2 → ConnectedSpace g.image

def HypothesesSatisfiable : Prop := ∃ g : GaugeGroup, g.IsSimple ∧ ConnectedSpace g.image

def ConnectednessRestricts : Prop := ∃ g : GaugeGroup, g.IsSimple ∧ ¬ ConnectedSpace g.image

/-! ## 2. The proofs -/

open YangMills Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev U2 := UnitaryRepresentation 1

/-! ## Skew-Hermitian generators -/

section matrix
variable {m : ℕ}

lemma exp_mul_exp_neg' (X : Matrix (Fin m) (Fin m) ℂ) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X))]
  simp

lemma skew_of_exp' (X : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ unitaryGroup (Fin m) ℂ) : Xᴴ = -X := by
  letI : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
  have heq : (fun t : ℝ => NormedSpace.exp (t • Xᴴ)) = fun t : ℝ => NormedSpace.exp (t • (-X)) := by
    funext t
    have hu := h t
    rw [mem_unitaryGroup_iff'] at hu
    have hs : star (NormedSpace.exp (t • X)) = NormedSpace.exp (t • Xᴴ) := by
      rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul]; simp
    rw [← hs, smul_neg, ← neg_smul]
    calc star (NormedSpace.exp (t • X))
        = star (NormedSpace.exp (t • X)) * (NormedSpace.exp (t • X) * NormedSpace.exp (-(t • X))) := by
          rw [exp_mul_exp_neg', mul_one]
      _ = NormedSpace.exp ((-t) • X) := by rw [← mul_assoc, hu, one_mul, neg_smul]
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ 0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0
  have h1' : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-X))) (NormedSpace.exp ((0:ℝ) • Xᴴ) * Xᴴ) 0 :=
    h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (congrFun heq t).symm)
  have := h1'.unique h2
  simpa using this

lemma exp_unitary_of_skew' (X : Matrix (Fin m) (Fin m) ℂ) (hX : Xᴴ = -X) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ unitaryGroup (Fin m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, hX]
  simp only [star_trivial, smul_neg]
  exact exp_mul_exp_neg' _

end matrix

/-! ## The Lie algebra su(2) -/

def su2Lie : Submodule ℝ M2 where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [conjTranspose_add, ha, hb, neg_add], by rw [trace_add, ha', hb', add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro r X ⟨hX, hX'⟩
    exact ⟨by rw [conjTranspose_smul, hX]; simp, by rw [trace_smul, hX', smul_zero]⟩

lemma mem_su2Lie (X : M2) : X ∈ su2Lie ↔ Xᴴ = -X ∧ X.trace = 0 := Iff.rfl

/-! ## det (exp X) = 1 on su(2) -/

def J : M2 := !![0, 1; -1, 0]
def Jinv : M2 := !![0, -1; 1, 0]

lemma Jinv_mul_J : Jinv * J = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Jinv, Matrix.mul_apply, Fin.sum_univ_two]

lemma J_isUnit : IsUnit J := by
  have h : J * Jinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Jinv, Matrix.mul_apply, Fin.sum_univ_two]
  exact isUnit_iff_exists.mpr ⟨Jinv, h, Jinv_mul_J⟩

lemma J_inv : J⁻¹ = Jinv := Matrix.inv_eq_left_inv Jinv_mul_J

/-- The quaternionic structure: `J X̄ J⁻¹ = X` on su(2). -/
lemma J_conj (A : M2) (hA : A ∈ su2Lie) : J * (Aᴴ)ᵀ * J⁻¹ = A := by
  obtain ⟨hs, ht⟩ := hA
  have e : ∀ i j, star (A j i) = -A i j := fun i j => by
    have := congrFun (congrFun hs i) j; simpa using this
  rw [trace_fin_two] at ht
  rw [J_inv]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [J, Jinv, e] <;>
    first | ring1 | linear_combination ht | linear_combination -ht

lemma det_exp_star (A : M2) (hA : A ∈ su2Lie) :
    star (NormedSpace.exp A).det = (NormedSpace.exp A).det := by
  have h := congrArg (fun M : M2 => (NormedSpace.exp M).det) (J_conj A hA)
  rw [Matrix.exp_conj _ _ J_isUnit, det_conj J_isUnit, Matrix.exp_transpose, Matrix.exp_conjTranspose,
    det_transpose, det_conjTranspose] at h
  exact h

lemma det_sq_of_unitary (U : M2) (hU : U ∈ unitaryGroup (Fin 2) ℂ) : star U.det * U.det = 1 := by
  rw [mem_unitaryGroup_iff'] at hU
  rw [← det_conjTranspose, ← det_mul, ← star_eq_conjTranspose, hU, det_one]

lemma det_exp_pm (A : M2) (hA : A ∈ su2Lie) :
    (NormedSpace.exp A).det = 1 ∨ (NormedSpace.exp A).det = -1 := by
  have h1 := det_sq_of_unitary _ (by simpa using exp_unitary_of_skew' A hA.1 1)
  rw [det_exp_star A hA] at h1
  exact mul_self_eq_one_iff.mp h1

lemma det_exp_one (X : M2) (hX : X ∈ su2Lie) (t : ℝ) : (NormedSpace.exp (t • X)).det = 1 := by
  have hX2 : (t / 2) • X ∈ su2Lie := su2Lie.smul_mem _ hX
  have e : t • X = (t / 2) • X + (t / 2) • X := by rw [← add_smul]; congr 1; ring
  rw [e, Matrix.exp_add_of_commute _ _ (Commute.refl _), det_mul]
  rcases det_exp_pm _ hX2 with h | h <;> rw [h] <;> norm_num

/-! ## The converse: trace zero from `det (exp (t X)) = ±1` -/

lemma exp_scalar (z : ℂ) : NormedSpace.exp (z • (1 : M2)) = Complex.exp z • (1 : M2) := by
  rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
  congr 1
  funext i
  simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

lemma trace_zero_of (X : M2) (hs : Xᴴ = -X)
    (h : ∀ t : ℝ, (NormedSpace.exp (t • X)).det = 1 ∨ (NormedSpace.exp (t • X)).det = -1) : X.trace = 0 := by
  set c := X.trace with hc
  have hstar : star c = -c := by
    rw [hc, ← trace_conjTranspose, hs, trace_neg]
  have hre : c.re = 0 := by
    have := congrArg Complex.re hstar
    simp at this; linarith
  set Y : M2 := X - (c / 2) • (1 : M2) with hY
  have hYs : Y ∈ su2Lie := by
    refine ⟨?_, ?_⟩
    · rw [hY, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hs, star_div₀, hstar]
      simp only [star_ofNat]
      rw [neg_div, neg_smul]; abel
    · rw [hY, trace_sub, trace_smul, trace_one]
      simp; ring
  have hdet : ∀ t : ℝ, (NormedSpace.exp (t • X)).det = Complex.exp (t * c) := by
    intro t
    have e : t • X = t • Y + ((t : ℂ) * c / 2) • (1 : M2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hY, Complex.real_smul] <;> ring
    rw [e, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), exp_scalar, det_mul,
      det_exp_one Y hYs, det_smul, det_one]
    simp only [Fintype.card_fin, one_mul, mul_one]
    rw [sq, ← Complex.exp_add]
    congr 1; ring
  have him : ∀ t : ℝ, Real.sin (t * c.im) = 0 := by
    intro t
    have := h t
    rw [hdet t] at this
    have h2 : (Complex.exp (t * c)).im = 0 := by rcases this with h' | h' <;> rw [h'] <;> simp
    rw [Complex.exp_im] at h2
    simpa [hre, Real.exp_ne_zero] using h2
  have hcim : c.im = 0 := by
    by_contra hne
    have := him (Real.pi / 2 / c.im)
    rw [div_mul_cancel₀ _ hne, Real.sin_pi_div_two] at this
    exact one_ne_zero this
  exact Complex.ext hre hcim

/-! ## The two image subgroups and the `generates` field -/

lemma det_inv_mul (a : U2) : ((a⁻¹ : U2) : M2).det * (a : M2).det = 1 := by
  rw [← det_mul]
  show ((a⁻¹ * a : U2) : M2).det = 1
  rw [inv_mul_cancel]
  simp

lemma cont_det : Continuous (fun u : U2 => (u : M2).det) := continuous_subtype_val.matrix_det

/-- SU(2) inside U(2). -/
def suSub : Subgroup U2 where
  carrier := {u | (u : M2).det = 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    show ((a : M2) * (b : M2)).det = 1
    rw [det_mul, ha, hb, mul_one]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    have := det_inv_mul a
    rwa [ha, mul_one] at this

/-- `{u ∈ U(2) : det u = 1 ∨ det u = -1}`. -/
def pmSub : Subgroup U2 where
  carrier := {u | (u : M2).det = 1 ∨ (u : M2).det = -1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    show ((a : M2) * (b : M2)).det = 1 ∨ ((a : M2) * (b : M2)).det = -1
    rw [det_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> norm_num
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    have := det_inv_mul a
    rcases ha with ha | ha <;> rw [ha] at this
    · left; rwa [mul_one] at this
    · right; linear_combination -this

lemma generates_of (G : Subgroup U2) (hsub : ∀ u : U2, (u : M2).det = 1 → u ∈ G)
    (hsup : ∀ u ∈ G, (u : M2).det = 1 ∨ (u : M2).det = -1) (X : M2) :
    X ∈ su2Lie ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Set.range (fun u : G ↦ ((u : U2) : M2)) := by
  constructor
  · intro hX t
    exact ⟨⟨⟨_, exp_unitary_of_skew' X hX.1 t⟩, hsub _ (det_exp_one X hX t)⟩, rfl⟩
  · intro h
    have hu : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ unitaryGroup (Fin 2) ℂ := fun t => by
      obtain ⟨u, hu⟩ := h t
      rw [← hu]
      exact (u : U2).2
    have hs := skew_of_exp' X hu
    refine ⟨hs, trace_zero_of X hs fun t => ?_⟩
    obtain ⟨u, hu⟩ := h t
    rw [← hu]
    exact hsup _ u.2

/-- SU(2) as a `GaugeGroup`. -/
def su2Group : GaugeGroup where
  n := 1
  image := suSub
  imageClosed := isClosed_eq cont_det continuous_const
  lieAlgebra := su2Lie
  generates := generates_of suSub (fun _ h => h) (fun _ h => Or.inl h)

/-- The two-component group `{u ∈ U(2) : det u = ±1}` as a `GaugeGroup` (Lie algebra su(2)). -/
def pmGroup : GaugeGroup where
  n := 1
  image := pmSub
  imageClosed := (isClosed_eq cont_det continuous_const).union (isClosed_eq cont_det continuous_const)
  lieAlgebra := su2Lie
  generates := generates_of pmSub (fun _ h => Or.inl h) (fun _ h => h)

/-! ## su(2) is simple -/

def e1 : M2 := !![Complex.I, 0; 0, -Complex.I]
def e2 : M2 := !![0, 1; -1, 0]
def e3 : M2 := !![0, Complex.I; Complex.I, 0]
def br (A B : M2) : M2 := A * B - B * A
def comb (a b c : ℝ) : M2 := a • e1 + b • e2 + c • e3

lemma e1_mem : e1 ∈ su2Lie := by
  refine ⟨?_, by simp [e1, trace_fin_two]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1]

lemma e2_mem : e2 ∈ su2Lie := by
  refine ⟨?_, by simp [e2, trace_fin_two]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2]

lemma e3_mem : e3 ∈ su2Lie := by
  refine ⟨?_, by simp [e3, trace_fin_two]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [e3]

lemma br12 : br e1 e2 = (2 : ℝ) • e3 := by
  ext i j; simp only [br, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, Complex.ext_iff] <;> norm_num
lemma br21 : br e2 e1 = (-2 : ℝ) • e3 := by
  ext i j; simp only [br, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, Complex.ext_iff] <;> norm_num
lemma br31 : br e3 e1 = (2 : ℝ) • e2 := by
  ext i j; simp only [br, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, Complex.ext_iff] <;> norm_num
lemma br32 : br e3 e2 = (-2 : ℝ) • e1 := by
  ext i j; simp only [br, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, Complex.ext_iff] <;> norm_num
lemma br13 : br e1 e3 = (-2 : ℝ) • e2 := by
  ext i j; simp only [br, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, Complex.ext_iff] <;> norm_num

lemma proj1 (a b c : ℝ) : comb a b c + (1 / 4 : ℝ) • br e1 (br e1 (comb a b c)) = a • e1 := by
  ext i j; simp only [br, comb, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, Complex.ext_iff] <;> ring_nf <;> simp
lemma proj2 (a b c : ℝ) : comb a b c + (1 / 4 : ℝ) • br e2 (br e2 (comb a b c)) = b • e2 := by
  ext i j; simp only [br, comb, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, Complex.ext_iff] <;> ring_nf
lemma proj3 (a b c : ℝ) : comb a b c + (1 / 4 : ℝ) • br e3 (br e3 (comb a b c)) = c • e3 := by
  ext i j; simp only [br, comb, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, Complex.ext_iff] <;> ring_nf

lemma decomp (X : M2) (hX : X ∈ su2Lie) : X = comb (X 0 0).im (X 0 1).re (X 0 1).im := by
  obtain ⟨hs, ht⟩ := hX
  have e : ∀ i j, star (X j i) = -X i j := fun i j => by
    have := congrFun (congrFun hs i) j; simpa using this
  rw [trace_fin_two] at ht
  have h00 := e 0 0
  have h10 := e 1 0
  rw [Complex.ext_iff] at h00 h10 ht
  simp at h00 h10 ht
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [comb, e1, e2, e3] <;> linarith

lemma comb_mem (I : Submodule ℝ M2) (h1 : e1 ∈ I) (h2 : e2 ∈ I) (h3 : e3 ∈ I) (a b c : ℝ) : comb a b c ∈ I :=
  I.add_mem (I.add_mem (I.smul_mem _ h1) (I.smul_mem _ h2)) (I.smul_mem _ h3)

theorem su2_simple : (∃ X ∈ su2Lie, ∃ Y ∈ su2Lie, X * Y - Y * X ≠ 0) ∧
    ∀ ideal : Submodule ℝ M2, ideal ≤ su2Lie →
      (∀ X ∈ su2Lie, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) → ideal = ⊥ ∨ ideal = su2Lie := by
  refine ⟨⟨e1, e1_mem, e2, e2_mem, ?_⟩, ?_⟩
  · intro h
    have h' : br e1 e2 = 0 := h
    rw [br12] at h'
    have := congrFun (congrFun h' 0) 1
    simp [e3] at this
  intro I hle hbr
  have hb : ∀ X ∈ su2Lie, ∀ Y ∈ I, br X Y ∈ I := hbr
  by_cases h0 : ∀ Y ∈ I, Y = 0
  · left; exact (Submodule.eq_bot_iff I).mpr h0
  simp only [not_forall] at h0
  obtain ⟨Y, hY, hY0⟩ := h0
  right
  have key : ∀ E ∈ su2Lie, Y + (1 / 4 : ℝ) • br E (br E Y) ∈ I := fun E hE =>
    I.add_mem hY (I.smul_mem _ (hb E hE _ (hb E hE Y hY)))
  have hd := decomp Y (hle hY)
  set a := (Y 0 0).im
  set b := (Y 0 1).re
  set c := (Y 0 1).im
  have k1 := key e1 e1_mem
  have k2 := key e2 e2_mem
  have k3 := key e3 e3_mem
  rw [hd, proj1] at k1
  rw [hd, proj2] at k2
  rw [hd, proj3] at k3
  have from1 : e1 ∈ I → e1 ∈ I ∧ e2 ∈ I ∧ e3 ∈ I := fun h1 => by
    have h3 : e3 ∈ I := by
      have := I.smul_mem (-1 / 2 : ℝ) (hb e2 e2_mem e1 h1)
      rw [br21, smul_smul] at this; norm_num at this; exact this
    have h2 : e2 ∈ I := by
      have := I.smul_mem (1 / 2 : ℝ) (hb e3 e3_mem e1 h1)
      rw [br31, smul_smul] at this; norm_num at this; exact this
    exact ⟨h1, h2, h3⟩
  have hall : e1 ∈ I ∧ e2 ∈ I ∧ e3 ∈ I := by
    by_cases ha : a = 0
    · by_cases hb' : b = 0
      · by_cases hc : c = 0
        · exfalso; apply hY0; rw [hd, ha, hb', hc]; simp [comb]
        · have h3 : e3 ∈ I := by
            have := I.smul_mem c⁻¹ k3; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
          have h2 : e2 ∈ I := by
            have := I.smul_mem (-1 / 2 : ℝ) (hb e1 e1_mem e3 h3)
            rw [br13, smul_smul] at this; norm_num at this; exact this
          have h1 : e1 ∈ I := by
            have := I.smul_mem (-1 / 2 : ℝ) (hb e3 e3_mem e2 h2)
            rw [br32, smul_smul] at this; norm_num at this; exact this
          exact from1 h1
      · have h2 : e2 ∈ I := by
          have := I.smul_mem b⁻¹ k2; rwa [smul_smul, inv_mul_cancel₀ hb', one_smul] at this
        have h1 : e1 ∈ I := by
          have := I.smul_mem (-1 / 2 : ℝ) (hb e3 e3_mem e2 h2)
          rw [br32, smul_smul] at this; norm_num at this; exact this
        exact from1 h1
    · have h1 : e1 ∈ I := by
        have := I.smul_mem a⁻¹ k1; rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
      exact from1 h1
  refine le_antisymm hle fun X hX => ?_
  rw [decomp X hX]
  exact comb_mem I hall.1 hall.2.1 hall.2.2 _ _ _

/-! ## SU(2) is connected -/

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def φ (v : E4) : M2 :=
  !![(v 0 : ℂ) + (v 1 : ℂ) * Complex.I, -(v 2 : ℂ) + (v 3 : ℂ) * Complex.I;
     (v 2 : ℂ) + (v 3 : ℂ) * Complex.I, (v 0 : ℂ) - (v 1 : ℂ) * Complex.I]

lemma φ_cont : Continuous φ := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [φ] <;> fun_prop

lemma sphere_sum (v : E4) (hv : v ∈ Metric.sphere (0 : E4) 1) : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv
  simpa [Fin.sum_univ_four, sq_abs, add_assoc] using hv

lemma φ_unitary (v : E4) (hv : v ∈ Metric.sphere (0 : E4) 1) : φ v ∈ unitaryGroup (Fin 2) ℂ := by
  have hs := sphere_sum v hv
  rw [mem_unitaryGroup_iff']
  ext i j; simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [φ, Complex.ext_iff] <;>
    first | ring1 | linear_combination hs | (constructor <;> first | ring1 | linear_combination hs)

lemma φ_det (v : E4) (hv : v ∈ Metric.sphere (0 : E4) 1) : (φ v).det = 1 := by
  have hs := sphere_sum v hv
  rw [det_fin_two]
  simp [φ, Complex.ext_iff]
  constructor <;> first | ring1 | linear_combination hs

def ψ (v : Metric.sphere (0 : E4) 1) : U2 := ⟨φ v.1, φ_unitary v.1 v.2⟩

lemma ψ_cont : Continuous ψ := (φ_cont.comp continuous_subtype_val).subtype_mk _

lemma rank_E4 : 1 < Module.rank ℝ E4 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

lemma range_ψ (u : U2) (hu : (u : M2).det = 1) : u ∈ Set.range ψ := by
  have hU := u.2
  rw [mem_unitaryGroup_iff'] at hU
  have hinv : (u : M2)⁻¹ = star (u : M2) := Matrix.inv_eq_left_inv hU
  rw [Matrix.inv_def, hu, Ring.inverse_one, one_smul, adjugate_fin_two] at hinv
  have h00 := congrFun (congrFun hinv 0) 0
  have h01 := congrFun (congrFun hinv 0) 1
  have hn := congrFun (congrFun hU 0) 0
  simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 hn
  let v : E4 := WithLp.toLp 2 ![((u : M2) 0 0).re, ((u : M2) 0 0).im, ((u : M2) 1 0).re, ((u : M2) 1 0).im]
  have hv : v ∈ Metric.sphere (0 : E4) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    rw [Complex.ext_iff] at hn
    simp [v, Fin.sum_univ_four, sq_abs] at hn ⊢
    linear_combination hn.1
  refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
  show φ v = (u : M2)
  rw [Complex.ext_iff] at h00 h01
  simp at h00 h01
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [φ, v] <;> linarith

theorem connected_of_su (G : Subgroup U2) (hG : ∀ u : U2, u ∈ G ↔ (u : M2).det = 1) : ConnectedSpace G := by
  haveI : ConnectedSpace (Metric.sphere (0 : E4) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere rank_E4 0 zero_le_one)
  have hconn : IsConnected (Set.range ψ) := isConnected_range ψ_cont
  have hset : Set.range ψ = (G : Set U2) := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact (hG _).mpr (φ_det v.1 v.2)
    · intro hu
      exact range_ψ u ((hG u).mp hu)
  rw [hset] at hconn
  exact isConnected_iff_connectedSpace.mp hconn

/-! ## The `det = ±1` group is not connected -/

def dm : U2 := ⟨!![-1, 0; 0, 1], by
  rw [mem_unitaryGroup_iff']
  ext i j; simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp⟩

lemma dm_det : (dm : M2).det = -1 := by simp [dm, det_fin_two]

lemma pm_not_connected : ¬ ConnectedSpace pmSub := by
  intro hc
  let s : Set pmSub := {u | ((u : U2) : M2).det = 1}
  have hcont : Continuous (fun u : pmSub => ((u : U2) : M2).det) := cont_det.comp continuous_subtype_val
  have hclosed : IsClosed s := isClosed_eq hcont continuous_const
  have hopen : IsOpen s := by
    have : s = {u : pmSub | ((u : U2) : M2).det ≠ -1} := by
      ext u
      simp only [s, Set.mem_setOf_eq]
      rcases u.2 with h | h <;> rw [h] <;> norm_num
    rw [this]
    exact isOpen_ne_fun hcont continuous_const
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h | h
  · have h1 : (1 : pmSub) ∈ s := by simp [s]
    rw [h] at h1
    exact h1
  · have hdm : (⟨dm, Or.inr dm_det⟩ : pmSub) ∈ s := by rw [h]; trivial
    have : ((dm : U2) : M2).det = 1 := hdm
    rw [dm_det] at this
    norm_num at this

/-! ## The three controls -/

theorem su2Connected : SU2Connected := by
  intro g hg
  obtain ⟨n, image, _, _, _⟩ := g
  obtain ⟨hn, hmem⟩ := hg
  simp only at hn hmem
  obtain rfl : n = 1 := by omega
  exact connected_of_su image hmem

theorem hypothesesSatisfiable : HypothesesSatisfiable :=
  ⟨su2Group, su2_simple, connected_of_su suSub fun _ => Iff.rfl⟩

theorem connectednessRestricts : ConnectednessRestricts :=
  ⟨pmGroup, su2_simple, pm_not_connected⟩

example : SU2Connected := su2Connected
example : HypothesesSatisfiable := hypothesesSatisfiable
example : ConnectednessRestricts := connectednessRestricts

end YangMills.Controls.ConnectedGroups
