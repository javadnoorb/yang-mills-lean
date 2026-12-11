-- YangMillsTarget snapshot of `lattice/Gns.lean` (working repository); text identical to the source except this line and the import lines.
import Transfer

/-! # The infinite-volume transfer operator by the GNS construction

`Transfer.lean` proves a spectral gap for EVERY `TransferLimit g haar β H` (`transfer_gap_of_limit`) and
constructs none. This file constructs one from the EXISTENCE of the limits of the reflection-positivity forms
of local observables on the periodic lattices of side `2m`, `m → ∞` (`FormsConverge`), for every real `β` and
every inversion-invariant single-link probability measure.

## Proved (no `sorry`; axioms: `propext`, `Classical.choice`, `Quot.sound`)

* `gnsTransferLimit h : TransferLimit g haar β (GnsH h)` for `h : FormsConverge g haar β`; the Hilbert space
  `GnsH h` is the completion of the space `PreH` of functions of slab-supported local observables with the
  semi-inner product `⟨f, f'⟩ = lim_m E_{2m}[conj (f ∘ θ) f']`; `T` is the extension of the time translation
  by one step, `‖T‖ ≤ 1` (`transferOp_norm_le`) by the iterated Cauchy–Schwarz bound
  (`norm_apply_le_of_bounded`).
* `transferLimit_of_forms`, `spectral_gap_of_forms`: the statements asked for.
* `formsConverge_of_expectations`: `FormsConverge` follows from the convergence of the EXPECTATIONS of local
  observables (`ExpectationsConverge`), because `conj (A ∘ θ) · B` is again a local observable.
* `expectationsConverge_zero`, `formsConverge_zero`, `transferLimit_zero`: at `β = 0` the expectations are
  eventually constant in `m`, so a `TransferLimit g haar 0 H` EXISTS: `transfer_gap_of_limit` is not vacuous
  at `β = 0`.

## Not proved

`FormsConverge g haar β` for `β ≠ 0` (the infinite-volume limit). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Strong
open Function Filter Set MeasureTheory TopologicalSpace YangMills.Controls
open scoped Topology BigOperators Classical ComplexConjugate

/-! ## 1. Fields on `ℤ⁴`: time translation, restriction to the periodic lattices -/

section Shift
variable {g : GaugeGroup}

/-- A field on `ℤ⁴`. -/
abbrev ZConf (g : GaugeGroup) := ZLink → g.image

/-- The observable of the periodic lattice of side `l` defined by a function of the fields on `ℤ⁴`
(`A.onTorus l = torus A.fn l`). -/
def torus (f : ZConf g → ℂ) (l : ℕ+) : Configuration g l → ℂ := fun U => f (unroll U)

theorem torus_measurable {f : ZConf g → ℂ} (hf : Measurable f) (l : ℕ+) : Measurable (torus f l) :=
  hf.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

/-- Translation of a link of `ℤ⁴` by `k` units in the time direction. -/
def zshiftLink (k : ℕ) (e : ZLink) : ZLink := (e.1 + Pi.single 3 (k : ℤ), e.2)

/-- Time translation of a field on `ℤ⁴`. -/
def zshift (k : ℕ) (W : ZConf g) : ZConf g := fun e => W (zshiftLink k e)

theorem zshift_measurable (k : ℕ) : Measurable (zshift k : ZConf g → ZConf g) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem zshift_zero (W : ZConf g) : zshift 0 W = W := by
  funext e; simp [zshift, zshiftLink]

theorem zshift_zshift (j k : ℕ) (W : ZConf g) : zshift j (zshift k W) = zshift (j + k) W := by
  funext e
  simp only [zshift, zshiftLink, Nat.cast_add, Pi.single_add, add_assoc]

theorem projLink_zshiftLink (l : ℕ+) (k : ℕ) (e : ZLink) :
    projLink l (zshiftLink k e) = shiftLink k (projLink l e) := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 3
  · subst h; simp [projLink, zshiftLink, shiftLink]
  · simp [projLink, zshiftLink, shiftLink, Pi.single_eq_of_ne h]

theorem unroll_timeShift {l : ℕ+} (k : ℕ) (U : Configuration g l) :
    unroll (timeShift k U) = zshift k (unroll U) := by
  funext e
  simp only [unroll, timeShift, zshift, projLink_zshiftLink]

theorem torus_comp_zshift (f : ZConf g → ℂ) (k : ℕ) (l : ℕ+) :
    torus (f ∘ zshift k) l = torus f l ∘ timeShift k := by
  funext U
  simp only [torus, Function.comp, unroll_timeShift]

end Shift

/-! ## 2. The algebra of local observables that is needed -/

namespace LocalObs
variable {g : GaugeGroup}

theorem InSlab.mono {A : LocalObs g} {s t : ℕ} (h : A.InSlab s) (hst : s ≤ t) : A.InSlab t :=
  fun e he => ⟨(h e he).1, (h e he).2.trans (by exact_mod_cast hst)⟩

theorem bound_nonneg (A : LocalObs g) : 0 ≤ A.bound := (norm_nonneg _).trans (A.le_bound fun _ => 1)

/-- The observable `0`. -/
def zero (g : GaugeGroup) : LocalObs g :=
  ⟨∅, fun _ => 0, measurable_const, fun _ _ _ => rfl, 0, fun _ => by simp⟩

/-- The sum of two local observables. -/
def add (A B : LocalObs g) : LocalObs g where
  supp := A.supp ∪ B.supp
  fn := fun W => A.fn W + B.fn W
  measurable := A.measurable.add B.measurable
  dependsOn := fun U V h => by
    have h1 : A.fn U = A.fn V := A.dependsOn fun e he => h e (by rw [Finset.coe_union]; exact Or.inl he)
    have h2 : B.fn U = B.fn V := B.dependsOn fun e he => h e (by rw [Finset.coe_union]; exact Or.inr he)
    simp only [h1, h2]
  bound := A.bound + B.bound
  le_bound := fun U => (norm_add_le _ _).trans (add_le_add (A.le_bound U) (B.le_bound U))

/-- A scalar multiple of a local observable. -/
def smul (c : ℂ) (A : LocalObs g) : LocalObs g where
  supp := A.supp
  fn := fun W => c * A.fn W
  measurable := A.measurable.const_mul c
  dependsOn := fun U V h => by simp only [A.dependsOn h]
  bound := ‖c‖ * A.bound
  le_bound := fun U => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (A.le_bound U) (norm_nonneg _)

/-- The local observable moved `k` units forward in time. -/
def shift (k : ℕ) (A : LocalObs g) : LocalObs g where
  supp := A.supp.image (zshiftLink k)
  fn := A.fn ∘ zshift k
  measurable := A.measurable.comp (zshift_measurable k)
  dependsOn := fun U V h => A.dependsOn fun e he =>
    h (zshiftLink k e) (by exact_mod_cast Finset.mem_image_of_mem _ he)
  bound := A.bound
  le_bound := fun U => A.le_bound _

theorem zero_inSlab (g : GaugeGroup) (s : ℕ) : (zero g).InSlab s := fun e he => by simp [zero] at he

theorem add_inSlab {A B : LocalObs g} {s t : ℕ} (hA : A.InSlab s) (hB : B.InSlab t) :
    (A.add B).InSlab (max s t) := by
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact hA.mono (le_max_left _ _) e h
  · exact hB.mono (le_max_right _ _) e h

theorem smul_inSlab (c : ℂ) {A : LocalObs g} {s : ℕ} (hA : A.InSlab s) : (smul c A).InSlab s :=
  fun e he => hA e he

theorem shift_inSlab (k : ℕ) {A : LocalObs g} {s : ℕ} (hA : A.InSlab s) : (shift k A).InSlab (s + k) := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
  obtain ⟨h0, h1⟩ := hA e he
  refine ⟨?_, ?_⟩
  · change 0 ≤ e.1 3 + (Pi.single (3 : Axis) (k : ℤ) : Axis → ℤ) 3
    rw [Pi.single_eq_same]; omega
  · change e.1 3 + (Pi.single (3 : Axis) (k : ℤ) : Axis → ℤ) 3 + (if e.2 = 3 then 1 else 0) ≤
      ((s + k : ℕ) : ℤ)
    rw [Pi.single_eq_same]; push_cast; linarith

/-- On the lattice of side `2m`, `m > s`, an observable of the slab `0 ≤ time ≤ s` is an observable of the
positive half. -/
theorem dependsOn_posLinks (A : LocalObs g) (s : ℕ) (hs : A.InSlab s) (m : ℕ+) (hm : s < m.val) :
    DependsOn (A.onTorus (2 * m)) (posLinks (2 * m) m.val) := by
  intro U V h
  refine A.onTorus_dependsOn (2 * m) fun e he => h e ?_
  have hl : ((2 * m : ℕ+)).val = 2 * m.val := rfl
  have hslab := A.onTorus_inSlab (2 * m) s hs (by rw [hl]; omega)
  have he' : e ∈ A.supp.image (projLink (2 * m)) := by exact_mod_cast he
  have h1 := hslab e he' e.1 (by simp [linkSites])
  simp only [posLinks, mem_setOf_eq]
  split_ifs <;> omega

end LocalObs

/-! ## 3. The functions of slab-supported local observables, and the forms -/

section Forms
variable {g : GaugeGroup}

/-- `f` is the function of a local observable supported in a slab `0 ≤ time ≤ s`. -/
def IsSlabFn (f : ZConf g → ℂ) : Prop := ∃ A : LocalObs g, (∃ s, A.InSlab s) ∧ A.fn = f

theorem IsSlabFn.zero : IsSlabFn (0 : ZConf g → ℂ) :=
  ⟨LocalObs.zero g, ⟨0, LocalObs.zero_inSlab g 0⟩, rfl⟩

theorem IsSlabFn.one : IsSlabFn (fun _ : ZConf g => (1 : ℂ)) :=
  ⟨LocalObs.one g, ⟨0, LocalObs.one_inSlab g 0⟩, rfl⟩

theorem IsSlabFn.add {f f' : ZConf g → ℂ} (hf : IsSlabFn f) (hf' : IsSlabFn f') : IsSlabFn (f + f') := by
  obtain ⟨A, ⟨s, hs⟩, rfl⟩ := hf
  obtain ⟨B, ⟨t, ht⟩, rfl⟩ := hf'
  exact ⟨A.add B, ⟨max s t, LocalObs.add_inSlab hs ht⟩, rfl⟩

theorem IsSlabFn.smul {f : ZConf g → ℂ} (hf : IsSlabFn f) (c : ℂ) : IsSlabFn (c • f) := by
  obtain ⟨A, ⟨s, hs⟩, rfl⟩ := hf
  exact ⟨LocalObs.smul c A, ⟨s, LocalObs.smul_inSlab c hs⟩, rfl⟩

theorem IsSlabFn.shift {f : ZConf g → ℂ} (hf : IsSlabFn f) (k : ℕ) : IsSlabFn (f ∘ zshift k) := by
  obtain ⟨A, ⟨s, hs⟩, rfl⟩ := hf
  exact ⟨LocalObs.shift k A, ⟨s + k, LocalObs.shift_inSlab k hs⟩, rfl⟩

theorem IsSlabFn.measurable {f : ZConf g → ℂ} (hf : IsSlabFn f) : Measurable f := by
  obtain ⟨A, -, rfl⟩ := hf
  exact A.measurable

/-- The complex vector space of the functions of slab-supported local observables. -/
def slabFns (g : GaugeGroup) : Submodule ℂ (ZConf g → ℂ) where
  carrier := {f | IsSlabFn f}
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := IsSlabFn.zero
  smul_mem' := fun c _ hf => hf.smul c

/-- The reflection-positivity form of two functions of the fields on `ℤ⁴`, on the lattice of side `2m`. -/
def seqForm (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (f f' : ZConf g → ℂ) (m : ℕ+) : ℂ :=
  rpForm g (2 * m) β haar (torus f (2 * m)) (torus f' (2 * m))

/-- The limit of the forms as `m → ∞` (a junk value if they do not converge). -/
def limForm (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (f f' : ZConf g → ℂ) : ℂ :=
  limUnder atTop (seqForm g haar β f f')

/-- **The hypothesis: the infinite-volume limits of the reflection-positivity forms exist.** For local
observables `A`, `B` supported in a slab `0 ≤ time ≤ s`, the forms `E_{2m}[conj (A ∘ θ) · B]` on the periodic
lattices of side `2m` converge as `m → ∞`. (No time translation: the translate of a slab observable is a slab
observable.) -/
def FormsConverge (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) : Prop :=
  ∀ (A B : LocalObs g) (s : ℕ), A.InSlab s → B.InSlab s → ∃ z : ℂ,
    Tendsto (fun m : ℕ+ => rpForm g (2 * m) β haar (A.onTorus (2 * m)) (B.onTorus (2 * m))) atTop (𝓝 z)

variable {haar : Measure g.image} [IsProbabilityMeasure haar] {β : ℝ}

theorem IsSlabFn.tendsto {f f' : ZConf g → ℂ} (hf : IsSlabFn f) (h : FormsConverge g haar β)
    (hf' : IsSlabFn f') : Tendsto (seqForm g haar β f f') atTop (𝓝 (limForm g haar β f f')) := by
  obtain ⟨A, ⟨s, hs⟩, rfl⟩ := hf
  obtain ⟨B, ⟨t, ht⟩, rfl⟩ := hf'
  exact tendsto_nhds_limUnder
    (h A B (max s t) (hs.mono (le_max_left _ _)) (ht.mono (le_max_right _ _)))

theorem rp_integrable (A B : LocalObs g) (l : ℕ+) :
    Integrable (fun U : Configuration g l => conj (torus A.fn l (reflect U)) * torus B.fn l U)
      (wilsonLaw g l β haar) := by
  haveI := wilsonLaw_prob g l β haar
  have mconj : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  refine integrable_bdd _ _ ((mconj.comp ((A.onTorus_measurable l).comp (reflect_measurable g l))).mul
    (B.onTorus_measurable l)) (A.bound * B.bound) fun U => ?_
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (A.le_bound _) (B.le_bound _) (norm_nonneg _) A.bound_nonneg

theorem seqForm_add_left {f f'' f' : ZConf g → ℂ} (hf : IsSlabFn f) (hf'' : IsSlabFn f'')
    (hf' : IsSlabFn f') (m : ℕ+) :
    seqForm g haar β (f + f'') f' m = seqForm g haar β f f' m + seqForm g haar β f'' f' m := by
  obtain ⟨A, -, rfl⟩ := hf
  obtain ⟨B, -, rfl⟩ := hf''
  obtain ⟨C, -, rfl⟩ := hf'
  refine Eq.trans ?_ (integral_add (rp_integrable A C (2 * m)) (rp_integrable B C (2 * m)))
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [torus, Pi.add_apply, map_add]
  ring

omit [IsProbabilityMeasure haar] in
theorem seqForm_smul_left (c : ℂ) (f f' : ZConf g → ℂ) (m : ℕ+) :
    seqForm g haar β (c • f) f' m = conj c * seqForm g haar β f f' m := by
  unfold seqForm rpForm
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [torus, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem seqForm_norm_le (f f' : ZConf g → ℂ) (a b : ℝ) (ha : 0 ≤ a) (bf : ∀ W, ‖f W‖ ≤ a)
    (bf' : ∀ W, ‖f' W‖ ≤ b) (m : ℕ+) : ‖seqForm g haar β f f' m‖ ≤ a * b := by
  haveI := wilsonLaw_prob g (2 * m) β haar
  have := norm_integral_le_of_norm_le_const (μ := wilsonLaw g (2 * m) β haar)
    (f := fun U => conj (torus f (2 * m) (reflect U)) * torus f' (2 * m) U) (C := a * b)
    (Eventually.of_forall fun U => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (bf _) (bf' _) (norm_nonneg _) ha)
  unfold seqForm rpForm
  simpa using this

theorem seqForm_shift_symm {f f' : ZConf g → ℂ} (hf : Measurable f) (hf' : Measurable f') (k : ℕ)
    (m : ℕ+) : seqForm g haar β f (f' ∘ zshift k) m = seqForm g haar β (f ∘ zshift k) f' m := by
  unfold seqForm
  rw [torus_comp_zshift, torus_comp_zshift]
  exact rpForm_timeShift_symm g haar β k _ _ (torus_measurable hf _) (torus_measurable hf' _)

variable [haar.IsInvInvariant]

theorem seqForm_conj {f f' : ZConf g → ℂ} (hf : IsSlabFn f) (hf' : IsSlabFn f') :
    ∀ᶠ m : ℕ+ in atTop, seqForm g haar β f' f m = conj (seqForm g haar β f f' m) := by
  obtain ⟨A, ⟨s, hs⟩, rfl⟩ := hf
  obtain ⟨B, ⟨t, ht⟩, rfl⟩ := hf'
  filter_upwards [eventually_ge_atTop (⟨s + t + 1, Nat.succ_pos _⟩ : ℕ+)] with m hm
  have hm' : s + t + 1 ≤ m.val := hm
  have hl : ((2 * m : ℕ+)).val = 2 * m.val := rfl
  exact rpForm_conj g haar β hl (A.onTorus (2 * m)) (B.onTorus (2 * m)) (A.onTorus_measurable _)
    (B.onTorus_measurable _) A.bound B.bound (fun U => A.le_bound _) (fun U => B.le_bound _)
    (A.dependsOn_posLinks s hs m (by omega)) (B.dependsOn_posLinks t ht m (by omega))

theorem seqForm_self_nonneg {f : ZConf g → ℂ} (hf : IsSlabFn f) :
    ∀ᶠ m : ℕ+ in atTop, 0 ≤ (seqForm g haar β f f m).re := by
  obtain ⟨A, ⟨s, hs⟩, rfl⟩ := hf
  filter_upwards [eventually_ge_atTop (⟨s + 1, Nat.succ_pos _⟩ : ℕ+)] with m hm
  have hm' : s + 1 ≤ m.val := hm
  have hl : ((2 * m : ℕ+)).val = 2 * m.val := rfl
  obtain ⟨r, hr, e⟩ := reflection_positivity g haar β hl (A.onTorus (2 * m)) (A.onTorus_measurable _)
    A.bound (fun U => A.le_bound _) (A.dependsOn_posLinks s hs m (by omega))
  have e' : seqForm g haar β A.fn A.fn m = (r : ℂ) := e
  rw [e']
  simpa using hr

/-! ### The limiting form is a positive semidefinite Hermitian form -/

theorem limForm_add_left (h : FormsConverge g haar β) {f f'' f' : ZConf g → ℂ} (hf : IsSlabFn f)
    (hf'' : IsSlabFn f'') (hf' : IsSlabFn f') :
    limForm g haar β (f + f'') f' = limForm g haar β f f' + limForm g haar β f'' f' := by
  refine tendsto_nhds_unique ((hf.add hf'').tendsto h hf') ?_
  exact ((hf.tendsto h hf').add (hf''.tendsto h hf')).congr fun m =>
    (seqForm_add_left hf hf'' hf' m).symm

theorem limForm_smul_left (h : FormsConverge g haar β) (c : ℂ) {f f' : ZConf g → ℂ} (hf : IsSlabFn f)
    (hf' : IsSlabFn f') : limForm g haar β (c • f) f' = conj c * limForm g haar β f f' := by
  refine tendsto_nhds_unique ((hf.smul c).tendsto h hf') ?_
  exact ((hf.tendsto h hf').const_mul (conj c)).congr fun m => (seqForm_smul_left c f f' m).symm

theorem limForm_conj (h : FormsConverge g haar β) {f f' : ZConf g → ℂ} (hf : IsSlabFn f)
    (hf' : IsSlabFn f') : limForm g haar β f' f = conj (limForm g haar β f f') := by
  have h2 := (Complex.continuous_conj.tendsto _).comp (hf.tendsto h hf')
  refine tendsto_nhds_unique (hf'.tendsto h hf) (h2.congr' ?_)
  filter_upwards [seqForm_conj (haar := haar) (β := β) hf hf'] with m hm using hm.symm

theorem limForm_self_nonneg (h : FormsConverge g haar β) {f : ZConf g → ℂ} (hf : IsSlabFn f) :
    0 ≤ (limForm g haar β f f).re :=
  ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hf.tendsto h hf)) (seqForm_self_nonneg hf)

omit [haar.IsInvInvariant] in
theorem limForm_shift_symm {f f' : ZConf g → ℂ} (hf : Measurable f) (hf' : Measurable f') (k : ℕ) :
    limForm g haar β f (f' ∘ zshift k) = limForm g haar β (f ∘ zshift k) f' := by
  unfold limForm
  congr 1
  funext m
  exact seqForm_shift_symm hf hf' k m

omit [haar.IsInvInvariant] in
theorem limForm_norm_le (h : FormsConverge g haar β) {f f' : ZConf g → ℂ} (hf : IsSlabFn f)
    (hf' : IsSlabFn f') (a b : ℝ) (ha : 0 ≤ a) (bf : ∀ W, ‖f W‖ ≤ a) (bf' : ∀ W, ‖f' W‖ ≤ b) :
    ‖limForm g haar β f f'‖ ≤ a * b :=
  le_of_tendsto (hf.tendsto h hf').norm (Eventually.of_forall (seqForm_norm_le f f' a b ha bf bf'))

end Forms

/-! ## 4. Iterated Cauchy–Schwarz in a space with a semi-inner product -/

section Contraction
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem symm_iterate' (T : E → E) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (k : ℕ) (x y : E) :
    inner ℂ (T^[k] x) y = inner ℂ x (T^[k] y) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hT,
      ← Function.iterate_succ_apply' T, ← Function.iterate_succ_apply T]

/-- A symmetric map with BOUNDED diagonal matrix elements `⟨v, T^k v⟩` at `v` does not increase the
(semi)norm of `v`. No continuity or linearity of `T` is assumed. -/
theorem norm_apply_le_of_bounded (T : E → E) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (v : E) (C : ℝ) (h : ∀ k : ℕ, ‖inner ℂ v (T^[k] v)‖ ≤ C) : ‖T v‖ ≤ ‖v‖ := by
  have hsq : ∀ k : ℕ, ‖T^[k] v‖ ^ 2 ≤ C := by
    intro k
    have e : inner ℂ (T^[k] v) (T^[k] v) = inner ℂ v (T^[2 * k] v) := by
      rw [symm_iterate' T hT, two_mul, Function.iterate_add_apply]
    have := h (2 * k)
    rw [← e, inner_self_eq_norm_sq_to_K] at this
    have h2 : ‖((‖T^[k] v‖ : ℂ)) ^ 2‖ = ‖T^[k] v‖ ^ 2 := by simp
    rw [← h2]; exact this
  have hcs : ∀ k : ℕ, ‖T^[k] v‖ ^ 2 ≤ ‖v‖ * ‖T^[2 * k] v‖ := by
    intro k
    have e : inner ℂ (T^[k] v) (T^[k] v) = inner ℂ v (T^[2 * k] v) := by
      rw [symm_iterate' T hT, two_mul, Function.iterate_add_apply]
    have h1 := norm_inner_le_norm (𝕜 := ℂ) v (T^[2 * k] v)
    rw [← e, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖((‖T^[k] v‖ : ℂ)) ^ 2‖ = ‖T^[k] v‖ ^ 2 := by simp
    rw [← h2]; exact h1
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · have h1 := hcs 1
    rw [← hv, zero_mul] at h1
    simp only [Function.iterate_one] at h1
    have h0 : ‖T v‖ = 0 := by nlinarith [norm_nonneg (T v)]
    rw [h0, ← hv]
  have hvpos : 0 < ‖v‖ ^ 2 := by positivity
  have hind : ∀ n : ℕ, (‖T v‖ ^ 2) ^ (2 ^ n) * ‖v‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (2 ^ n) * ‖T^[2 ^ n] v‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      have h1 := hcs (2 ^ n)
      have h1' : ‖T^[2 ^ n] v‖ ^ 2 ≤ ‖v‖ * ‖T^[2 ^ (n + 1)] v‖ := by
        have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        rw [e2]; exact h1
      have h3 : (‖T^[2 ^ n] v‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖T^[2 ^ (n + 1)] v‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1' 2
      have h4 : ((‖T v‖ ^ 2) ^ (2 ^ n) * ‖v‖ ^ 2) ^ 2 ≤
          ((‖v‖ ^ 2) ^ (2 ^ n) * ‖T^[2 ^ n] v‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      have h5 : ((‖T v‖ ^ 2) ^ (2 ^ (n + 1)) * ‖v‖ ^ 2) * ‖v‖ ^ 2 ≤
          ((‖v‖ ^ 2) ^ (2 ^ (n + 1)) * ‖T^[2 ^ (n + 1)] v‖ ^ 2) * ‖v‖ ^ 2 := by
        calc ((‖T v‖ ^ 2) ^ (2 ^ (n + 1)) * ‖v‖ ^ 2) * ‖v‖ ^ 2
            = ((‖T v‖ ^ 2) ^ (2 ^ n) * ‖v‖ ^ 2) ^ 2 := by rw [pow_succ 2 n, pow_mul]; ring
          _ ≤ ((‖v‖ ^ 2) ^ (2 ^ n) * ‖T^[2 ^ n] v‖ ^ 2) ^ 2 := h4
          _ = ((‖v‖ ^ 2) ^ (2 ^ n)) ^ 2 * (‖T^[2 ^ n] v‖ ^ 2) ^ 2 := by ring
          _ ≤ ((‖v‖ ^ 2) ^ (2 ^ n)) ^ 2 * (‖v‖ ^ 2 * ‖T^[2 ^ (n + 1)] v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by rw [pow_succ 2 n, pow_mul]; ring
      exact le_of_mul_le_mul_right h5 hvpos
  have hmain : ∀ n : ℕ, (‖T v‖ ^ 2) ^ (2 ^ n) * ‖v‖ ^ 2 ≤ C * (‖v‖ ^ 2) ^ (2 ^ n) := by
    intro n
    calc (‖T v‖ ^ 2) ^ (2 ^ n) * ‖v‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (2 ^ n) * ‖T^[2 ^ n] v‖ ^ 2 := hind n
      _ ≤ (‖v‖ ^ 2) ^ (2 ^ n) * C := mul_le_mul_of_nonneg_left (hsq _) (by positivity)
      _ = _ := mul_comm _ _
  by_contra hcon
  rw [not_le] at hcon
  have hx : ‖v‖ ^ 2 < ‖T v‖ ^ 2 := pow_lt_pow_left₀ hcon (norm_nonneg _) (by norm_num)
  set q := ‖T v‖ ^ 2 / ‖v‖ ^ 2 with hq
  have hq1 : 1 < q := (one_lt_div hvpos).mpr hx
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C / ‖v‖ ^ 2) hq1
  have hN2 : q ^ N ≤ q ^ (2 ^ N) := pow_le_pow_right₀ hq1.le Nat.lt_two_pow_self.le
  have h6 := hmain N
  have h7 : q ^ (2 ^ N) ≤ C / ‖v‖ ^ 2 := by
    rw [le_div_iff₀ hvpos, hq, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact h6
  linarith

end Contraction

/-! ## 5. The pre-Hilbert space, the time translation, the completion -/

section GNS
variable {g : GaugeGroup} {haar : Measure g.image} [IsProbabilityMeasure haar] [haar.IsInvInvariant]
  {β : ℝ}

/-- The space of the functions of slab-supported local observables, to carry the semi-inner product
`⟨f, f'⟩ = lim_m E_{2m}[conj (f ∘ θ) f']`. (A copy of `slabFns g`, so that no other topology is found on
it.) -/
def PreH (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (_h : FormsConverge g haar β) : Type :=
  ↥(slabFns g)

variable (h : FormsConverge g haar β)

namespace PreH

instance : AddCommGroup (PreH g haar β h) := inferInstanceAs (AddCommGroup ↥(slabFns g))
instance : Module ℂ (PreH g haar β h) := inferInstanceAs (Module ℂ ↥(slabFns g))

variable {h}

/-- The function of an element. -/
def val (v : PreH g haar β h) : ZConf g → ℂ := Subtype.val (p := fun f => f ∈ slabFns g) v

variable (h) in
/-- The element of a function. -/
def mk (f : ZConf g → ℂ) (hf : IsSlabFn f) : PreH g haar β h :=
  (⟨f, hf⟩ : ↥(slabFns g))

theorem isSlabFn (v : PreH g haar β h) : IsSlabFn v.val := Subtype.property (p := fun f => f ∈ slabFns g) v

theorem val_add (v w : PreH g haar β h) : (v + w).val = v.val + w.val := rfl

theorem val_smul (c : ℂ) (v : PreH g haar β h) : (c • v).val = c • v.val := rfl

theorem val_mk (f : ZConf g → ℂ) (hf : IsSlabFn f) : (mk h f hf).val = f := rfl

theorem ext {v w : PreH g haar β h} (hvw : v.val = w.val) : v = w :=
  Subtype.ext (p := fun f => f ∈ slabFns g) hvw

variable (h)

/-- The limiting form: a positive semidefinite Hermitian form on `PreH`. -/
abbrev core : PreInnerProductSpace.Core ℂ (PreH g haar β h) where
  inner v w := limForm g haar β v.val w.val
  conj_inner_symm x y := (limForm_conj h y.isSlabFn x.isSlabFn).symm
  re_inner_nonneg x := limForm_self_nonneg h x.isSlabFn
  add_left x y z := limForm_add_left h x.isSlabFn y.isSlabFn z.isSlabFn
  smul_left x y r := limForm_smul_left h r x.isSlabFn y.isSlabFn

instance : SeminormedAddCommGroup (PreH g haar β h) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core h)

instance : InnerProductSpace ℂ (PreH g haar β h) := InnerProductSpace.ofCore (core h)

variable {h}

theorem inner_def (v w : PreH g haar β h) : inner ℂ v w = limForm g haar β v.val w.val := rfl

variable (h)

/-- Time translation by one step, on `PreH`. -/
def shiftLin : PreH g haar β h →ₗ[ℂ] PreH g haar β h where
  toFun v := mk h (v.val ∘ zshift 1) (v.isSlabFn.shift 1)
  map_add' _ _ := ext rfl
  map_smul' _ _ := ext rfl

theorem shiftLin_val (v : PreH g haar β h) : (shiftLin h v).val = v.val ∘ zshift 1 := rfl

/-- Time translation is symmetric in the limiting form. -/
theorem shiftLin_symm (v w : PreH g haar β h) :
    inner ℂ (shiftLin h v) w = inner ℂ v (shiftLin h w) :=
  (limForm_shift_symm v.isSlabFn.measurable w.isSlabFn.measurable 1).symm

theorem val_iterate (k : ℕ) (v : PreH g haar β h) : ((shiftLin h)^[k] v).val = v.val ∘ zshift k := by
  induction k with
  | zero => funext W; simp [zshift_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftLin_val, ih]
    funext W
    simp only [Function.comp, zshift_zshift]

theorem inner_iterate_bound (v : PreH g haar β h) :
    ∃ C : ℝ, ∀ k : ℕ, ‖inner ℂ v ((shiftLin h)^[k] v)‖ ≤ C := by
  obtain ⟨A, hA, hfA⟩ := v.isSlabFn
  refine ⟨A.bound * A.bound, fun k => ?_⟩
  rw [inner_def, val_iterate]
  refine limForm_norm_le h v.isSlabFn (v.isSlabFn.shift k) A.bound A.bound A.bound_nonneg
    (fun W => ?_) (fun W => ?_)
  · rw [← hfA]; exact A.le_bound W
  · rw [← hfA]; exact A.le_bound _

/-- **Time translation does not increase the seminorm** (iterated Cauchy–Schwarz and the uniform bound of the
forms by the sup norms). -/
theorem shiftLin_norm_le (v : PreH g haar β h) : ‖shiftLin h v‖ ≤ ‖v‖ := by
  obtain ⟨C, hC⟩ := inner_iterate_bound h v
  exact norm_apply_le_of_bounded (⇑(shiftLin h)) (shiftLin_symm h) v C hC

/-- Time translation by one step as a continuous linear map of norm at most one. -/
def shiftCLM : PreH g haar β h →L[ℂ] PreH g haar β h :=
  (shiftLin h).mkContinuous 1 fun v => by rw [one_mul]; exact shiftLin_norm_le h v

theorem shiftCLM_apply (v : PreH g haar β h) : shiftCLM h v = shiftLin h v := rfl

/-- The vector of the constant `1`. -/
def one : PreH g haar β h := mk h (fun _ => 1) IsSlabFn.one

theorem shiftLin_one : shiftLin h (one h) = one h := ext rfl

theorem norm_one : ‖one h‖ = 1 := by
  have e : inner ℂ (one h) (one h) = (1 : ℂ) := by
    rw [inner_def]
    have hs : seqForm g haar β (one h).val (one h).val = fun _ => (1 : ℂ) := by
      funext m
      haveI := wilsonLaw_prob g (2 * m) β haar
      simp [seqForm, rpForm, torus, one, val_mk]
    unfold limForm
    rw [hs]
    exact tendsto_const_nhds.limUnder_eq
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), e]
  simp

end PreH

/-- **The GNS Hilbert space**: the completion of `PreH` (the null vectors are identified with `0` by the
completion). -/
abbrev GnsH : Type := UniformSpace.Completion (PreH g haar β h)

/-- **The transfer operator**: the extension of the time translation by one step. -/
def transferOp : GnsH h →L[ℂ] GnsH h := (PreH.shiftCLM h).completion

theorem transferOp_coe (v : PreH g haar β h) :
    transferOp h (v : GnsH h) = ((PreH.shiftLin h v : PreH g haar β h) : GnsH h) :=
  (PreH.shiftCLM h).completion_apply_coe v

theorem transferOp_iterate_coe (k : ℕ) (v : PreH g haar β h) :
    (⇑(transferOp h))^[k] (v : GnsH h) = (((PreH.shiftLin h)^[k] v : PreH g haar β h) : GnsH h) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, transferOp_coe, Function.iterate_succ_apply']

theorem transferOp_symm (x y : GnsH h) :
    inner ℂ (transferOp h x) y = inner ℂ x (transferOp h y) := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [transferOp_coe, transferOp_coe, UniformSpace.Completion.inner_coe,
      UniformSpace.Completion.inner_coe]
    exact PreH.shiftLin_symm h a b

theorem transferOp_norm_le : ‖transferOp h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a =>
    rw [transferOp_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, one_mul]
    exact PreH.shiftLin_norm_le h a

/-- The vector of a local observable (zero if it is not supported in a slab `0 ≤ time ≤ s`). -/
def gnsJ (A : LocalObs g) : GnsH h :=
  if hA : ∃ s, A.InSlab s then ((PreH.mk h A.fn ⟨A, hA, rfl⟩ : PreH g haar β h) : GnsH h) else 0

theorem gnsJ_of_slab (A : LocalObs g) (hA : ∃ s, A.InSlab s) :
    gnsJ h A = ((PreH.mk h A.fn ⟨A, hA, rfl⟩ : PreH g haar β h) : GnsH h) := dif_pos hA

/-- **The infinite-volume transfer operator exists as soon as the forms converge.** -/
def gnsTransferLimit : TransferLimit g haar β (GnsH h) where
  T := transferOp h
  Ω := ((PreH.one h : PreH g haar β h) : GnsH h)
  J := gnsJ h
  symm := transferOp_symm h
  norm_Ω := by rw [UniformSpace.Completion.norm_coe]; exact PreH.norm_one h
  fixed := by rw [transferOp_coe, PreH.shiftLin_one]
  J_one := by
    rw [gnsJ_of_slab h (LocalObs.one g) ⟨0, LocalObs.one_inSlab g 0⟩]
    rfl
  dense := by
    refine (UniformSpace.Completion.denseRange_coe (α := PreH g haar β h)).mono ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨A, hA, hfA⟩ := v.isSlabFn
    refine ⟨A, hA, ?_⟩
    rw [gnsJ_of_slab h A hA]
    congr 1
    exact PreH.ext hfA
  limit := by
    intro A B s hA hB k
    rw [gnsJ_of_slab h A ⟨s, hA⟩, gnsJ_of_slab h B ⟨s, hB⟩, transferOp_iterate_coe,
      UniformSpace.Completion.inner_coe, PreH.inner_def, PreH.val_iterate]
    have ht := IsSlabFn.tendsto (haar := haar) (β := β) ⟨A, ⟨s, hA⟩, rfl⟩ h
      (IsSlabFn.shift (f := B.fn) ⟨B, ⟨s, hB⟩, rfl⟩ k)
    refine ht.congr fun m => ?_
    unfold seqForm
    rw [torus_comp_zshift]
    rfl

end GNS

/-! ## 6. The statements -/

/-- **A `TransferLimit` exists whenever the forms converge** (every real `β`). -/
theorem transferLimit_of_forms (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) (h : FormsConverge g haar β) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nonempty (TransferLimit g haar β H) :=
  ⟨GnsH h, inferInstance, inferInstance, inferInstance, ⟨gnsTransferLimit h⟩⟩

/-- **The spectral gap of the infinite-volume transfer operator, given only the existence of the limits.**
For `0 ≤ β ≤ β₀`: if the forms converge, there is an infinite-volume transfer operator `(H, T, Ω, J)` on a
Hilbert space, with `‖T‖ ≤ 1`, and `‖T w‖ ≤ cβ ‖w‖` for all `w ⊥ Ω`. -/
theorem spectral_gap_of_forms : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
      (β : ℝ), 0 ≤ β → β ≤ β₀ → FormsConverge g haar β →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (L : TransferLimit g haar β H), ‖L.T‖ ≤ 1 ∧
          ∀ w : H, inner ℂ L.Ω w = 0 → ‖L.T w‖ ≤ c * β * ‖w‖ := by
  obtain ⟨β₀, c, hβ₀, hc, hlt, hgap⟩ := transfer_gap_of_limit
  refine ⟨β₀, c, hβ₀, hc, hlt, fun g haar _ _ β hβ hβ' h => ?_⟩
  exact ⟨GnsH h, inferInstance, inferInstance, inferInstance, gnsTransferLimit h, transferOp_norm_le h,
    hgap g haar β hβ hβ' (GnsH h) (gnsTransferLimit h)⟩

/-! ## 7. The forms converge if the expectations of local observables converge -/

section Bridge
variable {g : GaugeGroup}

/-- **The hypothesis in its simplest form: the infinite-volume limit of the expectations exists**, along
the lattices of even side: for every local observable `A`, `E_{2m}[A]` converges as `m → ∞`. -/
def ExpectationsConverge (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) : Prop :=
  ∀ A : LocalObs g, ∃ z : ℂ,
    Tendsto (fun m : ℕ+ => ∫ U, A.onTorus (2 * m) U ∂wilsonLaw g (2 * m) β haar) atTop (𝓝 z)

/-- The form of the statement with time translations (as in `TransferLimit.limit`). -/
def ShiftedFormsConverge (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) : Prop :=
  ∀ (A B : LocalObs g) (s : ℕ), A.InSlab s → B.InSlab s → ∀ k : ℕ, ∃ z : ℂ,
    Tendsto (fun m : ℕ+ => rpForm g (2 * m) β haar (A.onTorus (2 * m))
      (B.onTorus (2 * m) ∘ timeShift k)) atTop (𝓝 z)

theorem formsConverge_of_shifted {haar : Measure g.image} {β : ℝ} (h : ShiftedFormsConverge g haar β) :
    FormsConverge g haar β := by
  intro A B s hA hB
  obtain ⟨z, hz⟩ := h A B s hA hB 0
  refine ⟨z, hz.congr fun m => ?_⟩
  have e : ∀ U : Configuration g (2 * m), timeShift 0 U = U := fun U => by
    funext e; simp only [timeShift, shiftLink, Nat.cast_zero, Pi.single_zero, add_zero]
  simp only [rpForm, Function.comp, e]

/-- The reflection of a link of `ℤ⁴` in the hyperplane `time = 0` (as `reflLink`). -/
def zreflLink (e : ZLink) : ZLink :=
  if e.2 = 3 then ((fun a => if a = 3 then -e.1 a else e.1 a) - Pi.single 3 1, 3)
  else (fun a => if a = 3 then -e.1 a else e.1 a, e.2)

/-- The time reflection of a field on `ℤ⁴` (as `reflect`). -/
def zreflect (W : ZConf g) : ZConf g :=
  fun e => if e.2 = 3 then (W (zreflLink e))⁻¹ else W (zreflLink e)

theorem zreflect_measurable : Measurable (zreflect : ZConf g → ZConf g) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e.2 = 3
  · simp only [zreflect, if_pos h]; exact (measurable_pi_apply _).inv
  · simp only [zreflect, if_neg h]; exact measurable_pi_apply _

theorem projLink_zreflLink (l : ℕ+) (e : ZLink) :
    projLink l (zreflLink e) = reflLink (projLink l e) := by
  obtain ⟨x, i⟩ := e
  by_cases hi : i = 3
  · subst hi
    refine Prod.ext (funext fun a => ?_) ?_
    · by_cases ha : a = 3
      · subst ha; simp [projLink, zreflLink, reflLink, reflSite]
      · simp [projLink, zreflLink, reflLink, reflSite, ha]
    · simp [projLink, zreflLink, reflLink]
  · refine Prod.ext (funext fun a => ?_) ?_
    · by_cases ha : a = 3
      · subst ha; simp [projLink, zreflLink, reflLink, reflSite, hi]
      · simp [projLink, zreflLink, reflLink, reflSite, hi, ha]
    · simp [projLink, zreflLink, reflLink, hi]

theorem unroll_reflect {l : ℕ+} (U : Configuration g l) : unroll (reflect U) = zreflect (unroll U) := by
  funext e
  have h2 : (projLink l e).2 = e.2 := rfl
  simp only [unroll, reflect, zreflect, projLink_zreflLink, h2]

/-- `conj (A ∘ θ) · B` is a local observable. -/
def LocalObs.rp (A B : LocalObs g) : LocalObs g where
  supp := A.supp.image zreflLink ∪ B.supp
  fn := fun W => conj (A.fn (zreflect W)) * B.fn W
  measurable := (Complex.continuous_conj.measurable.comp (A.measurable.comp zreflect_measurable)).mul
    B.measurable
  dependsOn := fun U V h => by
    have h1 : A.fn (zreflect U) = A.fn (zreflect V) := A.dependsOn fun e he => by
      have := h (zreflLink e) (by
        rw [Finset.coe_union]; exact Or.inl (by exact_mod_cast Finset.mem_image_of_mem _ he))
      simp only [zreflect, this]
    have h2 : B.fn U = B.fn V := B.dependsOn fun e he => h e (by rw [Finset.coe_union]; exact Or.inr he)
    simp only [h1, h2]
  bound := A.bound * B.bound
  le_bound := fun W => by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (A.le_bound _) (B.le_bound _) (norm_nonneg _) A.bound_nonneg

theorem LocalObs.rp_onTorus (A B : LocalObs g) (l : ℕ+) (U : Configuration g l) :
    (A.rp B).onTorus l U = conj (A.onTorus l (reflect U)) * B.onTorus l U := by
  simp only [LocalObs.onTorus, LocalObs.rp, unroll_reflect]

/-- **Convergence of the expectations of local observables implies convergence of the forms.** -/
theorem formsConverge_of_expectations {haar : Measure g.image} {β : ℝ}
    (h : ExpectationsConverge g haar β) : FormsConverge g haar β := by
  intro A B s _ _
  obtain ⟨z, hz⟩ := h (A.rp B)
  refine ⟨z, hz.congr fun m => ?_⟩
  unfold rpForm
  simp only [LocalObs.rp_onTorus]

end Bridge

/-! ## 8. Non-vacuity: at `β = 0` the limits exist -/

section Zero

/-- Restricting a product measure to the coordinates picked by an injective map gives the product measure. -/
theorem pi_map_comp_injective {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (φ : κ → ι) (hφ : Injective φ) :
    Measure.map (fun U : ι → X => fun j => U (φ j)) (Measure.pi fun _ : ι => μ) =
      Measure.pi fun _ : κ => μ := by
  have hm : Measurable (fun U : ι → X => fun j => U (φ j)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun U : ι → X => fun j => U (φ j)) ⁻¹' (Set.pi univ s) =
      Set.pi univ (Function.extend φ s fun _ => univ) := by
    ext U
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro hU i
      by_cases hi : ∃ j, φ j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hφ.extend_apply]; exact hU j
      · rw [Function.extend_apply' _ _ _ hi]; exact mem_univ _
    · intro hU j
      have := hU (φ j)
      rwa [hφ.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  have h1 : ∏ i, μ (Function.extend φ s (fun _ => univ) i) =
      ∏ i ∈ Finset.univ.image φ, μ (Function.extend φ s (fun _ => univ) i) :=
    (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [Function.extend_apply' _ _ _
        (fun ⟨j, hj⟩ => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))]
      exact measure_univ).symm
  rw [h1, Finset.prod_image fun a _ b _ hab => hφ hab]
  exact Finset.prod_congr rfl fun j _ => by rw [hφ.extend_apply]

/-- On a large lattice, distinct links of a finite set of links of `ℤ⁴` stay distinct. -/
theorem projLink_injOn (S : Finset ZLink) :
    ∃ N : ℕ, ∀ l : ℕ+, N ≤ l.val → Set.InjOn (projLink l) (S : Set ZLink) := by
  set M : ℕ := S.sup fun e => Finset.univ.sup fun a : Axis => (e.1 a).natAbs with hM
  have hb : ∀ e ∈ S, ∀ a : Axis, (e.1 a).natAbs ≤ M := fun e he a =>
    (Finset.le_sup (f := fun a : Axis => (e.1 a).natAbs) (Finset.mem_univ a)).trans
      (Finset.le_sup (f := fun e : ZLink => Finset.univ.sup fun a : Axis => (e.1 a).natAbs) he)
  refine ⟨2 * M + 1, fun l hl e he e' he' heq => ?_⟩
  have h2 : e.2 = e'.2 := by
    have := congrArg Prod.snd heq
    exact this
  have h1 : ∀ a, e.1 a = e'.1 a := by
    intro a
    have hc : ((e.1 a : ℤ) : ZMod l.val) = ((e'.1 a : ℤ) : ZMod l.val) := by
      have := congrFun (congrArg Prod.fst heq) a
      exact this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
    have b1 := hb e he a
    have b2 := hb e' he' a
    have h0 := Int.eq_zero_of_abs_lt_dvd hc (by rw [abs_lt]; omega)
    omega
  exact Prod.ext (funext h1) h2

/-- **At `β = 0` the expectations of a local observable do not depend on the side** once the lattice is
large enough to hold the support without overlaps (the law is the product measure). -/
theorem expectationsConverge_zero (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    ExpectationsConverge g haar 0 := by
  intro A
  let ext : (↥A.supp → g.image) → ZConf g := fun W e => if he : e ∈ A.supp then W ⟨e, he⟩ else 1
  have hext : Measurable ext := measurable_pi_lambda _ fun e => by
    by_cases he : e ∈ A.supp
    · simp only [ext, dif_pos he]; exact measurable_pi_apply _
    · simp only [ext, dif_neg he]; exact measurable_const
  refine ⟨∫ W, A.fn (ext W) ∂(Measure.pi fun _ : ↥A.supp => haar), ?_⟩
  obtain ⟨N, hN⟩ := projLink_injOn A.supp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (⟨N + 1, Nat.succ_pos _⟩ : ℕ+)] with m hm
  have hm' : N + 1 ≤ m.val := hm
  have hl : ((2 * m : ℕ+)).val = 2 * m.val := rfl
  have hinj := hN (2 * m) (by rw [hl]; omega)
  let φ : ↥A.supp → Link (2 * m) := fun e => projLink (2 * m) e.1
  have hφ : Injective φ := fun e e' h => Subtype.ext (hinj e.2 e'.2 h)
  have hρ : Measurable (fun U : Configuration g (2 * m) => fun j => U (φ j)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have e := integral_map (μ := Measure.pi fun _ : Link (2 * m) => haar) hρ.aemeasurable
    (f := fun W => A.fn (ext W)) (A.measurable.comp hext).aestronglyMeasurable
  rw [wilsonLaw_zero, ← pi_map_comp_injective haar φ hφ, e]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  refine A.dependsOn fun e he => ?_
  have he' : e ∈ A.supp := Finset.mem_coe.mp he
  simp only [ext, dif_pos he']
  rfl

theorem formsConverge_zero (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    FormsConverge g haar 0 :=
  formsConverge_of_expectations (expectationsConverge_zero g haar)

/-- **Non-vacuity: at `β = 0` an infinite-volume transfer operator exists.** -/
theorem transferLimit_zero (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nonempty (TransferLimit g haar 0 H) :=
  transferLimit_of_forms g haar 0 (formsConverge_zero g haar)

/-- The same from the convergence of the expectations. -/
theorem spectral_gap_of_expectations : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
      (β : ℝ), 0 ≤ β → β ≤ β₀ → ExpectationsConverge g haar β →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (L : TransferLimit g haar β H), ‖L.T‖ ≤ 1 ∧
          ∀ w : H, inner ℂ L.Ω w = 0 → ‖L.T w‖ ≤ c * β * ‖w‖ := by
  obtain ⟨β₀, c, hβ₀, hc, hlt, h⟩ := spectral_gap_of_forms
  exact ⟨β₀, c, hβ₀, hc, hlt, fun g haar _ _ β hβ hβ' he =>
    h g haar β hβ hβ' (formsConverge_of_expectations he)⟩

end Zero

end YangMills.Strong

#print axioms YangMills.Strong.formsConverge_of_expectations
#print axioms YangMills.Strong.expectationsConverge_zero
#print axioms YangMills.Strong.transferLimit_zero
#print axioms YangMills.Strong.spectral_gap_of_expectations
#print axioms YangMills.Strong.gnsTransferLimit
#print axioms YangMills.Strong.transferLimit_of_forms
#print axioms YangMills.Strong.spectral_gap_of_forms
