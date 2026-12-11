-- YangMillsTarget snapshot of `lattice/Transfer.lean` (working repository); text identical to the source except this line and the import lines.
import LatticeGap

/-! # Toward the mass gap of strong-coupling lattice gauge theory: reflection positivity, the transfer
operator, and the spectral gap that clustering gives

Setting: as in `StrongCoupling.lean` (periodic lattice `(ℤ/l)⁴`, gauge group a closed subgroup of `U(n+1)`,
Wilson action, FIXED lattice spacing, small `β`). Time is the last axis (`3 : Fin 4`). No continuum limit and
no infinite-volume limit is taken or constructed here.

## Proved (no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`)

* `timeClustering`, `mass_lower_bound`: connected correlations decay like `(cβ)^t` in the TIME separation `t`
  (circular distance on the torus), uniformly in the side `l`, the group and the single-link measure; i.e.
  `MassAtLeast g haar β (-log (cβ))`, with `-log (cβ) > 0`, for `0 < β ≤ β₀`. Corollary of
  `strongCouplingClustering`.
* `reflection_positivity`, `rpForm_eq`, `rpForm_conj`: for side `l = 2m`, EVERY real `β`, any single-link
  probability measure invariant under inversion: with `θ` the reflection in the site hyperplanes `time = 0`
  and `time = m` (`reflect`), `E[conj (F ∘ θ) · G] = ∫ conj (rpVec F) · rpVec G d(product measure)` for bounded
  measurable `F`, `G` of the links at times `0, …, m`; in particular `E[conj (F ∘ θ) F] ≥ 0`. `rpVec F` is an
  explicit function of the spatial links in the two reflection hyperplanes: the reflection-positivity (GNS)
  Hilbert space is realized inside `L²` of those links. The abstract statement is `rp_abstract`.
* `integral_wilsonLaw_reflect`, `integral_wilsonLaw_timeShift`: the law is invariant under `θ` and under time
  translations; `rpForm_timeShift_symm`: `⟨F, T^k G⟩ = ⟨T^k F, G⟩` (time translation is symmetric in the form).
* `transfer_decay`: `|⟨F, T^k G⟩ - ⟨F, Ω⟩⟨Ω, G⟩| ≤ K |SF| ‖F‖ ‖G‖ (cβ)^k` for observables of the slab
  `0 ≤ time ≤ s`, `s + k ≤ m`, where `⟨F, T^k G⟩ := E[conj (F ∘ θ) · (G ∘ timeShift k)]`.
* `gap_of_decay` (abstract Hilbert space): a bounded symmetric `T` with `T Ω = Ω` whose truncated diagonal
  matrix elements are `O(r^k)` on a dense set satisfies `‖T w‖ ≤ r ‖w‖` on `Ω^⊥`.
* `transfer_gap_of_limit`: for `0 ≤ β ≤ β₀`, EVERY infinite-volume transfer operator in the sense of
  `TransferLimit` (Hilbert space, vacuum, symmetric bounded `T`, dense local vectors, matrix elements = limits
  of the forms on the lattices of side `2m`) has `‖T w‖ ≤ cβ ‖w‖` on `Ω^⊥`: spectral gap `≥ -log (cβ)`.

## Not proved (stated as `def … : Prop` / as the hypothesis `TransferLimit`)

* `StrongCouplingTransferOperator`: that a `TransferLimit` exists for small `β` (needs the infinite-volume
  limit: a convergent cluster expansion), with `0 ≤ T ≤ 1`.
* `LinkReflectionPositivity`: reflection positivity for the hyperplane through the midpoints of time links
  (Osterwalder–Seiler), which is what makes `T ≥ 0`. (Site reflection positivity, proved here, gives only that
  `T` is symmetric; `T² ≥ 0`.)

## Attack on the statements

1. Vacuity of `transfer_gap_of_limit`. It quantifies over `TransferLimit`s and constructs none. If no
   `TransferLimit` existed the theorem would be empty. At `β = 0` one exists (the law is the product measure,
   the forms do not depend on `m` once the lattice contains the supports, `H` = closure of the conditional
   expectations on the time-zero links, `T` = projection on `Ω`); this is NOT formalized. For `0 < β ≤ β₀`
   existence is the classical infinite-volume limit; not formalized. The hypotheses are not contradictory in an
   obvious way: `limit` for `A = B = 1`, `k = 0` gives `⟨Ω, Ω⟩ = 1 = ‖Ω‖²`; symmetry and positivity of the
   limits hold on every finite lattice (`rpForm_timeShift_symm`, `rpForm_conj`, `reflection_positivity`).
   What IS unconditional: `transfer_decay` (finite lattices), `mass_lower_bound`, `reflection_positivity`.
2. Wrapping around the torus. `timeDist` is the circular distance (`valMinAbs`). In `transfer_decay` the
   reflected support of `F` sits at times `-s, …, 0` and the shifted support of `G` at `k, …, k + s`; the way
   round the back has length `l - k - 2s ≥ k` exactly when `2s + 2k ≤ l`, i.e. `s + k ≤ m`. Without that
   condition the bound would be false for `k` near `l` (the translate comes back). So on the periodic lattice
   the decay of `⟨F, T^k G⟩` is asserted for `k ≤ m - s` only, and NO spectral statement about a finite-lattice
   operator follows from it.
3. The role of the temporal extent. The lattice is cubic: the time extent equals the spatial side `2m`. There
   are two reflection hyperplanes (`time = 0` and `time = m`), and the reflection-positivity space of the
   periodic lattice lives on BOTH (`rpVec F` depends on the spatial links of both slices): it is the
   Hilbert–Schmidt-type space of the trace `Tr T^{2m}`, not the state space of one time slice, and time
   translation does not act on it (it moves observables out of the positive half). A transfer operator with a
   vacuum exists only when the time extent is infinite; with the cubic torus that is the infinite-volume limit
   (`TransferLimit`). With sides `(L, L, L, 2m)` one could let `m → ∞` at fixed `L` instead; the proofs of
   clustering do not use that the sides are equal, but the files are written for the cube.
4. Junk integrals. Every integral here is of a bounded measurable function against a probability measure.
   `rpForm` of a non-measurable `F` is a junk value; all theorems assume measurability and a bound.
   `MassAtLeast` and `transfer_decay` take the bounds `a`, `b` as data, so `K` does not hide a norm.
5. Gauge-variant observables. Nothing assumes gauge invariance. `reflection_positivity` holds for all bounded
   measurable functions of the positive-half links, so the form is positive on a space larger than the
   physical (gauge-invariant) one; a norm bound for `T` on `Ω^⊥` in the larger space implies it on the
   gauge-invariant subspace. (In the larger space the bound is still true at strong coupling because the
   product measure makes all link variables independent at `β = 0`; it is not a statement about charged
   states of the continuum theory.)
6. The single-link measure. Site reflection positivity needs only invariance under `u ↦ u⁻¹` (time links are
   reversed by `θ`) and holds for every real `β`. `LinkReflectionPositivity` needs `β ≥ 0` and the Haar
   measure; it is stated for left-invariant probability measures (on a compact group: the Haar measure).
7. What "mass" means. `MassAtLeast g haar β μ` is a statement about ALL pairs of bounded local observables and
   all sides `l`, with a constant linear in the size of one support. It is monotone (downward) in `μ`; the
   "mass" would be the supremum. No upper bound on the mass is proved (that needs a lower bound on a
   correlation), so the statements do not exclude an infinite mass; at `β = 0` the mass is infinite.
   `t ≤ l/2` is automatic (circular distance), so small lattices are covered and constrain nothing.
8. The rate. `c` is the constant of `strongCouplingClustering` and `β₀` is cut down so that `c β₀ ≤ 1/2`; the
   bound `-log (cβ)` is the trivial first-order rate (to leading order the true rate of a plaquette–plaquette
   correlation is `≈ -4 log β`: a tube of four plaquettes per time step); it says nothing as `β` grows, and nothing about the continuum limit `β → ∞`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open Function Filter Set MeasureTheory TopologicalSpace YangMills.Controls
open scoped Topology BigOperators Classical ComplexConjugate

/-! ## 1. Abstract reflection positivity for a product measure -/

section Abstract
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- The configuration equal to `U` on `S` and to `V` elsewhere. -/
def mix (S : Set ι) (U V : ι → X) : ι → X := fun e => if e ∈ S then U e else V e

omit [Fintype ι] in
theorem mix_measurable (S : Set ι) : Measurable fun z : (ι → X) × (ι → X) => mix S z.1 z.2 := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e ∈ S
  · simp only [mix, if_pos h]; exact (measurable_pi_apply e).comp measurable_fst
  · simp only [mix, if_neg h]; exact (measurable_pi_apply e).comp measurable_snd

omit [Fintype ι] in
theorem mix_measurable_right (S : Set ι) (U : ι → X) : Measurable fun V : ι → X => mix S U V :=
  (mix_measurable S).comp (measurable_const.prodMk measurable_id)

omit [Fintype ι] [MeasurableSpace X] in
theorem mix_mix (S : Set ι) (U V W : ι → X) : mix S (mix S U V) W = mix S U W := by
  funext e; by_cases h : e ∈ S <;> simp [mix, h]

/-- Resampling the coordinates outside `S` from an independent copy does not change the product law. -/
theorem mix_preserving (μ : Measure X) [IsProbabilityMeasure μ] (S : Set ι) :
    MeasurePreserving (fun z : (ι → X) × (ι → X) => mix S z.1 z.2)
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ)) (Measure.pi fun _ : ι => μ) := by
  refine ⟨mix_measurable S, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (mix_measurable S) (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : (ι → X) × (ι → X) => mix S z.1 z.2) ⁻¹' (Set.pi univ s) =
      (Set.pi univ fun e => if e ∈ S then s e else univ) ×ˢ
        (Set.pi univ fun e => if e ∈ S then univ else s e) := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod, mix]
    constructor
    · intro h
      refine ⟨fun e => ?_, fun e => ?_⟩
      · by_cases he : e ∈ S
        · simpa [he] using h e
        · simp [he]
      · by_cases he : e ∈ S
        · simp [he]
        · simpa [he] using h e
    · rintro ⟨h1, h2⟩ e
      by_cases he : e ∈ S
      · simpa [he] using h1 e
      · simpa [he] using h2 e
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ S <;> simp [he]

/-- The conditional expectation given the coordinates in `S`, under the product measure. -/
def condOn (μ : Measure X) (S : Set ι) (F : (ι → X) → ℂ) (U : ι → X) : ℂ :=
  ∫ V, F (mix S U V) ∂Measure.pi fun _ : ι => μ

theorem condOn_dependsOn (μ : Measure X) (S : Set ι) (F : (ι → X) → ℂ) :
    DependsOn (condOn μ S F) S := by
  intro U U' h
  have : ∀ V, mix S U V = mix S U' V := by
    intro V; funext e
    by_cases he : e ∈ S
    · simp [mix, he, h e he]
    · simp [mix, he]
  simp only [condOn, this]

theorem condOn_mix (μ : Measure X) (S : Set ι) (F : (ι → X) → ℂ) (U V : ι → X) :
    condOn μ S F (mix S U V) = condOn μ S F U := by
  simp only [condOn, mix_mix]

theorem condOn_measurable (μ : Measure X) [IsProbabilityMeasure μ] (S : Set ι) (F : (ι → X) → ℂ)
    (hF : Measurable F) : Measurable (condOn μ S F) := by
  have h : StronglyMeasurable fun z : (ι → X) × (ι → X) => F (mix S z.1 z.2) :=
    (hF.comp (mix_measurable S)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := Measure.pi fun _ : ι => μ)).measurable

theorem condOn_norm_le (μ : Measure X) [IsProbabilityMeasure μ] (S : Set ι) (F : (ι → X) → ℂ)
    (a : ℝ) (bF : ∀ U, ‖F U‖ ≤ a) (U : ι → X) : ‖condOn μ S F U‖ ≤ a := by
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι => μ)
    (f := fun V => F (mix S U V)) (C := a) (Eventually.of_forall fun V => bF _)
  unfold condOn
  simpa using this

theorem integrable_bdd {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (f : α → ℂ) (hf : Measurable f) (c : ℝ) (h : ∀ x, ‖f x‖ ≤ c) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable c (Eventually.of_forall h)

/-- **Reflection positivity of a product measure, abstract form.** Let `θ` preserve the product measure and
let `P ⊇ C` be sets of coordinates such that, on `P`, the reflection of a configuration equals the
configuration itself on `C` and depends only on the coordinates outside `P` elsewhere (hypothesis `hP`).
Then for `F`, `G` depending on the coordinates in `P`:
`∫ conj (F ∘ θ) · G = ∫ conj (E[F | C]) · E[G | C]`. -/
theorem rp_abstract (μ : Measure X) [IsProbabilityMeasure μ] (θ : (ι → X) → ι → X)
    (hθ : MeasurePreserving θ (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ))
    (P C : Set ι) (hP : ∀ U V : ι → X, ∀ e ∈ P, θ (mix P U V) e = mix C U (θ V) e)
    (F G : (ι → X) → ℂ) (hF : Measurable F) (hG : Measurable G) (a b : ℝ)
    (bF : ∀ U, ‖F U‖ ≤ a) (bG : ∀ U, ‖G U‖ ≤ b) (dF : DependsOn F P) (dG : DependsOn G P) :
    ∫ U, conj (F (θ U)) * G U ∂(Measure.pi fun _ : ι => μ) =
      ∫ U, conj (condOn μ C F U) * condOn μ C G U ∂(Measure.pi fun _ : ι => μ) := by
  set π : Measure (ι → X) := Measure.pi fun _ : ι => μ with hπ
  have key : ∀ (h : (ι → X) → ℂ) (S : Set ι), Measurable h →
      ∫ U, h U ∂π = ∫ z, h (mix S z.1 z.2) ∂(π.prod π) := by
    intro h S hh
    have mp : MeasurePreserving (fun z : (ι → X) × (ι → X) => mix S z.1 z.2) (π.prod π) π :=
      mix_preserving μ S
    have e := integral_map (μ := π.prod π) (mix_measurable S).aemeasurable (f := h)
      hh.aestronglyMeasurable
    rw [mp.map_eq] at e
    exact e
  have mconj : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  -- step 1: resample outside `P`
  have s1 : ∫ U, conj (F (θ U)) * G U ∂π =
      ∫ z, conj (F (mix C z.1 (θ z.2))) * G z.1 ∂(π.prod π) := by
    rw [key (fun U => conj (F (θ U)) * G U) P
      ((mconj.comp (hF.comp hθ.measurable)).mul hG)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e1 : G (mix P z.1 z.2) = G z.1 := dG fun e he => by simp [mix, show e ∈ P from he]
    have e2 : F (θ (mix P z.1 z.2)) = F (mix C z.1 (θ z.2)) := dF fun e he => hP z.1 z.2 e he
    simp only [e1, e2]
  have m1 : Measurable fun z : (ι → X) × (ι → X) => conj (F (mix C z.1 (θ z.2))) * G z.1 :=
    (mconj.comp (hF.comp ((mix_measurable C).comp
      (measurable_fst.prodMk (hθ.measurable.comp measurable_snd))))).mul (hG.comp measurable_fst)
  have i1 : Integrable (fun z : (ι → X) × (ι → X) => conj (F (mix C z.1 (θ z.2))) * G z.1)
      (π.prod π) :=
    integrable_bdd _ _ m1 (a * b) fun z => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (bF _) (bG _) (norm_nonneg _) ((norm_nonneg _).trans (bF z.1))
  have s2 : ∫ z, conj (F (mix C z.1 (θ z.2))) * G z.1 ∂(π.prod π) =
      ∫ U, conj (condOn μ C F U) * G U ∂π := by
    rw [integral_prod _ i1]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [integral_mul_const, integral_conj]
    congr 2
    have := integral_map (μ := π) hθ.measurable.aemeasurable
      (f := fun V => F (mix C U V)) (hF.comp (mix_measurable_right C U)).aestronglyMeasurable
    rw [hθ.map_eq] at this
    exact this.symm
  have mc : Measurable (condOn μ C F) := condOn_measurable μ C F hF
  have s3 : ∫ U, conj (condOn μ C F U) * G U ∂π =
      ∫ z, conj (condOn μ C F z.1) * G (mix C z.1 z.2) ∂(π.prod π) := by
    rw [key (fun U => conj (condOn μ C F U) * G U) C ((mconj.comp mc).mul hG)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [condOn_mix]
  have m2 : Measurable fun z : (ι → X) × (ι → X) => conj (condOn μ C F z.1) * G (mix C z.1 z.2) :=
    (mconj.comp (mc.comp measurable_fst)).mul (hG.comp (mix_measurable C))
  have i2 : Integrable (fun z : (ι → X) × (ι → X) => conj (condOn μ C F z.1) * G (mix C z.1 z.2))
      (π.prod π) :=
    integrable_bdd _ _ m2 (a * b) fun z => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (condOn_norm_le μ C F a bF _) (bG _) (norm_nonneg _) ((norm_nonneg _).trans (bF z.1))
  rw [s1, s2, s3, integral_prod _ i2]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [integral_const_mul]
  rfl

end Abstract

/-! ## 2. From decay of matrix elements to a spectral gap (abstract Hilbert space) -/

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem symm_iterate (T : H → H) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (k : ℕ) (x y : H) :
    inner ℂ (T^[k] x) y = inner ℂ x (T^[k] y) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hT,
      ← Function.iterate_succ_apply' T, ← Function.iterate_succ_apply T]

/-- A symmetric map whose diagonal matrix elements at `v` decay like `r ^ k` contracts `v` by `r`. -/
theorem norm_apply_le_of_decay (T : H → H) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (r : ℝ) (hr : 0 ≤ r) (v : H) (C : ℝ) (h : ∀ k : ℕ, ‖inner ℂ v (T^[k] v)‖ ≤ C * r ^ k) :
    ‖T v‖ ≤ r * ‖v‖ := by
  by_cases hv : v = 0
  · have : T v = 0 := by
      have h1 := hT (T v) v
      rw [hv, inner_zero_right] at h1
      rw [hv]; exact inner_self_eq_zero.mp h1.symm
    rw [this, hv]; simp
  have hvpos : 0 < ‖v‖ ^ 2 := by positivity
  -- `‖T^[k] v‖² ≤ C r^(2k)`
  have hsq : ∀ k : ℕ, ‖T^[k] v‖ ^ 2 ≤ C * r ^ (2 * k) := by
    intro k
    have e : inner ℂ (T^[k] v) (T^[k] v) = inner ℂ v (T^[2 * k] v) := by
      rw [symm_iterate T hT, two_mul, Function.iterate_add_apply]
    have := h (2 * k)
    rw [← e, inner_self_eq_norm_sq_to_K] at this
    have h2 : ‖((‖T^[k] v‖ : ℂ)) ^ 2‖ = ‖T^[k] v‖ ^ 2 := by simp
    rw [← h2]; exact this
  -- `‖T^[N] v‖² ≤ ‖v‖ ‖T^[2N] v‖`
  have hcs : ∀ k : ℕ, ‖T^[k] v‖ ^ 2 ≤ ‖v‖ * ‖T^[2 * k] v‖ := by
    intro k
    have e : inner ℂ (T^[k] v) (T^[k] v) = inner ℂ v (T^[2 * k] v) := by
      rw [symm_iterate T hT, two_mul, Function.iterate_add_apply]
    have h1 := norm_inner_le_norm (𝕜 := ℂ) v (T^[2 * k] v)
    rw [← e, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖((‖T^[k] v‖ : ℂ)) ^ 2‖ = ‖T^[k] v‖ ^ 2 := by simp
    rw [← h2]; exact h1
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
  -- combine
  have hmain : ∀ n : ℕ, (‖T v‖ ^ 2) ^ (2 ^ n) * ‖v‖ ^ 2 ≤ C * ((r * ‖v‖) ^ 2) ^ (2 ^ n) := by
    intro n
    calc (‖T v‖ ^ 2) ^ (2 ^ n) * ‖v‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (2 ^ n) * ‖T^[2 ^ n] v‖ ^ 2 := hind n
      _ ≤ (‖v‖ ^ 2) ^ (2 ^ n) * (C * r ^ (2 * 2 ^ n)) :=
          mul_le_mul_of_nonneg_left (hsq _) (by positivity)
      _ = _ := by rw [mul_pow, pow_mul r 2]; ring
  by_contra hcon
  rw [not_le] at hcon
  have hx : (r * ‖v‖) ^ 2 < ‖T v‖ ^ 2 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  have hC : 0 ≤ C := by
    have := h 0
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  rcases (sq_nonneg (r * ‖v‖)).eq_or_lt with h0 | h0
  · have := hmain 0
    rw [← h0] at this hx
    simp only [pow_zero, pow_one, mul_zero] at this
    nlinarith
  · set q := ‖T v‖ ^ 2 / (r * ‖v‖) ^ 2 with hq
    have hq1 : 1 < q := (one_lt_div h0).mpr hx
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C / ‖v‖ ^ 2) hq1
    have hN2 : q ^ N ≤ q ^ (2 ^ N) := pow_le_pow_right₀ hq1.le Nat.lt_two_pow_self.le
    have h6 := hmain N
    have h7 : q ^ (2 ^ N) ≤ C / ‖v‖ ^ 2 := by
      rw [le_div_iff₀ hvpos, hq, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact h6
    linarith

/-- **Clustering gives a spectral gap.** Let `T` be a bounded symmetric operator on a complex inner product
space with `T Ω = Ω`, `‖Ω‖ = 1`. If for all `v` in a dense set the truncated matrix elements
`⟨v, T^k v⟩ - ⟨v, Ω⟩⟨Ω, v⟩` are `O(r^k)` (a constant depending on `v`), then `‖T w‖ ≤ r ‖w‖` for all
`w ⊥ Ω`: the spectrum of `T` on the orthogonal complement of the vacuum lies in `[-r, r]`. -/
theorem gap_of_decay (T : H →L[ℂ] H) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (Ω : H) (hΩ : ‖Ω‖ = 1) (hTΩ : T Ω = Ω) (D : Set H) (hD : Dense D) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ v ∈ D, ∃ C : ℝ, ∀ k : ℕ,
      ‖inner ℂ v ((⇑T)^[k] v) - inner ℂ v Ω * inner ℂ Ω v‖ ≤ C * r ^ k) :
    ∀ w : H, inner ℂ Ω w = 0 → ‖T w‖ ≤ r * ‖w‖ := by
  let Q : H → H := fun u => u - (inner ℂ Ω u : ℂ) • Ω
  have hQc : Continuous Q := by fun_prop
  have hiter : ∀ k : ℕ, (⇑T)^[k] Ω = Ω := fun k => Function.iterate_fixed hTΩ k
  have hTQ : ∀ (k : ℕ) (u : H), (⇑T)^[k] (Q u) = (⇑T)^[k] u - (inner ℂ Ω u : ℂ) • Ω := by
    intro k u
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, map_smul, hTΩ, ← Function.iterate_succ_apply' (⇑T)]
  have hΩΩ : inner ℂ Ω Ω = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hclosed : IsClosed {u : H | ‖T (Q u)‖ ≤ r * ‖Q u‖} :=
    isClosed_le (T.continuous.comp hQc).norm (continuous_const.mul hQc.norm)
  have hsub : D ⊆ {u : H | ‖T (Q u)‖ ≤ r * ‖Q u‖} := by
    intro v hv
    obtain ⟨C, hC⟩ := h v hv
    refine norm_apply_le_of_decay (⇑T) hT r hr (Q v) C fun k => ?_
    have e : inner ℂ (Q v) ((⇑T)^[k] (Q v)) =
        inner ℂ v ((⇑T)^[k] v) - inner ℂ v Ω * inner ℂ Ω v := by
      rw [hTQ]
      have h1 : inner ℂ Ω ((⇑T)^[k] v) = (inner ℂ Ω v : ℂ) := by
        rw [← symm_iterate (⇑T) hT, hiter]
      simp only [Q, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, hΩΩ,
        inner_conj_symm]
      ring
    rw [e]; exact hC k
  have hall : ∀ u : H, ‖T (Q u)‖ ≤ r * ‖Q u‖ := fun u =>
    (hclosed.closure_subset_iff.mpr hsub) (hD u)
  intro w hw
  have : Q w = w := by simp [Q, hw]
  have := hall w
  rwa [‹Q w = w›] at this

end Hilbert

/-! ## 3. The time reflection of the periodic lattice -/

section Reflection
variable {l : ℕ+}

instance neZero_side (l : ℕ+) : NeZero l.val := ⟨l.pos.ne'⟩

/-- The reflection of a site in the hyperplane `time = 0`: the last coordinate changes sign. -/
def reflSite (x : Site l) : Site l := fun a => if a = 3 then -x a else x a

theorem reflSite_reflSite (x : Site l) : reflSite (reflSite x) = x := by
  funext a; by_cases h : a = 3 <;> simp [reflSite, h]

theorem reflSite_add_space (x : Site l) (i : Axis) (hi : i ≠ 3) :
    reflSite (x + Pi.single i 1) = reflSite x + Pi.single i 1 := by
  funext a
  by_cases h : a = 3
  · subst h; simp [reflSite, Pi.single_eq_of_ne (Ne.symm hi)]
  · simp [reflSite, h]

theorem reflSite_add_time (x : Site l) :
    reflSite (x + Pi.single 3 1) = reflSite x - Pi.single 3 1 := by
  funext a
  by_cases h : a = 3
  · subst h; simp [reflSite]; ring
  · simp [reflSite, h]

/-- The reflection of a link: a spatial link is moved to the reflected site; a time link from `x` to
`x + e₄` goes to the link from `θx - e₄` to `θx` (the same unoriented link, reflected). -/
def reflLink (e : Link l) : Link l :=
  if e.2 = 3 then (reflSite e.1 - Pi.single 3 1, 3) else (reflSite e.1, e.2)

theorem reflLink_snd (e : Link l) : (reflLink e).2 = e.2 := by
  unfold reflLink; split_ifs with h <;> simp [h]

theorem reflLink_reflLink (e : Link l) : reflLink (reflLink e) = e := by
  obtain ⟨x, i⟩ := e
  by_cases h : i = 3
  · subst h
    have : reflSite (reflSite x - Pi.single 3 1) - Pi.single 3 1 = x := by
      funext a
      by_cases ha : a = 3
      · subst ha; simp [reflSite]
      · simp [reflSite, ha]
    simp [reflLink, this]
  · simp [reflLink, h, reflSite_reflSite]

def reflLinkEquiv : Link l ≃ Link l := Function.Involutive.toPerm reflLink reflLink_reflLink

/-- **The time reflection `θ` of a gauge field** (site reflection): spatial link variables are transported,
time link variables are transported and inverted (the reflected link is traversed backwards). -/
def reflect {g : GaugeGroup} (U : Configuration g l) : Configuration g l :=
  fun e => if e.2 = 3 then (U (reflLink e))⁻¹ else U (reflLink e)

theorem reflect_reflect {g : GaugeGroup} (U : Configuration g l) : reflect (reflect U) = U := by
  funext e
  by_cases h : e.2 = 3 <;> simp [reflect, h, reflLink_snd, reflLink_reflLink]

theorem reflect_measurable (g : GaugeGroup) (l : ℕ+) :
    Measurable (reflect : Configuration g l → Configuration g l) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e.2 = 3
  · simp only [reflect, if_pos h]; exact (measurable_pi_apply _).inv
  · simp only [reflect, if_neg h]; exact measurable_pi_apply _

/-- `θ` as a measurable equivalence (it is an involution). -/
def reflectEquiv (g : GaugeGroup) (l : ℕ+) : Configuration g l ≃ᵐ Configuration g l where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  measurable_toFun := reflect_measurable g l
  measurable_invFun := reflect_measurable g l

/-- The product measure is invariant under `θ` when the single-link measure is invariant under inversion
(as the Haar measure of a compact group is). -/
theorem reflect_preserving (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] :
    MeasurePreserving (reflect : Configuration g l → Configuration g l) (prior g l haar)
      (prior g l haar) := by
  refine ⟨reflect_measurable g l, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (reflect_measurable g l) (MeasurableSet.univ_pi hs)]
  have hpre : (reflect : Configuration g l → Configuration g l) ⁻¹' (Set.pi univ s) =
      Set.pi univ fun e => if e.2 = 3 then (s (reflLink e))⁻¹ else s (reflLink e) := by
    ext U
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro h e
      have := h (reflLink e)
      by_cases he : e.2 = 3
      · simpa [reflect, reflLink_snd, he, reflLink_reflLink] using this
      · simpa [reflect, reflLink_snd, he, reflLink_reflLink] using this
    · intro h e
      have := h (reflLink e)
      by_cases he : e.2 = 3
      · simpa [reflect, reflLink_snd, he, reflLink_reflLink] using this
      · simpa [reflect, reflLink_snd, he, reflLink_reflLink] using this
  rw [hpre, Measure.pi_pi]
  have h1 : ∀ e : Link l, haar (if e.2 = 3 then (s (reflLink e))⁻¹ else s (reflLink e)) =
      haar (s (reflLinkEquiv e)) := by
    intro e
    by_cases he : e.2 = 3
    · rw [if_pos he, Measure.measure_inv]; rfl
    · rw [if_neg he]; rfl
  simp only [h1]
  exact Equiv.prod_comp reflLinkEquiv fun e => haar (s e)

/-! ### The plaquettes under `θ` -/

theorem re_trace_inv {g : GaugeGroup} (u : g.image) : (u⁻¹).1.1.trace.re = u.1.1.trace.re := by
  have h : (u⁻¹).1.1 = star u.1.1 := rfl
  rw [h, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

theorem trace_mul_comm' {g : GaugeGroup} (u v : g.image) : (u * v).1.1.trace = (v * u).1.1.trace := by
  change (u.1.1 * v.1.1).trace = (v.1.1 * u.1.1).trace
  exact Matrix.trace_mul_comm _ _

theorem dir_fst_ne (d : Directions) : d.val.1 ≠ 3 :=
  Fin.ne_of_lt (lt_of_lt_of_le d.2 (Fin.le_last _))

/-- The reflection of a plaquette. -/
def reflPlaq (p : Plaq l) : Plaq l :=
  (if p.2.val.2 = 3 then reflSite p.1 - Pi.single 3 1 else reflSite p.1, p.2)

theorem reflPlaq_reflPlaq (p : Plaq l) : reflPlaq (reflPlaq p) = p := by
  obtain ⟨x, d⟩ := p
  by_cases h : d.val.2 = 3
  · have : reflSite (reflSite x - Pi.single 3 1) - Pi.single 3 1 = x := by
      funext a
      by_cases ha : a = 3
      · subst ha; simp [reflSite]
      · simp [reflSite, ha]
    simp [reflPlaq, h, this]
  · simp [reflPlaq, h, reflSite_reflSite]

def reflPlaqEquiv : Plaq l ≃ Plaq l := Function.Involutive.toPerm reflPlaq reflPlaq_reflPlaq

/-- The real trace of a plaquette of the reflected field is the real trace of the reflected plaquette. -/
theorem plaqTrace_reflect {g : GaugeGroup} (U : Configuration g l) (p : Plaq l) :
    plaqTrace (reflect U) p = plaqTrace U (reflPlaq p) := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hi : i ≠ 3 := dir_fst_ne ⟨(i, j), hij⟩
  by_cases hj : j = 3
  · subst hj
    have e1 : reflSite x - Pi.single 3 1 + Pi.single i 1 = reflSite x + Pi.single i 1 - Pi.single 3 1 := by
      abel
    have e2 : reflSite x - Pi.single 3 1 + Pi.single 3 1 = reflSite x := by abel
    unfold plaqTrace plaquette
    simp only [reflect, reflLink, reflPlaq, if_true, if_neg hi, reflSite_add_space x i hi,
      reflSite_add_time, e1, e2]
    congr 1
    set A := U (reflSite x, i)
    set B := U (reflSite x + Pi.single i 1 - Pi.single 3 1, 3)
    set C := U (reflSite x - Pi.single 3 1, i)
    set D := U (reflSite x - Pi.single 3 1, 3)
    have h1 : A * (B⁻¹ * (C⁻¹ * D⁻¹⁻¹)) = (D⁻¹ * (C * B * A⁻¹))⁻¹ := by group
    have h2 : C * (B * (A⁻¹ * D⁻¹)) = (C * B * A⁻¹) * D⁻¹ := by group
    rw [h1, h2, re_trace_inv, trace_mul_comm']
  · unfold plaqTrace plaquette
    have hj' : (j : Axis) ≠ 3 := hj
    simp only [reflect, reflLink, reflPlaq, if_neg hi, if_neg hj', reflSite_add_space x i hi,
      reflSite_add_space x j hj']

/-! ### The two halves of the energy -/

/-- The share of the plaquette `p` in the energy of the positive half `0 ≤ time ≤ m` (side `2m`): `1` inside,
`1/2` for the spatial plaquettes in the two reflection hyperplanes `time = 0` and `time = m`, `0` outside. -/
def halfCoeff (m : ℕ) (p : Plaq l) : ℝ :=
  if p.2.val.2 = 3 then (if (p.1 3).val < m then 1 else 0)
  else if (p.1 3).val = 0 ∨ (p.1 3).val = m then 1 / 2 else if (p.1 3).val < m then 1 else 0

/-- The energy of the positive half. -/
def halfEnergy {g : GaugeGroup} (m : ℕ) (U : Configuration g l) : ℝ :=
  ∑ p : Plaq l, halfCoeff m p * (1 - plaqTrace U p)

theorem val_neg_sub_one (a : ZMod l.val) : (-a - 1).val = l.val - 1 - a.val := by
  have ha := ZMod.val_lt a
  have h : -a - 1 = ((l.val - 1 - a.val : ℕ) : ZMod l.val) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp
    ring
  rw [h, ZMod.val_natCast_of_lt (by omega)]

theorem val_neg' (a : ZMod l.val) : (-a).val = if a.val = 0 then 0 else l.val - a.val := by
  rw [ZMod.neg_val]
  by_cases h : a = 0
  · simp [h]
  · have : a.val ≠ 0 := fun h0 => h ((ZMod.val_eq_zero a).mp h0)
    simp [h, this]

theorem halfCoeff_add {m : ℕ} (hl : l.val = 2 * m) (p : Plaq l) :
    halfCoeff m p + halfCoeff m (reflPlaq p) = 1 := by
  obtain ⟨x, d⟩ := p
  have ha := ZMod.val_lt (x 3)
  by_cases h : d.val.2 = 3
  · have e : (reflSite x - Pi.single 3 1 : Site l) 3 = -x 3 - 1 := by simp [reflSite]
    have hv := val_neg_sub_one (x 3)
    simp only [halfCoeff, reflPlaq, if_pos h, e, hv]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have e : (reflSite x : Site l) 3 = -x 3 := by simp [reflSite]
    have hv := val_neg' (x 3)
    simp only [halfCoeff, reflPlaq, if_neg h, e, hv]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- **The energy is the energy of the positive half plus its reflection.** -/
theorem wilsonEnergy_split {g : GaugeGroup} {m : ℕ} (hl : l.val = 2 * m) (U : Configuration g l) :
    wilsonEnergy U = halfEnergy m U + halfEnergy m (reflect U) := by
  have hE : wilsonEnergy U = ∑ p : Plaq l, (1 - plaqTrace U p) := rfl
  have h2 : halfEnergy m (reflect U) = ∑ p : Plaq l, halfCoeff m (reflPlaq p) * (1 - plaqTrace U p) := by
    unfold halfEnergy
    simp only [plaqTrace_reflect]
    rw [← Equiv.sum_comp reflPlaqEquiv fun p => halfCoeff m (reflPlaq p) * (1 - plaqTrace U p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    change _ = halfCoeff m (reflPlaq (reflPlaq p)) * _
    rw [reflPlaq_reflPlaq]
    rfl
  rw [hE, h2]
  unfold halfEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← add_mul, halfCoeff_add hl, one_mul]

theorem wilsonEnergy_reflect {g : GaugeGroup} {m : ℕ} (hl : l.val = 2 * m) (U : Configuration g l) :
    wilsonEnergy (reflect U) = wilsonEnergy U := by
  rw [wilsonEnergy_split hl, wilsonEnergy_split hl U, reflect_reflect, add_comm]

/-- The links of the positive half `0 ≤ time ≤ m`: spatial links at times `0, …, m`, time links starting at
times `0, …, m - 1`. -/
def posLinks (l : ℕ+) (m : ℕ) : Set (Link l) :=
  {e | if e.2 = 3 then (e.1 3).val < m else (e.1 3).val ≤ m}

/-- The spatial links in the two reflection hyperplanes `time = 0` and `time = m`. -/
def sliceLinks (l : ℕ+) (m : ℕ) : Set (Link l) :=
  {e | e.2 ≠ 3 ∧ ((e.1 3).val = 0 ∨ (e.1 3).val = m)}

/-- On the positive half, the reflection of a field is the field itself on the two reflection hyperplanes
and is determined by the field outside the positive half elsewhere. -/
theorem reflect_mix {g : GaugeGroup} {m : ℕ} (hl : l.val = 2 * m) (U V : Configuration g l) :
    ∀ e ∈ posLinks l m, reflect (mix (posLinks l m) U V) e = mix (sliceLinks l m) U (reflect V) e := by
  rintro ⟨x, i⟩ he
  have ha := ZMod.val_lt (x 3)
  simp only [posLinks, mem_setOf_eq] at he
  by_cases hi : i = 3
  · subst hi
    simp only [if_true] at he
    have e : (reflSite x - Pi.single 3 1 : Site l) 3 = -x 3 - 1 := by simp [reflSite]
    have hv := val_neg_sub_one (x 3)
    have hn : (reflSite x - Pi.single 3 1, (3 : Axis)) ∉ posLinks l m := by
      simp only [posLinks, mem_setOf_eq, if_true, e, hv]; omega
    have hs : ((x, 3) : Link l) ∉ sliceLinks l m := by simp [sliceLinks]
    simp only [reflect, reflLink, mix, if_true, if_neg hn, if_neg hs]
  · simp only [if_neg hi] at he
    have e : (reflSite x : Site l) 3 = -x 3 := by simp [reflSite]
    have hv := val_neg' (x 3)
    by_cases hs : ((x, i) : Link l) ∈ sliceLinks l m
    · have hs' : (x 3).val = 0 ∨ (x 3).val = m := hs.2
      have hfix : reflSite x = x := by
        funext a
        by_cases h3 : a = 3
        · subst h3
          rw [e]
          apply ZMod.val_injective
          rw [hv]; split_ifs <;> omega
        · simp [reflSite, h3]
      have hp : ((x, i) : Link l) ∈ posLinks l m := by
        simp only [posLinks, mem_setOf_eq, if_neg hi]; exact he
      simp only [reflect, reflLink, mix, if_neg hi, hfix, if_pos hp, if_pos hs]
    · have hs' : ¬ ((x 3).val = 0 ∨ (x 3).val = m) := fun h => hs ⟨hi, h⟩
      have hn : ((reflSite x, i) : Link l) ∉ posLinks l m := by
        simp only [posLinks, mem_setOf_eq, if_neg hi, e, hv]; split_ifs <;> omega
      simp only [reflect, reflLink, mix, if_neg hi, if_neg hn, if_neg hs]

theorem plaqTrace_congr {g : GaugeGroup} (U V : Configuration g l) (p : Plaq l)
    (h1 : U (p.1, p.2.val.1) = V (p.1, p.2.val.1))
    (h2 : U (p.1 + Pi.single p.2.val.1 1, p.2.val.2) = V (p.1 + Pi.single p.2.val.1 1, p.2.val.2))
    (h3 : U (p.1 + Pi.single p.2.val.2 1, p.2.val.1) = V (p.1 + Pi.single p.2.val.2 1, p.2.val.1))
    (h4 : U (p.1, p.2.val.2) = V (p.1, p.2.val.2)) : plaqTrace U p = plaqTrace V p := by
  unfold plaqTrace plaquette
  rw [h1, h2, h3, h4]

/-- The energy of the positive half depends only on the links of the positive half. -/
theorem halfEnergy_dependsOn {g : GaugeGroup} (m : ℕ) :
    DependsOn (halfEnergy m : Configuration g l → ℝ) (posLinks l m) := by
  intro U V h
  unfold halfEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : halfCoeff m p = 0
  · rw [hc, zero_mul, zero_mul]
  congr 2
  obtain ⟨x, d⟩ := p
  have hd1 : d.val.1 ≠ 3 := dir_fst_ne d
  have ha := ZMod.val_lt (x 3)
  have hone : ((1 : ZMod l.val)).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _
  have hadd := ZMod.val_add_le (x 3) 1
  by_cases hd2 : d.val.2 = 3
  · have hlt : (x 3).val < m := by
      by_contra hcon
      exact hc (by simp [halfCoeff, hd2, hcon])
    refine plaqTrace_congr U V (x, d) (h _ ?_) (h _ ?_) (h _ ?_) (h _ ?_)
    · simp only [posLinks, mem_setOf_eq, if_neg hd1]; omega
    · simp only [posLinks, mem_setOf_eq, if_pos hd2, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm hd1), add_zero]; exact hlt
    · simp only [posLinks, mem_setOf_eq, if_neg hd1, hd2, Pi.add_apply, Pi.single_eq_same]; omega
    · simp only [posLinks, mem_setOf_eq, if_pos hd2]; exact hlt
  · have hle : (x 3).val ≤ m := by
      by_contra hcon
      refine hc ?_
      have h1 : ¬ ((x 3).val = 0 ∨ (x 3).val = m) := by omega
      have h2 : ¬ (x 3).val < m := by omega
      simp only [halfCoeff, if_neg hd2, if_neg h1, if_neg h2]
    refine plaqTrace_congr U V (x, d) (h _ ?_) (h _ ?_) (h _ ?_) (h _ ?_)
    · simp only [posLinks, mem_setOf_eq, if_neg hd1]; exact hle
    · simp only [posLinks, mem_setOf_eq, if_neg hd2, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm hd1), add_zero]; exact hle
    · simp only [posLinks, mem_setOf_eq, if_neg hd1, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm hd2), add_zero]; exact hle
    · simp only [posLinks, mem_setOf_eq, if_neg hd2]; exact hle

end Reflection

/-! ## 4. Reflection positivity of the Wilson law -/

section WilsonRP
variable {l : ℕ+}

/-- The Boltzmann weight of the positive half. -/
def halfWeight {g : GaugeGroup} (β : ℝ) (m : ℕ) (U : Configuration g l) : ℝ :=
  Real.exp (-β * halfEnergy m U)

theorem weight_split {g : GaugeGroup} {m : ℕ} (hl : l.val = 2 * m) (β : ℝ) (U : Configuration g l) :
    weight β U = halfWeight β m (reflect U) * halfWeight β m U := by
  unfold weight halfWeight
  rw [wilsonEnergy_split hl, ← Real.exp_add]
  congr 1; ring

theorem halfCoeff_nonneg (m : ℕ) (p : Plaq l) : 0 ≤ halfCoeff m p := by
  unfold halfCoeff; split_ifs <;> norm_num

theorem halfCoeff_le_one (m : ℕ) (p : Plaq l) : halfCoeff m p ≤ 1 := by
  unfold halfCoeff; split_ifs <;> norm_num

theorem halfEnergy_abs_le {g : GaugeGroup} (m : ℕ) (U : Configuration g l) :
    |halfEnergy m U| ≤ 2 * Fintype.card (Plaq l) := by
  unfold halfEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ p : Plaq l, |halfCoeff m p * (1 - plaqTrace U p)| ≤ 2 := by
    intro p
    have h1 := abs_le.mp (plaqTrace_abs_le U p)
    rw [abs_mul, abs_of_nonneg (halfCoeff_nonneg m p)]
    have h2 : |1 - plaqTrace U p| ≤ 2 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    calc halfCoeff m p * |1 - plaqTrace U p| ≤ 1 * 2 :=
          mul_le_mul (halfCoeff_le_one m p) h2 (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  refine (Finset.sum_le_sum fun p _ => h p).trans ?_
  simp [mul_comm]

theorem halfWeight_le {g : GaugeGroup} (β : ℝ) (m : ℕ) (U : Configuration g l) :
    halfWeight β m U ≤ Real.exp (|β| * (2 * Fintype.card (Plaq l))) := by
  apply Real.exp_le_exp.mpr
  calc -β * halfEnergy m U ≤ |-β * halfEnergy m U| := le_abs_self _
    _ = |β| * |halfEnergy m U| := by rw [abs_mul, abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (halfEnergy_abs_le m U) (abs_nonneg _)

theorem halfWeight_measurable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (m : ℕ) :
    Measurable (halfWeight β m : Configuration g l → ℝ) := by
  have hc : Continuous (halfWeight β m : Configuration g l → ℝ) := by
    unfold halfWeight halfEnergy plaqTrace plaquette
    fun_prop
  exact hc.measurable

/-- **The reflection-positivity form** `⟨F, G⟩ = E[conj (F ∘ θ) · G]` of the Wilson law. -/
def rpForm (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    (F G : Configuration g l → ℂ) : ℂ :=
  ∫ U, conj (F (reflect U)) * G U ∂wilsonLaw g l β haar

/-- **The vector of an observable in the reflection-positivity Hilbert space**, realized inside
`L²(product measure)`: `Z^(-1/2) · E₀[exp (-β E₊) F | spatial links at times 0 and m]`, a function of the
spatial links in the two reflection hyperplanes. -/
def rpVec (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) (m : ℕ)
    (F : Configuration g l → ℂ) (U : Configuration g l) : ℂ :=
  ((Real.sqrt (partition g l β haar)⁻¹ : ℝ) : ℂ) *
    condOn haar (sliceLinks l m) (fun V => (halfWeight β m V : ℂ) * F V) U

theorem rpVec_dependsOn (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) (m : ℕ)
    (F : Configuration g l → ℂ) : DependsOn (rpVec g l β haar m F) (sliceLinks l m) := by
  intro U V h
  unfold rpVec
  rw [condOn_dependsOn haar (sliceLinks l m) _ h]

/-- **The reflection-positivity form is an `L²` inner product** (side `l = 2m`, every real `β`, single-link
measure invariant under inversion): for bounded measurable `F`, `G` depending on the links of the positive
half `0 ≤ time ≤ m`, `E[conj (F ∘ θ) · G] = ∫ conj (rpVec F) · rpVec G d(product measure)`. -/
theorem rpForm_eq (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {m : ℕ} (hl : l.val = 2 * m)
    (F G : Configuration g l → ℂ) (hF : Measurable F) (hG : Measurable G) (a b : ℝ)
    (bF : ∀ U, ‖F U‖ ≤ a) (bG : ∀ U, ‖G U‖ ≤ b)
    (dF : DependsOn F (posLinks l m)) (dG : DependsOn G (posLinks l m)) :
    rpForm g l β haar F G =
      ∫ U, conj (rpVec g l β haar m F U) * rpVec g l β haar m G U ∂prior g l haar := by
  have hZ := partition_pos g l β haar
  set W : ℝ := Real.exp (|β| * (2 * Fintype.card (Plaq l))) with hW
  let F' : Configuration g l → ℂ := fun V => (halfWeight β m V : ℂ) * F V
  let G' : Configuration g l → ℂ := fun V => (halfWeight β m V : ℂ) * G V
  have hbd : ∀ (H : Configuration g l → ℂ) (c : ℝ), (∀ U, ‖H U‖ ≤ c) →
      ∀ V, ‖(halfWeight β m V : ℂ) * H V‖ ≤ W * c := by
    intro H c hH V
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ halfWeight β m V from (Real.exp_pos _).le)]
    exact mul_le_mul (halfWeight_le β m V) (hH V) (norm_nonneg _) (Real.exp_pos _).le
  have hdep : ∀ (H : Configuration g l → ℂ), DependsOn H (posLinks l m) →
      DependsOn (fun V => (halfWeight β m V : ℂ) * H V) (posLinks l m) := by
    intro H hH U V h
    simp only [halfWeight]
    rw [hH h, halfEnergy_dependsOn m h]
  have hmeas : ∀ (H : Configuration g l → ℂ), Measurable H →
      Measurable fun V => (halfWeight β m V : ℂ) * H V := fun H hH =>
    (Complex.measurable_ofReal.comp (halfWeight_measurable g l β m)).mul hH
  have e : ∀ U, (weight β U : ℂ) * (conj (F (reflect U)) * G U) = conj (F' (reflect U)) * G' U := by
    intro U
    simp only [F', G', weight_split hl, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hs : ((Real.sqrt (partition g l β haar)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (partition g l β haar)⁻¹ : ℝ) : ℂ)
      = ((partition g l β haar : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hZ.le), Complex.ofReal_inv]
  unfold rpForm
  rw [integral_wilsonLaw]
  simp only [e]
  rw [rp_abstract haar reflect (reflect_preserving g l haar) (posLinks l m) (sliceLinks l m)
    (reflect_mix hl) F' G' (hmeas F hF) (hmeas G hG) (W * a) (W * b) (hbd F a bF) (hbd G b bG)
    (hdep F dF) (hdep G dG), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [rpVec, map_mul, Complex.conj_ofReal, ← hs]
  ring

/-- **Reflection positivity of the Wilson action** with respect to the time reflection `θ` through the
hyperplanes `time = 0` and `time = m` of the periodic lattice of side `2m`: `E[conj (F ∘ θ) · F] ≥ 0` for
every bounded measurable `F` of the links of the positive half. Every real `β`; any closed subgroup of
`U(n+1)`; any inversion-invariant single-link probability measure. -/
theorem reflection_positivity (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {m : ℕ} (hl : l.val = 2 * m)
    (F : Configuration g l → ℂ) (hF : Measurable F) (a : ℝ) (bF : ∀ U, ‖F U‖ ≤ a)
    (dF : DependsOn F (posLinks l m)) :
    ∃ r : ℝ, 0 ≤ r ∧ rpForm g l β haar F F = (r : ℂ) := by
  refine ⟨∫ U, ‖rpVec g l β haar m F U‖ ^ 2 ∂prior g l haar,
    integral_nonneg fun U => by positivity, ?_⟩
  rw [rpForm_eq g haar β hl F F hF hF a a bF bF dF dF]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := prior g l haar)
    (f := fun U => ‖rpVec g l β haar m F U‖ ^ 2))
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [Complex.conj_mul']
  push_cast
  rfl

/-- The form is Hermitian on the observables of the positive half. -/
theorem rpForm_conj (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {m : ℕ} (hl : l.val = 2 * m)
    (F G : Configuration g l → ℂ) (hF : Measurable F) (hG : Measurable G) (a b : ℝ)
    (bF : ∀ U, ‖F U‖ ≤ a) (bG : ∀ U, ‖G U‖ ≤ b)
    (dF : DependsOn F (posLinks l m)) (dG : DependsOn G (posLinks l m)) :
    rpForm g l β haar G F = conj (rpForm g l β haar F G) := by
  rw [rpForm_eq g haar β hl F G hF hG a b bF bG dF dG, rpForm_eq g haar β hl G F hG hF b a bG bF dG dF,
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [map_mul, Complex.conj_conj]
  ring

/-- The Wilson law is invariant under the time reflection. -/
theorem integral_wilsonLaw_reflect (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ) {m : ℕ} (hl : l.val = 2 * m)
    (F : Configuration g l → ℂ) :
    ∫ U, F (reflect U) ∂wilsonLaw g l β haar = ∫ U, F U ∂wilsonLaw g l β haar := by
  rw [integral_wilsonLaw, integral_wilsonLaw]
  congr 1
  have hp : MeasurePreserving (reflectEquiv g l) (prior g l haar) (prior g l haar) :=
    reflect_preserving g l haar
  rw [← hp.integral_comp' (fun U => (weight β U : ℂ) * F U)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have : weight β (reflect U) = weight β U := by
    unfold weight; rw [wilsonEnergy_reflect hl]
  change _ = (weight β (reflect U) : ℂ) * F (reflect U)
  rw [this]

end WilsonRP

/-! ## 5. Decay in the time separation: a lower bound for the mass -/

section Mass
variable {l : ℕ+}

/-- The distance of two sites in the time direction on the periodic lattice. -/
def timeDist (x y : Site l) : ℕ := (x 3 - y 3).valMinAbs.natAbs

theorem timeDist_le_siteDist (x y : Site l) : timeDist x y ≤ siteDist x y :=
  Finset.le_sup (f := fun a : Axis => (x a - y a).valMinAbs.natAbs) (Finset.mem_univ 3)

/-- Every end site of a link of `SA` is at time distance at least `t` from every end site of a link of `SB`. -/
def TimeSeparated (SA SB : Finset (Link l)) (t : ℕ) : Prop :=
  ∀ e ∈ SA, ∀ f ∈ SB, ∀ x ∈ linkSites e, ∀ y ∈ linkSites f, t ≤ timeDist x y

/-- **Exponential decay in the time separation**, uniformly in the side of the lattice, the group and the
single-link measure: `|⟨AB⟩ - ⟨A⟩⟨B⟩| ≤ K |SA| ‖A‖ ‖B‖ (cβ)^t` for `0 ≤ β ≤ β₀`, with `c β₀ < 1`. -/
theorem timeClustering : ∃ β₀ c K : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < K ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] (l : ℕ+) (β : ℝ),
      0 ≤ β → β ≤ β₀ →
      ∀ (SA SB : Finset (Link l)) (A B : Configuration g l → ℂ), Measurable A → Measurable B →
        DependsOn A (SA : Set (Link l)) → DependsOn B (SB : Set (Link l)) →
        ∀ a b : ℝ, (∀ U, ‖A U‖ ≤ a) → (∀ U, ‖B U‖ ≤ b) →
        ∀ t : ℕ, TimeSeparated SA SB t →
          ‖∫ U, A U * B U ∂wilsonLaw g l β haar -
              (∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar‖ ≤
            K * SA.card * a * b * (c * β) ^ t := by
  obtain ⟨β₀, c, K, hβ₀, hc, hK, h⟩ := strongCouplingClustering
  refine ⟨min β₀ (1 / (2 * c)), c, K, lt_min hβ₀ (by positivity), hc, hK, ?_, ?_⟩
  · calc c * min β₀ (1 / (2 * c)) ≤ c * (1 / (2 * c)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  · intro g haar _ l β hβ hβ' SA SB A B mA mB dA dB a b bA bB t ht
    exact h g haar l β hβ (hβ'.trans (min_le_left _ _)) SA SB A B mA mB dA dB a b bA bB t
      fun e he f hf x hx y hy => (ht e he f hf x hx y hy).trans (timeDist_le_siteDist x y)

/-- **The mass is at least `μ`**: connected correlations of bounded local observables decay at least like
`exp (-μ t)` in the time separation `t`, with a constant uniform in the side of the lattice (the two
supports and the observables are arbitrary; the constant is linear in the size of one support). -/
def MassAtLeast (g : GaugeGroup) (haar : Measure g.image) (β μ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ (l : ℕ+) (SA SB : Finset (Link l)) (A B : Configuration g l → ℂ),
    Measurable A → Measurable B →
    DependsOn A (SA : Set (Link l)) → DependsOn B (SB : Set (Link l)) →
    ∀ a b : ℝ, (∀ U, ‖A U‖ ≤ a) → (∀ U, ‖B U‖ ≤ b) →
    ∀ t : ℕ, TimeSeparated SA SB t →
      ‖∫ U, A U * B U ∂wilsonLaw g l β haar -
          (∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar‖ ≤
        K * SA.card * a * b * Real.exp (-μ * t)

/-- **Lower bound for the mass at strong coupling**: `m ≥ -log (cβ) > 0` for `0 < β ≤ β₀`, with `β₀`, `c`
independent of the group, the single-link measure and the volume. -/
theorem mass_lower_bound : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ),
      0 < β → β ≤ β₀ → 0 < -Real.log (c * β) ∧ MassAtLeast g haar β (-Real.log (c * β)) := by
  obtain ⟨β₀, c, K, hβ₀, hc, hK, hlt, h⟩ := timeClustering
  refine ⟨β₀, c, hβ₀, hc, hlt, fun g haar _ β hβ hβ' => ?_⟩
  have hpos : 0 < c * β := mul_pos hc hβ
  have hlt1 : c * β < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hβ' hc.le) hlt
  refine ⟨neg_pos.mpr (Real.log_neg hpos hlt1), K, ?_⟩
  intro l SA SB A B mA mB dA dB a b bA bB t ht
  have e : Real.exp (- -Real.log (c * β) * t) = (c * β) ^ t := by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hpos]
  rw [e]
  exact h g haar l β hβ.le hβ' SA SB A B mA mB dA dB a b bA bB t ht

end Mass

/-! ## 6. Time translation and the decay of the matrix elements of the transfer operator -/

section Translation
variable {l : ℕ+}

/-- Translation of a link by `k` units in the time direction. -/
def shiftLink (k : ℕ) (e : Link l) : Link l := (e.1 + Pi.single 3 (k : ZMod l.val), e.2)

def shiftLinkEquiv (k : ℕ) : Link l ≃ Link l :=
  (Equiv.addRight (Pi.single 3 (k : ZMod l.val) : Site l)).prodCongr (Equiv.refl Axis)

/-- Time translation of a field: `F ∘ timeShift k` is the observable `F` moved `k` units forward in time. -/
def timeShift {g : GaugeGroup} (k : ℕ) (U : Configuration g l) : Configuration g l :=
  fun e => U (shiftLink k e)

theorem timeShift_measurable (g : GaugeGroup) (l : ℕ+) (k : ℕ) :
    Measurable (timeShift k : Configuration g l → Configuration g l) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem timeShift_preserving (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (k : ℕ) :
    MeasurePreserving (timeShift k : Configuration g l → Configuration g l) (prior g l haar)
      (prior g l haar) := by
  refine ⟨timeShift_measurable g l k, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (timeShift_measurable g l k) (MeasurableSet.univ_pi hs)]
  have hpre : (timeShift k : Configuration g l → Configuration g l) ⁻¹' (Set.pi univ s) =
      Set.pi univ fun e => s ((shiftLinkEquiv k).symm e) := by
    ext U
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro h e
      have := h ((shiftLinkEquiv k).symm e)
      have e2 : shiftLink k ((shiftLinkEquiv k).symm e) = e := (shiftLinkEquiv k).apply_symm_apply e
      simpa [timeShift, e2] using this
    · intro h e
      have := h (shiftLink k e)
      have e2 : (shiftLinkEquiv k).symm (shiftLink k e) = e := (shiftLinkEquiv k).symm_apply_apply e
      simpa [timeShift, e2] using this
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp (shiftLinkEquiv k).symm fun e => haar (s e)

def shiftPlaqEquiv (k : ℕ) : Plaq l ≃ Plaq l :=
  (Equiv.addRight (Pi.single 3 (k : ZMod l.val) : Site l)).prodCongr (Equiv.refl Directions)

theorem plaqTrace_timeShift {g : GaugeGroup} (k : ℕ) (U : Configuration g l) (p : Plaq l) :
    plaqTrace (timeShift k U) p = plaqTrace U (shiftPlaqEquiv k p) := by
  obtain ⟨x, d⟩ := p
  have e1 : ∀ i : Axis, x + Pi.single i 1 + Pi.single 3 (k : ZMod l.val) =
      x + Pi.single 3 (k : ZMod l.val) + Pi.single i 1 := fun i => add_right_comm _ _ _
  unfold plaqTrace plaquette
  simp only [timeShift, shiftLink, e1]
  rfl

theorem wilsonEnergy_timeShift {g : GaugeGroup} (k : ℕ) (U : Configuration g l) :
    wilsonEnergy (timeShift k U) = wilsonEnergy U := by
  have hE : ∀ V : Configuration g l, wilsonEnergy V = ∑ p : Plaq l, (1 - plaqTrace V p) := fun _ => rfl
  rw [hE, hE]
  simp only [plaqTrace_timeShift]
  exact Equiv.sum_comp (shiftPlaqEquiv k) fun p => 1 - plaqTrace U p

/-- The Wilson law is invariant under time translations. -/
theorem integral_wilsonLaw_timeShift (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (β : ℝ) (k : ℕ) (G : Configuration g l → ℂ) (hG : Measurable G) :
    ∫ U, G (timeShift k U) ∂wilsonLaw g l β haar = ∫ U, G U ∂wilsonLaw g l β haar := by
  rw [integral_wilsonLaw, integral_wilsonLaw]
  congr 1
  have hp := timeShift_preserving g l haar k
  have h := integral_map (μ := prior g l haar) hp.measurable.aemeasurable
    (f := fun U => (weight β U : ℂ) * G U)
    ((Complex.measurable_ofReal.comp (weight_measurable g l β)).mul hG).aestronglyMeasurable
  rw [hp.map_eq] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have : weight β (timeShift k U) = weight β U := by
    unfold weight; rw [wilsonEnergy_timeShift]
  simp only [this]

/-- All end sites of the links of `S` have time coordinate in `{0, …, s}`. -/
def InSlab (s : ℕ) (S : Finset (Link l)) : Prop := ∀ e ∈ S, ∀ x ∈ linkSites e, (x 3).val ≤ s

theorem timeDist_refl_shift (x y : Site l) (s k : ℕ) (hx : (x 3).val ≤ s) (hy : (y 3).val ≤ s)
    (h : 2 * s + 2 * k ≤ l.val) :
    k ≤ timeDist (reflSite x) (y + Pi.single 3 (k : ZMod l.val)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  have e : (reflSite x) 3 - (y + Pi.single 3 (k : ZMod l.val) : Site l) 3 =
      -(((x 3).val + (y 3).val + k : ℕ) : ZMod l.val) := by
    simp [reflSite]; ring
  unfold timeDist
  rw [e, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt (by omega)]
  exact le_min (by omega) (by omega)

theorem linkSites_reflLink (e : Link l) : ∀ x' ∈ linkSites (reflLink e), ∃ x ∈ linkSites e, x' = reflSite x := by
  obtain ⟨x, i⟩ := e
  intro x' hx'
  by_cases hi : i = 3
  · subst hi
    simp only [reflLink, if_true, linkSites, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact ⟨x + Pi.single 3 1, by simp [linkSites], (reflSite_add_time x).symm⟩
    · exact ⟨x, by simp [linkSites], by abel⟩
  · simp only [reflLink, if_neg hi, linkSites, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact ⟨x, by simp [linkSites], rfl⟩
    · exact ⟨x + Pi.single i 1, by simp [linkSites], (reflSite_add_space x i hi).symm⟩

theorem linkSites_shiftLink (k : ℕ) (e : Link l) :
    ∀ y' ∈ linkSites (shiftLink k e), ∃ y ∈ linkSites e, y' = y + Pi.single 3 (k : ZMod l.val) := by
  obtain ⟨y, i⟩ := e
  intro y' hy'
  simp only [shiftLink, linkSites, Finset.mem_insert, Finset.mem_singleton] at hy'
  rcases hy' with rfl | rfl
  · exact ⟨y, by simp [linkSites], rfl⟩
  · exact ⟨y + Pi.single i 1, by simp [linkSites], add_right_comm _ _ _⟩

/-- **Decay of the matrix elements of the powers of the transfer operator.** In the reflection-positivity
form `⟨F, G⟩ = E[conj (F ∘ θ) G]`, time translation by `k` units plays the role of `T^k` and the constant
function that of the vacuum `Ω`. For `0 ≤ β ≤ β₀`, side `2m`, observables `F`, `G` of links in the slab
`0 ≤ time ≤ s`, and `s + k ≤ m`:
`|⟨F, T^k G⟩ - ⟨F, Ω⟩⟨Ω, G⟩| ≤ K |SF| ‖F‖ ‖G‖ (cβ)^k`, with `β₀, c, K` independent of everything. -/
theorem transfer_decay : ∃ β₀ c K : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < K ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
      (l : ℕ+) (m : ℕ), l.val = 2 * m → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      ∀ (s : ℕ) (SF SG : Finset (Link l)) (F G : Configuration g l → ℂ), Measurable F → Measurable G →
        DependsOn F (SF : Set (Link l)) → DependsOn G (SG : Set (Link l)) →
        InSlab s SF → InSlab s SG →
        ∀ a b : ℝ, (∀ U, ‖F U‖ ≤ a) → (∀ U, ‖G U‖ ≤ b) →
        ∀ k : ℕ, s + k ≤ m →
          ‖rpForm g l β haar F (G ∘ timeShift k) -
              conj (∫ U, F U ∂wilsonLaw g l β haar) * ∫ U, G U ∂wilsonLaw g l β haar‖ ≤
            K * SF.card * a * b * (c * β) ^ k := by
  obtain ⟨β₀, c, K, hβ₀, hc, hK, hlt, h⟩ := timeClustering
  refine ⟨β₀, c, K, hβ₀, hc, hK, hlt, ?_⟩
  intro g haar _ _ l m hl β hβ hβ' s SF SG F G mF mG dF dG sF sG a b bF bG k hk
  have mconj : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  have ha : 0 ≤ a := (norm_nonneg _).trans (bF fun _ => 1)
  have hb : 0 ≤ b := (norm_nonneg _).trans (bG fun _ => 1)
  have dA : DependsOn (fun U : Configuration g l => conj (F (reflect U)))
      ((SF.image reflLink : Finset (Link l)) : Set (Link l)) := by
    intro U V hUV
    have : F (reflect U) = F (reflect V) := dF fun e he => by
      have h1 := hUV (reflLink e) (by exact_mod_cast Finset.mem_image_of_mem reflLink he)
      simp only [reflect, h1]
    simp only [this]
  have dB : DependsOn (G ∘ timeShift k : Configuration g l → ℂ)
      ((SG.image (shiftLink k) : Finset (Link l)) : Set (Link l)) := by
    intro U V hUV
    exact dG fun e he => hUV (shiftLink k e) (by exact_mod_cast Finset.mem_image_of_mem _ he)
  have sep : TimeSeparated (SF.image reflLink) (SG.image (shiftLink k)) k := by
    intro e' he' f' hf' x' hx' y' hy'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨x, hx, rfl⟩ := linkSites_reflLink e x' hx'
    obtain ⟨y, hy, rfl⟩ := linkSites_shiftLink k f y' hy'
    exact timeDist_refl_shift x y s k (sF e he x hx) (sG f hf y hy) (by omega)
  have key := h g haar l β hβ hβ' (SF.image reflLink) (SG.image (shiftLink k))
    (fun U => conj (F (reflect U))) (G ∘ timeShift k) (mconj.comp (mF.comp (reflect_measurable g l)))
    (mG.comp (timeShift_measurable g l k)) dA dB a b
    (fun U => by rw [RCLike.norm_conj]; exact bF _) (fun U => bG _) k sep
  have e1 : ∫ U, conj (F (reflect U)) ∂wilsonLaw g l β haar =
      conj (∫ U, F U ∂wilsonLaw g l β haar) := by
    rw [← integral_wilsonLaw_reflect g haar β hl F, integral_conj]
  have e2 : ∫ U, (G ∘ timeShift k) U ∂wilsonLaw g l β haar = ∫ U, G U ∂wilsonLaw g l β haar :=
    integral_wilsonLaw_timeShift g haar β k G mG
  rw [e1, e2] at key
  refine key.trans ?_
  have hx : 0 ≤ (c * β) ^ k := pow_nonneg (mul_nonneg hc.le hβ) _
  have hcard : ((SF.image reflLink).card : ℝ) ≤ SF.card := by exact_mod_cast Finset.card_image_le
  gcongr

end Translation

/-! ### Symmetry of time translation in the reflection-positivity form (`T` is symmetric) -/

section Symmetry
variable {l : ℕ+}

theorem reflSite_add_single (x : Site l) (c : ZMod l.val) :
    reflSite (x + Pi.single 3 c) = reflSite x - Pi.single 3 c := by
  funext a
  by_cases h : a = 3
  · subst h; simp [reflSite]; ring
  · simp [reflSite, h]

/-- `τ_k θ τ_k = θ`: the reflection conjugates time translation into its inverse. -/
theorem timeShift_reflect_timeShift {g : GaugeGroup} (k : ℕ) (U : Configuration g l) :
    timeShift k (reflect (timeShift k U)) = reflect U := by
  funext e
  obtain ⟨x, i⟩ := e
  have e1 : reflSite x - Pi.single 3 (k : ZMod l.val) + Pi.single 3 (k : ZMod l.val) = reflSite x := by
    abel
  have e2 : reflSite x - Pi.single 3 (k : ZMod l.val) - Pi.single 3 1 + Pi.single 3 (k : ZMod l.val) =
      reflSite x - Pi.single 3 1 := by abel
  by_cases hi : i = 3
  · subst hi
    simp only [timeShift, shiftLink, reflect, reflLink, if_true, reflSite_add_single, e2]
  · simp only [timeShift, shiftLink, reflect, reflLink, if_neg hi, reflSite_add_single, e1]

/-- **Time translation is symmetric in the reflection-positivity form**: `⟨F, T^k G⟩ = ⟨T^k F, G⟩`
(every `β`, every side, every single-link probability measure; `F`, `G` measurable). -/
theorem rpForm_timeShift_symm (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (k : ℕ) (F G : Configuration g l → ℂ) (hF : Measurable F) (hG : Measurable G) :
    rpForm g l β haar F (G ∘ timeShift k) = rpForm g l β haar (F ∘ timeShift k) G := by
  have mconj : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  have h := integral_wilsonLaw_timeShift g haar β k
    (fun V : Configuration g l => conj (F (timeShift k (reflect V))) * G V)
    ((mconj.comp (hF.comp ((timeShift_measurable g l k).comp (reflect_measurable g l)))).mul hG)
  simp only [timeShift_reflect_timeShift] at h
  exact h

end Symmetry

/-! ## 7. The infinite-volume transfer operator: what is assumed, and the gap that follows -/

section InfiniteVolume

/-- A link of `ℤ⁴`. -/
abbrev ZLink := (Axis → ℤ) × Axis

/-- The link of the periodic lattice under a link of `ℤ⁴`. -/
def projLink (l : ℕ+) (e : ZLink) : Link l := (fun a => ((e.1 a : ℤ) : ZMod l.val), e.2)

/-- The periodic field on `ℤ⁴` of a field on the periodic lattice. -/
def unroll {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) : ZLink → g.image :=
  fun e => U (projLink l e)

/-- A local observable: a bounded measurable function of the link variables on a finite set of links of
`ℤ⁴`. It defines an observable on every periodic lattice (`onTorus`). -/
structure LocalObs (g : GaugeGroup) where
  supp : Finset ZLink
  fn : (ZLink → g.image) → ℂ
  measurable : Measurable fn
  dependsOn : DependsOn fn (supp : Set ZLink)
  bound : ℝ
  le_bound : ∀ U, ‖fn U‖ ≤ bound

namespace LocalObs
variable {g : GaugeGroup}

def onTorus (A : LocalObs g) (l : ℕ+) : Configuration g l → ℂ := fun U => A.fn (unroll U)

/-- The support lies in the slab `0 ≤ time ≤ s` (both ends of every link). -/
def InSlab (A : LocalObs g) (s : ℕ) : Prop :=
  ∀ e ∈ A.supp, 0 ≤ e.1 3 ∧ e.1 3 + (if e.2 = 3 then 1 else 0) ≤ s

/-- The constant observable `1`. -/
def one (g : GaugeGroup) : LocalObs g :=
  ⟨∅, fun _ => 1, measurable_const, fun _ _ _ => rfl, 1, fun _ => by simp⟩

theorem one_inSlab (g : GaugeGroup) (s : ℕ) : (one g).InSlab s := fun e he => by simp [one] at he

theorem onTorus_measurable (A : LocalObs g) (l : ℕ+) : Measurable (A.onTorus l) :=
  A.measurable.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem onTorus_dependsOn (A : LocalObs g) (l : ℕ+) :
    DependsOn (A.onTorus l) ((A.supp.image (projLink l) : Finset (Link l)) : Set (Link l)) := by
  intro U V h
  exact A.dependsOn fun e he => h (projLink l e) (by exact_mod_cast Finset.mem_image_of_mem _ he)

theorem onTorus_inSlab (A : LocalObs g) (l : ℕ+) (s : ℕ) (hs : A.InSlab s) (hl : s < l.val) :
    YangMills.Strong.InSlab s (A.supp.image (projLink l)) := by
  intro e' he' x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
  obtain ⟨h0, h1⟩ := hs e he
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [linkSites, projLink, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · have : (((e.1 3 : ℤ) : ZMod l.val)) = ((n : ℕ) : ZMod l.val) := by rw [hn]; simp
    simp only [this]
    rw [ZMod.val_natCast_of_lt (by split_ifs at h1 <;> omega)]
    split_ifs at h1 <;> omega
  · by_cases h3 : e.2 = 3
    · have : (((e.1 3 : ℤ) : ZMod l.val)) + 1 = ((n + 1 : ℕ) : ZMod l.val) := by rw [hn]; simp
      simp only [Pi.add_apply, h3, Pi.single_eq_same, this]
      rw [if_pos h3] at h1
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    · have : (((e.1 3 : ℤ) : ZMod l.val)) = ((n : ℕ) : ZMod l.val) := by rw [hn]; simp
      simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h3), add_zero, this]
      rw [if_neg h3] at h1
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega

end LocalObs

/-- **The infinite-volume transfer operator, as a hypothesis.** A Hilbert space `H` with a vacuum `Ω`, a
bounded symmetric operator `T` fixing `Ω`, and vectors `J A` of the local observables, such that the vectors
of the observables at nonnegative times are dense and the reflection-positivity forms on the periodic lattices
of side `2m` converge, as `m → ∞`, to the matrix elements of the powers of `T`:
`E_{2m}[conj (A ∘ θ) · (B shifted by k)] → ⟨J A, T^k J B⟩`.
Nothing in this file constructs it for `β > 0` (it requires the infinite-volume limit). -/
structure TransferLimit (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : H →L[ℂ] H
  Ω : H
  J : LocalObs g → H
  symm : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)
  norm_Ω : ‖Ω‖ = 1
  fixed : T Ω = Ω
  J_one : J (LocalObs.one g) = Ω
  dense : Dense (J '' {A | ∃ s, A.InSlab s})
  limit : ∀ (A B : LocalObs g) (s : ℕ), A.InSlab s → B.InSlab s → ∀ k : ℕ,
    Tendsto (fun m : ℕ+ => rpForm g (2 * m) β haar (A.onTorus (2 * m))
      (B.onTorus (2 * m) ∘ timeShift k)) atTop (𝓝 (inner ℂ (J A) ((⇑T)^[k] (J B))))

/-- **The spectral gap of the infinite-volume transfer operator, from clustering.** There are `β₀, c > 0`
with `c β₀ < 1` such that for every group, every inversion-invariant single-link probability measure and
`0 ≤ β ≤ β₀`: for EVERY infinite-volume transfer operator `(H, T, Ω, J)` in the sense of `TransferLimit`,
`‖T w‖ ≤ cβ ‖w‖` for all `w ⊥ Ω`. So the spectrum of `T` on the orthogonal complement of the vacuum lies in
`[-cβ, cβ]` (in `[0, cβ]` if `T ≥ 0`), the vacuum is the only invariant vector, and the mass gap is at
least `-log (cβ)`. -/
theorem transfer_gap_of_limit : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ c * β₀ < 1 ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
      (β : ℝ), 0 ≤ β → β ≤ β₀ →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : TransferLimit g haar β H),
        ∀ w : H, inner ℂ L.Ω w = 0 → ‖L.T w‖ ≤ c * β * ‖w‖ := by
  obtain ⟨β₀, c, K, hβ₀, hc, hK, hlt, h⟩ := transfer_decay
  refine ⟨β₀, c, hβ₀, hc, hlt, ?_⟩
  intro g haar _ _ β hβ hβ' H _ _ L
  refine gap_of_decay L.T L.symm L.Ω L.norm_Ω L.fixed _ L.dense (c * β) (mul_nonneg hc.le hβ) ?_
  rintro v ⟨A, ⟨s, hs⟩, rfl⟩
  refine ⟨K * A.supp.card * A.bound * A.bound, fun k => ?_⟩
  have hb : 0 ≤ A.bound := (norm_nonneg _).trans (A.le_bound fun _ => 1)
  -- the expectations converge to `⟨Ω, J A⟩`
  have lim0 : Tendsto (fun m : ℕ+ => ∫ U, A.onTorus (2 * m) U ∂wilsonLaw g (2 * m) β haar) atTop
      (𝓝 (inner ℂ L.Ω (L.J A))) := by
    have h1 := L.limit (LocalObs.one g) A s (LocalObs.one_inSlab g s) hs 0
    rw [L.J_one] at h1
    refine h1.congr fun m => ?_
    unfold rpForm
    have : ∀ U : Configuration g (2 * m),
        conj ((LocalObs.one g).onTorus (2 * m) (reflect U)) * (A.onTorus (2 * m) ∘ timeShift 0) U =
          A.onTorus (2 * m) (timeShift 0 U) := fun U => by simp [LocalObs.onTorus, LocalObs.one]
    simp only [this]
    exact integral_wilsonLaw_timeShift g haar β 0 _ (A.onTorus_measurable _)
  have lim1 := L.limit A A s hs hs k
  have lim2 : Tendsto (fun m : ℕ+ =>
      rpForm g (2 * m) β haar (A.onTorus (2 * m)) (A.onTorus (2 * m) ∘ timeShift k) -
        conj (∫ U, A.onTorus (2 * m) U ∂wilsonLaw g (2 * m) β haar) *
          ∫ U, A.onTorus (2 * m) U ∂wilsonLaw g (2 * m) β haar) atTop
      (𝓝 (inner ℂ (L.J A) ((⇑L.T)^[k] (L.J A)) - inner ℂ (L.J A) L.Ω * inner ℂ L.Ω (L.J A))) := by
    refine lim1.sub (Tendsto.mul ?_ lim0)
    have := (Complex.continuous_conj.tendsto _).comp lim0
    rw [inner_conj_symm] at this
    exact this
  refine le_of_tendsto lim2.norm ?_
  filter_upwards [eventually_ge_atTop (⟨s + k + 1, Nat.succ_pos _⟩ : ℕ+)] with m hm
  have hm' : s + k + 1 ≤ m.val := hm
  have hl : ((2 * m : ℕ+)).val = 2 * m.val := rfl
  have key := h g haar (2 * m) m.val hl β hβ hβ' s (A.supp.image (projLink (2 * m)))
    (A.supp.image (projLink (2 * m))) (A.onTorus (2 * m)) (A.onTorus (2 * m))
    (A.onTorus_measurable _) (A.onTorus_measurable _) (A.onTorus_dependsOn _) (A.onTorus_dependsOn _)
    (A.onTorus_inSlab _ s hs (by rw [hl]; omega)) (A.onTorus_inSlab _ s hs (by rw [hl]; omega))
    A.bound A.bound (fun U => A.le_bound _) (fun U => A.le_bound _) k (by omega)
  refine key.trans ?_
  have hx : 0 ≤ (c * β) ^ k := pow_nonneg (mul_nonneg hc.le hβ) _
  have hcard : ((A.supp.image (projLink (2 * m))).card : ℝ) ≤ A.supp.card := by
    exact_mod_cast Finset.card_image_le
  gcongr

/-! ### Statements not proved here -/

/-- **Target: existence of the infinite-volume transfer operator at strong coupling**, positive and of norm
at most one. Needs the infinite-volume limit of the expectations (convergent cluster expansion) and, for
`0 ≤ T`, reflection positivity with respect to the hyperplane through the midpoints of the time links. `β₀` is
uniform in the group because the action is normalized by `1/(n+1)`; reference: Osterwalder–Seiler 1978, Seiler
LNP 159 (1982). -/
def StrongCouplingTransferOperator : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
      (β : ℝ), 0 ≤ β → β ≤ β₀ →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (L : TransferLimit g haar β H), (∀ x : H, 0 ≤ (inner ℂ x (L.T x)).re) ∧ ‖L.T‖ ≤ 1

/-- The reflection through the hyperplane `time = 1/2` (through the midpoints of the time links from time `0`
to time `1`): sites at time `t` go to time `1 - t`. -/
def linkReflect {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) : Configuration g l :=
  reflect (timeShift 1 U)

/-- The links with both ends at times `1, …, m`. -/
def posLinks' (l : ℕ+) (m : ℕ) : Set (Link l) :=
  {e | 1 ≤ (e.1 3).val ∧ if e.2 = 3 then (e.1 3).val < m else (e.1 3).val ≤ m}

/-- **Target: reflection positivity with respect to the link hyperplane** (Osterwalder–Seiler 1978; holds for all
bounded measurable `F` of the open half, gauge invariance not needed, since `F` does not involve the crossing time
links), for `β ≥ 0`
and the Haar measure: `E[conj (F ∘ θ') F] ≥ 0` for `F` a function of the links with both ends at times
`1, …, m`, side `2m`. By `linkReflect_form` this is `⟨F₀, T F₀⟩ ≥ 0` for `F₀` supported at times `0, …, m - 1`
(`F = F₀ ∘ timeShift 1`): the transfer operator is positive. Not proved here. -/
def LinkReflectionPositivity : Prop :=
  ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (l : ℕ+) (m : ℕ), l.val = 2 * m → ∀ β : ℝ, 0 ≤ β →
    ∀ (F : Configuration g l → ℂ), Measurable F → (∃ a : ℝ, ∀ U, ‖F U‖ ≤ a) →
      DependsOn F (posLinks' l m) →
      ∃ r : ℝ, 0 ≤ r ∧ ∫ U, conj (F (linkReflect U)) * F U ∂wilsonLaw g l β haar = (r : ℂ)

/-- The link-reflection form of `F₀` moved one unit forward is the matrix element `⟨F₀, T F₀⟩`. -/
theorem linkReflect_form (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    (F₀ : Configuration g l → ℂ) :
    ∫ U, conj ((F₀ ∘ timeShift 1) (linkReflect U)) * (F₀ ∘ timeShift 1) U ∂wilsonLaw g l β haar =
      rpForm g l β haar F₀ (F₀ ∘ timeShift 1) := by
  simp only [Function.comp, linkReflect, timeShift_reflect_timeShift]
  rfl

end InfiniteVolume

end YangMills.Strong

#print axioms YangMills.Strong.rp_abstract
#print axioms YangMills.Strong.gap_of_decay
#print axioms YangMills.Strong.rpForm_eq
#print axioms YangMills.Strong.reflection_positivity
#print axioms YangMills.Strong.rpForm_conj
#print axioms YangMills.Strong.integral_wilsonLaw_reflect
#print axioms YangMills.Strong.integral_wilsonLaw_timeShift
#print axioms YangMills.Strong.rpForm_timeShift_symm
#print axioms YangMills.Strong.timeClustering
#print axioms YangMills.Strong.mass_lower_bound
#print axioms YangMills.Strong.transfer_decay
#print axioms YangMills.Strong.transfer_gap_of_limit
