-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/OrderOfLimits.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Controls.TrivialAndFreeFail
import YangMillsTarget.Controls.Support.ConstantLimit

/-! # Controls for the order of limits in Part B

Part B of `IsYangMills` (`WilsonLatticeOrigin.Valid`) accepts the lattice limit in either of two orders (`LimitOrder`):
torus first (mesh limit on each fixed torus, then every volume) or volume first (every volume at each spacing,
then every spacing), one order for every clause. Controls for `WilsonFamily.ConvergesVolumeFirst`, `LimitOrder`,
`WilsonFamily.ConvergesIn` (`YangMillsTarget.WilsonLattice`) and `WilsonLatticeOrigin.ValidIn`, `WilsonLatticeOrigin.Valid`
(`YangMillsTarget.Statement`). Nothing here changes those statements.

**(a) Sanity.**
* `convergesIn_torusFirst`, `convergesIn_volumeFirst`: `ConvergesIn .torusFirst = Converges id` and
  `ConvergesIn .volumeFirst = ConvergesVolumeFirst` (`rfl`).
* `ValidTorusOnly` is Part B with the torus-first order only (an earlier, stronger version of the statement,
  verbatim; its `closed` has no reflection-pairing hypothesis); `validIn_torusFirst_of_torusOnly`:
  `ValidTorusOnly → ValidIn .torusFirst` (the converse is not claimed: `closed` now assumes more); `valid_of_torusOnly`: the
  torus-only Part B implies Part B; `valid_iff`: `Valid ↔ ValidIn .torusFirst ∨ ValidIn .volumeFirst`;
  `IsYangMillsTorusOnly` (the torus-only statement) and `isYangMills_of_torusOnly`, `millennium_of_torusOnly`: it
  implies the present one.

**(b) Mutants.** Families of the shape of Part B's `WilsonLatticeOrigin.wilson` (spacing `1/(N+1)`, torus side `p+1`,
`β = 0`), whose single token is the CONSTANT loop polynomial (one term, empty loop list) with coefficient
`a N p` (volume-dependent coefficients, as `singleVol`/`extendedVol` allow):
* `ConvergesVolumeFirstAlong C vol` (infinite volume along a volume subsequence `vol`):
  `volumeAlong_id` (`vol = id` is the real clause); `volumeSubsequence_mutant`: with `a N p = [p even]`, the
  family converges along the even volumes (`vol k = 2k`, limit `1`) but `ConvergesVolumeFirst` fails for EVERY
  candidate limit.
* `ConvergesVolumeFirstSpacingAlong C sp` (mesh limit along a spacing subsequence): `spacingAlong_id`;
  `spacingSubsequence_mutant`: with `a N p = [N even]`, it holds along the even spacings but
  `ConvergesVolumeFirst` fails for every candidate limit.
* Mixing orders: `ValidIn o` has ONE parameter `o` used by all four clauses, so a mixed form (fields in one order,
  `closed` in the other) is not an instance of `Valid` (`valid_iff`). `orders_differ` shows that the orders are
  not interchangeable: with `a N p = [p ≤ N]` the family converges torus-first to `1` and volume-first to `0`
  (at every `n ≥ 1`), and each of these limits is the only continuous one in its order (`unique_torusFirst`,
  `unique_volumeFirst`). So a mixed clause would be a different statement.

**(c) Gauge-blind controls in the volume-first order.**
* `constant_convergesVF`, `constant_limitVF`: the analogues of `Controls.constant_converges` /
  `constant_limit` for `ConvergesVolumeFirst`. The key step: at a fixed spacing, the Riemann sum of a test
  function does not depend on the torus once the test function fits (`rsum_indep`).
* `blind_not_validIn`: a lattice origin whose insertions ignore the gauge field (constants `c v`) is not
  `ValidIn o`, in EITHER order, for any candidate meeting Parts A and C of `IsYangMills` (simple `g`): the limit
  forces products of constants, hence (multilinearity, spanning fields) vanishing connected two-point functions
  of every field (`connected_zero_of_products`), which Part C's trace law excludes
  (`Controls.not_of_connected_zero`).

**(d) Controls recommended by an adversarial review** (review notes in `notes/`).
* `orders_differ_converse`: the converse of `orders_differ` (coefficient `[N ≤ p]`: volume first `1`, torus first `∏ 0`,
  each the unique continuous limit in its order), so neither order's limit determines the other's.
* Finitely many spacings, for any Part-B-shaped family (`WilsonLatticeOrigin.wilson`, any loop polynomials, spacings,
  couplings): `convergesTF_congr_finite` (torus first: an iff, same limit); `convergesVF_congr_finite` (volume
  first: preserved with the same limit PROVIDED the changed family has an infinite-volume limit at each changed
  spacing); `convergesVF_congr_needs_limit`: that proviso cannot be dropped (changing the coefficient `1` at ONE
  spacing to `[p even]` keeps torus-first convergence and kills volume-first convergence for every candidate
  limit). For constant insertions (`cwil`) the proviso holds when the changed coefficients converge in the volume:
  `convergesVF_congr_finite_cwil`.
* `convergesVF_coeff_limit` (R3): constant insertions with `a N p v → ainf N v` as `p → ∞` have exactly the
  volume-first limits of the coefficients `ainf`; `convergesVF_coeff_limit_const` extends `constant_convergesVF`.

**(e) Mixed orders (mutant).** `ValidMixed o₁ o₂` (fields in `o₁`, `closed` in `o₂`) is NOT the statement;
`validMixed_self`: its diagonal is `ValidIn`.

Uses only the package's definitions and Mathlib. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.OrderOfLimits
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators Pointwise Matrix

/-! ## (a) Sanity -/

theorem convergesIn_torusFirst {g : GaugeGroup} (C : WilsonFamily g) :
    C.ConvergesIn .torusFirst = C.Converges id := rfl

theorem convergesIn_volumeFirst {g : GaugeGroup} (C : WilsonFamily g) :
    C.ConvergesIn .volumeFirst = C.ConvergesVolumeFirst := rfl

section torusOnly
variable {g : GaugeGroup} {T : QFTCandidate} (R : WilsonLatticeOrigin g T)

/-- Part B with the torus-first order only: the earlier version of Part B, verbatim. -/
structure ValidTorusOnly : Prop where
  spans : Submodule.span ℂ (Set.range R.field) = ⊤
  twoLoop : TwoLoopRunning R.family
  converges : R.family.Converges id (fun v => T.schwinger (R.field ∘ v))
  closed : ∀ (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) (U : {n : ℕ} → (Fin n → Unit) → Points n → ℂ),
    (R.single P c).Converges id U →
    ∃ (ℓ : T.labels.carrier) (c' : (N p : ℕ) → Fin P.terms → ℂ),
      (R.singleVol P c').Converges id U ∧
      (R.extendedVol P c').Converges id (fun v => T.schwinger (fun k => (v k).elim ℓ R.field))

theorem validIn_torusFirst_of_torusOnly (h : ValidTorusOnly R) : R.ValidIn .torusFirst :=
  ⟨h.spans, h.twoLoop, h.converges, fun P c U hU _ => h.closed P c U hU⟩

theorem valid_of_torusOnly (h : ValidTorusOnly R) : R.Valid :=
  ⟨.torusFirst, validIn_torusFirst_of_torusOnly R h⟩

theorem valid_iff : R.Valid ↔ R.ValidIn .torusFirst ∨ R.ValidIn .volumeFirst := by
  constructor
  · rintro ⟨o, h⟩
    cases o
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

end torusOnly

/-- `IsYangMills` with Part B in the torus-first order only (the earlier version; v6: with v6's choice of
representation, so that only the order of limits differs). -/
structure IsYangMillsTorusOnly (g : GaugeGroup) (T : QFTCandidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ g' : GaugeGroup, Nonempty (g.image ≃ₜ* g'.image) ∧ g'.TraceSeesAutomorphisms ∧
    ∃ R : WilsonLatticeOrigin g' T, ValidTorusOnly R
  physics : T.StressAndInteraction g

theorem isYangMills_of_torusOnly (g : GaugeGroup) (T : QFTCandidate) (h : IsYangMillsTorusOnly g T) :
    IsYangMills g T := by
  obtain ⟨g', he, hadm, R, hR⟩ := h.lattice
  exact ⟨h.qft, ⟨g', he, hadm, R, valid_of_torusOnly R hR⟩, h.physics⟩

/-- The Millennium problem with the torus-first-only `IsYangMillsTorusOnly`. -/
def MillenniumTorusOnly : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image →
    ∃ T : QFTCandidate, IsYangMillsTorusOnly g T ∧ T.MassGap

theorem millennium_of_torusOnly (h : MillenniumTorusOnly) : MillenniumYangMills := by
  intro g hg hc
  obtain ⟨T, hT, hgap⟩ := h g hg hc
  exact ⟨T, isYangMills_of_torusOnly g T hT, hgap⟩

/-! ## Riemann sums do not depend on the torus once the test function fits -/

section riemann
variable {g : GaugeGroup}

/-- The Riemann sum (without the volume element) of a test function on torus `p` at spacing `N`. -/
def rsum (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (t : WilsonFamily.SeparatedTest n) : ℂ :=
  ∑ x : Fin n → Site (C.period p * C.denominator N), t (WithLp.toLp 2 fun i => C.place N p (x i))

/-- The Riemann sum with the volume element. -/
def rsumM (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (t : WilsonFamily.SeparatedTest n) : ℂ :=
  (C.mesh N : ℂ) ^ (4 * n) * rsum C N p t

/-- The lattice `D⁻¹ ℤ^{4n}`. -/
abbrev lat (n : ℕ) (D : ℕ+) : Set (Fin n × Fin 4 → ℝ) :=
  ((D.val : ℝ))⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n × Fin 4))) : Set (Fin n × Fin 4 → ℝ))

theorem lattice_sum_c (n : ℕ) (P D : ℕ+) (F : (Fin n × Fin 4 → ℝ) → ℂ) :
    ∑' z : ↥(Controls.cube n P ∩ lat n D), F z =
      ∑ x : Fin n → Fin 4 → ZMod (P * D).val, F (Controls.pt n P D x) := by
  rw [← (Equiv.ofBijective _ (Controls.pt_bijective n P D)).tsum_eq, tsum_fintype]
  rfl

theorem rsum_eq_tsum (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (t : WilsonFamily.SeparatedTest n)
    (hp : C.suitable p t) :
    rsum C N p t = ∑' y, (lat n (C.denominator N)).indicator (fun y => t (Controls.unflat n y)) y := by
  have hzero : ∀ y, y ∉ Controls.cube n (C.period p) → t (Controls.unflat n y) = 0 := fun y hy => by
    by_contra h0
    have hmem := hp (subset_tsupport _ h0)
    exact hy fun j _ => ⟨(hmem j.1 j.2).1, (hmem j.1 j.2).2.le⟩
  have h1 : rsum C N p t = ∑ x : Fin n → Fin 4 → ZMod (C.period p * C.denominator N).val,
      (fun y => t (Controls.unflat n y)) (Controls.pt n (C.period p) (C.denominator N) x) := rfl
  rw [h1, ← lattice_sum_c n (C.period p) (C.denominator N) (fun y => t (Controls.unflat n y)),
    tsum_subtype (Controls.cube n (C.period p) ∩ lat n (C.denominator N)) (fun y => t (Controls.unflat n y))]
  congr 1
  funext y
  by_cases hc : y ∈ Controls.cube n (C.period p)
  · by_cases hl : y ∈ lat n (C.denominator N)
    · simp [hc, hl]
    · simp [hc, hl]
  · by_cases hl : y ∈ lat n (C.denominator N)
    · simp [hc, hl, hzero y hc]
    · simp [hc, hl]

theorem rsum_indep (C : WilsonFamily g) (N p q : ℕ) {n : ℕ} (t : WilsonFamily.SeparatedTest n)
    (hp : C.suitable p t) (hq : C.suitable q t) : rsum C N p t = rsum C N q t := by
  rw [rsum_eq_tsum C N p t hp, rsum_eq_tsum C N q t hq]

theorem exists_suitable (C : WilsonFamily g) {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∃ P0 : ℕ, ∀ p, P0 ≤ p → C.suitable p t :=
  eventually_atTop.1 (Controls.eventually_suitable C id strictMono_id t)

theorem rsumM_tendsto (C : WilsonFamily g) {n : ℕ} (t : WilsonFamily.SeparatedTest n) (P0 : ℕ)
    (hP0 : C.suitable P0 t) : Tendsto (fun N => rsumM C N P0 t) atTop (𝓝 (∫ x, t x)) :=
  Controls.riemann_test C t P0 hP0

theorem finiteMoment_const' (C : WilsonFamily g) (c : ℕ → ℕ → C.Token → ℂ)
    (hins : ∀ N p v x U, C.insertion N p v x U = c N p v) (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N)) :
    C.finiteMoment N p v x = ∏ i, c N p (v i) := by
  haveI := C.probability
  haveI := Controls.wilsonLaw_prob g (C.period p * C.denominator N) (C.beta N p) C.haar
  unfold WilsonFamily.finiteMoment
  simp only [hins]
  simp

theorem smear_const' (C : WilsonFamily g) (c : ℕ → ℕ → C.Token → ℂ)
    (hins : ∀ N p v x U, C.insertion N p v x U = c N p v) (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest n) :
    C.smear N p v t = (∏ i, c N p (v i)) * rsumM C N p t := by
  unfold WilsonFamily.smear rsumM rsum
  simp only [finiteMoment_const' C c hins]
  rw [← Finset.sum_mul]
  ring

/-- Past a volume where the test function fits, the smeared moment of constant insertions is the product of the
constants times the (volume-independent) Riemann sum. -/
theorem smear_ge (C : WilsonFamily g) (c : ℕ → ℕ → C.Token → ℂ)
    (hins : ∀ N p v x U, C.insertion N p v x U = c N p v) {n : ℕ} (v : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest n) (P0 : ℕ) (hP0 : ∀ p, P0 ≤ p → C.suitable p t) (N p : ℕ)
    (hp : P0 ≤ p) : C.smear N p v t = (∏ i, c N p (v i)) * rsumM C N P0 t := by
  rw [smear_const' C c hins, rsumM, rsumM, rsum_indep C N p P0 t (hP0 p hp) (hP0 P0 le_rfl)]

end riemann

/-! ## Uniqueness of limits in each order -/

/-- Two functions, continuous on separated configurations, with the same integrals against every test function,
agree there (the argument of `ConstantLimit.constant_limit`). -/
theorem eq_of_integrals {n : ℕ} (f k : Points n → ℂ)
    (hf : ContinuousOn f (WilsonFamily.separated n)) (hk : ContinuousOn k (WilsonFamily.separated n))
    (key : ∀ t : WilsonFamily.SeparatedTest n, ∫ y, t y * f y = ∫ y, t y * k y) :
    ∀ x ∈ WilsonFamily.separated n, f x = k x := by
  intro x hx
  have hU : IsOpen (WilsonFamily.separated n : Set (Points n)) := (WilsonFamily.separated n).isOpen
  have hd : ContinuousOn (fun y => f y - k y) (WilsonFamily.separated n) := hf.sub hk
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hd.locallyIntegrableOn hU.measurableSet) (by
      intro φ hφ hφc hφs
      let t : WilsonFamily.SeparatedTest n :=
        ⟨fun y => (φ y : ℂ), Complex.ofRealCLM.contDiff.comp hφ, hφc.comp_left Complex.ofReal_zero,
          (closure_mono (Function.support_comp_subset Complex.ofReal_zero φ)).trans hφs⟩
      have e : ∫ y, (φ y : ℂ) * f y = ∫ y, (φ y : ℂ) * k y := key t
      have integ : ∀ h : Points n → ℂ, ContinuousOn h (WilsonFamily.separated n) →
          Integrable (fun y => (φ y : ℂ) * h y) := by
        intro h hh
        have hc1 : Continuous (fun y => (φ y : ℂ) * h y) := by
          refine continuous_of_tsupport fun y hy => ?_
          have hy' : y ∈ (WilsonFamily.separated n : Set (Points n)) :=
            hφs ((tsupport_mul_subset_left (f := fun y => (φ y : ℂ)) (g := h)).trans
              (closure_mono (Function.support_comp_subset Complex.ofReal_zero φ)) hy)
          exact ((Complex.continuous_ofReal.comp hφ.continuous).continuousOn.mul hh).continuousAt
            (hU.mem_nhds hy')
        exact hc1.integrable_of_hasCompactSupport
          (HasCompactSupport.mul_right (hφc.comp_left Complex.ofReal_zero))
      calc ∫ y, φ y • (f y - k y) = ∫ y, ((φ y : ℂ) * f y - (φ y : ℂ) * k y) := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp [Complex.real_smul, mul_sub]
        _ = (∫ y, (φ y : ℂ) * f y) - ∫ y, (φ y : ℂ) * k y := integral_sub (integ f hf) (integ k hk)
        _ = 0 := by rw [e, sub_self])
  have h2 : (fun y => f y - k y) =ᵐ[volume.restrict (WilsonFamily.separated n : Set (Points n))]
      fun _ => (0 : ℂ) := by
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    exact hae
  have h3 := Measure.eqOn_open_of_ae_eq h2 hU hd continuousOn_const hx
  exact sub_eq_zero.mp h3

/-- Torus-first limits that are continuous on separated configurations are unique there. -/
theorem unique_torusFirst {g : GaugeGroup} (C : WilsonFamily g) (u u' : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ)
    (h : C.ConvergesIn .torusFirst u) (h' : C.ConvergesIn .torusFirst u')
    (hc : ∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u v) (WilsonFamily.separated n))
    (hc' : ∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u' v) (WilsonFamily.separated n)) :
    ∀ (n : ℕ) (v : Fin n → C.Token) (x : Points n), x ∈ WilsonFamily.separated n → u v x = u' v x := by
  intro n v
  refine eq_of_integrals (u v) (u' v) (hc n v) (hc' n v) fun t => ?_
  obtain ⟨hs1, row1, h1, l1⟩ := h n v t
  obtain ⟨-, row2, h2, l2⟩ := h' n v t
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [hs1] with k hk
  exact tendsto_nhds_unique (h2 _ hk) (h1 _ hk)

/-- Volume-first limits that are continuous on separated configurations are unique there. -/
theorem unique_volumeFirst {g : GaugeGroup} (C : WilsonFamily g)
    (u u' : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ)
    (h : C.ConvergesIn .volumeFirst u) (h' : C.ConvergesIn .volumeFirst u')
    (hc : ∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u v) (WilsonFamily.separated n))
    (hc' : ∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u' v) (WilsonFamily.separated n)) :
    ∀ (n : ℕ) (v : Fin n → C.Token) (x : Points n), x ∈ WilsonFamily.separated n → u v x = u' v x := by
  intro n v
  refine eq_of_integrals (u v) (u' v) (hc n v) (hc' n v) fun t => ?_
  obtain ⟨-, col1, h1, l1⟩ := h n v t
  obtain ⟨-, col2, h2, l2⟩ := h' n v t
  have e : col1 = col2 := funext fun N => tendsto_nhds_unique (h1 N) (h2 N)
  rw [e] at l1
  exact tendsto_nhds_unique l1 l2

/-! ## (c) Constant insertions, volume first -/

/-- Constant insertions converge, volume first, to the product of the constants. -/
theorem constant_convergesVF {g : GaugeGroup} (C : WilsonFamily g) (c : C.Token → ℂ)
    (hins : ∀ N p v x U, C.insertion N p v x U = c v) :
    C.ConvergesVolumeFirst (fun {n} v _ => ∏ i : Fin n, c (v i)) := by
  intro n v t
  obtain ⟨P0, hP0⟩ := exists_suitable C t
  refine ⟨Controls.eventually_suitable C id strictMono_id t, fun N => (∏ i, c (v i)) * rsumM C N P0 t, ?_, ?_⟩
  · intro N
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop P0] with p hp
    rw [smear_ge C (fun _ _ => c) (fun N p v x U => hins N p v x U) v t P0 hP0 N p hp]
  · have e : ∫ x, t x * (∏ i, c (v i)) = (∏ i, c (v i)) * ∫ x, t x := by
      rw [integral_mul_const, mul_comm]
    rw [e]
    exact (rsumM_tendsto C t P0 (hP0 P0 le_rfl)).const_mul _

/-- Any volume-first limit of constant insertions that is continuous on separated configurations is the product
of the constants there. -/
theorem constant_limitVF {g : GaugeGroup} (C : WilsonFamily g) (c : C.Token → ℂ)
    (hins : ∀ N p v x U, C.insertion N p v x U = c v)
    (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) (hconv : C.ConvergesVolumeFirst u)
    (hcont : ∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u v) (WilsonFamily.separated n)) :
    ∀ (n : ℕ) (v : Fin n → C.Token) (x : Points n), x ∈ WilsonFamily.separated n →
      u v x = ∏ i, c (v i) :=
  unique_volumeFirst C u (fun {n} v _ => ∏ i : Fin n, c (v i)) hconv (constant_convergesVF C c hins) hcont
    (fun _ _ => continuousOn_const)

/-! ## (c) Gauge-blind lattice origins are not valid, in either order -/

/-- If the Euclidean functions of a spanning family of fields are products of constants (at separated points),
then every connected two-point function vanishes at every positive separation (multilinearity, Part A). -/
theorem connected_zero_of_products (T : QFTCandidate) (hqft : T.QFTAxioms) {I : Type}
    (field : I → T.labels.carrier) (hspan : Submodule.span ℂ (Set.range field) = ⊤) (c : I → ℂ)
    (hS : ∀ (n : ℕ) (v : Fin n → I) (x : Points n), x ∈ WilsonFamily.separated n →
      T.schwinger (field ∘ v) x = ∏ i, c (v i)) :
    ∀ (Θ : T.labels.carrier) (r : ℝ), 0 < r → T.connectedPair Θ Θ r = 0 := by
  intro Θ r hr
  -- the one-point function, a linear form
  let x0 : Points 1 := WithLp.toLp 2 fun _ : Fin 1 => (0 : Spacetime)
  have hx0 : x0 ∈ WilsonFamily.separated 1 := Controls.all_sep x0
  let l : T.labels.carrier →ₗ[ℂ] ℂ :=
    IsLinearMap.mk' (fun b => T.schwinger (update (fun _ : Fin 1 => (0 : T.labels.carrier)) 0 b) x0)
      (hqft.multilinear x0 hx0 (fun _ => 0) 0)
  have hl : ∀ b, l b = T.schwinger (fun _ : Fin 1 => b) x0 := by
    intro b
    show T.schwinger (update (fun _ : Fin 1 => (0 : T.labels.carrier)) 0 b) x0 = _
    congr 1
    funext k
    rw [Fin.fin_one_eq_zero k]
    simp
  have hlf : ∀ i, l (field i) = c i := by
    intro i
    rw [hl]
    exact (hS 1 (fun _ => i) x0 hx0).trans (by simp)
  -- the two-point function at the time pair, bilinear
  let x2 : Points 2 := timeAxisPair r
  have hx2 : x2 ∈ WilsonFamily.separated 2 := Controls.timePair_separated r hr
  have hsw : ∀ a b : T.labels.carrier,
      update (fun _ : Fin 2 => b) 0 a = update (fun _ : Fin 2 => a) 1 b := by
    intro a b
    funext k
    fin_cases k <;> rfl
  let LA : T.labels.carrier → T.labels.carrier →ₗ[ℂ] ℂ := fun b =>
    IsLinearMap.mk' (fun a => T.schwinger (update (fun _ : Fin 2 => b) 0 a) x2)
      (hqft.multilinear x2 hx2 (fun _ => b) 0)
  let LB : T.labels.carrier → T.labels.carrier →ₗ[ℂ] ℂ := fun a =>
    IsLinearMap.mk' (fun b => T.schwinger (update (fun _ : Fin 2 => a) 1 b) x2)
      (hqft.multilinear x2 hx2 (fun _ => a) 1)
  have hff : ∀ i j, LA (field j) (field i) = c i * c j := by
    intro i j
    have e : update (fun _ : Fin 2 => field j) 0 (field i) = field ∘ update (fun _ : Fin 2 => j) 0 i := by
      rw [Function.comp_update]
      rfl
    show T.schwinger (update (fun _ : Fin 2 => field j) 0 (field i)) x2 = _
    rw [e, hS 2 _ x2 hx2, Fin.prod_univ_two]
    simp [Function.update]
  have step1 : ∀ j a, LA (field j) a = l a * c j := by
    intro j
    have h : LA (field j) = l.smulRight (c j) := by
      refine LinearMap.ext_on_range hspan fun i => ?_
      rw [hff, LinearMap.smulRight_apply, hlf, smul_eq_mul]
    intro a
    rw [h, LinearMap.smulRight_apply, smul_eq_mul]
  have step2 : ∀ a b, LB a b = l a * l b := by
    intro a
    have h : LB a = l a • l := by
      refine LinearMap.ext_on_range hspan fun j => ?_
      have e1 : LB a (field j) = LA (field j) a := by
        show T.schwinger (update (fun _ : Fin 2 => a) 1 (field j)) x2 =
          T.schwinger (update (fun _ : Fin 2 => field j) 0 a) x2
        rw [hsw]
      rw [e1, step1, LinearMap.smul_apply, hlf, smul_eq_mul]
    intro b
    rw [h, LinearMap.smul_apply, smul_eq_mul]
  have e2 : T.schwinger ![Θ, Θ] x2 = LB Θ Θ := by
    show _ = T.schwinger (update (fun _ : Fin 2 => Θ) 1 Θ) x2
    congr 1
    funext k
    fin_cases k <;> simp [Function.update]
  have e1 : T.schwingerAt (fun _ : Fin 1 => Θ) (fun _ => 0) = l Θ := (hl Θ).symm
  show T.schwinger ![Θ, Θ] x2 -
    T.schwingerAt (fun _ : Fin 1 => Θ) (fun _ => 0) * T.schwingerAt (fun _ : Fin 1 => Θ) (fun _ => 0) = 0
  rw [e2, e1, step2]
  ring

/-- **Port of the gauge-blind control.** A lattice origin whose insertions ignore the gauge field (each token's
insertion is a constant) is not valid in either order, for a candidate meeting Parts A and C (simple `g`). -/
theorem blind_not_validIn (g : GaugeGroup) (hg : g.IsSimple) (T : QFTCandidate) (hqft : T.QFTAxioms)
    (hphys : T.StressAndInteraction g) (R : WilsonLatticeOrigin g T) (c : R.Index → ℂ)
    (hins : ∀ N p v x U, R.family.insertion N p v x U = c v) (o : LimitOrder) : ¬ R.ValidIn o := by
  intro hv
  have hcont : ∀ (n : ℕ) (v : Fin n → R.family.Token),
      ContinuousOn (T.schwinger (R.field ∘ v)) (WilsonFamily.separated n) :=
    fun n v => (hqft.smooth _).continuousOn
  have hS : ∀ (n : ℕ) (v : Fin n → R.Index) (x : Points n), x ∈ WilsonFamily.separated n →
      T.schwinger (R.field ∘ v) x = ∏ i, c (v i) := by
    cases o with
    | torusFirst =>
      exact Controls.constant_limit R.family c hins id strictMono_id _ hv.converges hcont
    | volumeFirst =>
      exact constant_limitVF R.family c hins _ hv.converges hcont
  have hzero := connected_zero_of_products T hqft R.field hv.spans c hS
  exact Controls.not_partC_of_connected_zero g hg T
    (fun Θ => eventually_nhdsWithin_of_forall fun r hr => hzero Θ r hr) hphys

/-! ## (b) Mutants: families of constant loop polynomials with spacing/volume-dependent coefficients -/

/-- The constant loop polynomial: one term, the empty product of loops. -/
def constPoly : LoopPolynomial :=
  ⟨1, fun _ => [], by intro t γ h; cases h⟩

/-- Spacings `1/(N+1)`. -/
def den : ℕ → ℕ+ := fun N => ⟨N + 1, Nat.succ_pos N⟩

theorem den_strict : StrictMono fun N => (den N).val := by
  intro a b h
  show a + 1 < b + 1
  omega

section mutants
variable (g : GaugeGroup) (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure)

/-- Part B's family shape (`WilsonLatticeOrigin.wilson`) for one token, the constant loop polynomial with coefficient
`a N p`, at `β = 0`. -/
def cfam (a : ℕ → ℕ → ℂ) : WilsonFamily g :=
  WilsonLatticeOrigin.wilson den den_strict (fun _ _ => 0) haar hp hh Unit (fun _ => constPoly)
    (fun N p _ _ => a N p)

theorem cfam_ins (a : ℕ → ℕ → ℂ) :
    ∀ N p v x U, (cfam g haar hp hh a).insertion N p v x U = (fun N p (_ : Unit) => a N p) N p v := by
  intro N p v x U
  change constPoly.eval (fun _ => a N p) U x = a N p
  simp [LoopPolynomial.eval, constPoly]

end mutants

/-- A test function on one point with nonzero integral. -/
def t0 : WilsonFamily.SeparatedTest 1 := Controls.bumpTest 0 1 one_pos

theorem t0_integral : (∫ x, t0 x) ≠ 0 := by
  let φ : ContDiffBump (0 : Points 1) := ⟨1 / 2, 1, by positivity, by linarith⟩
  have e : ∀ x, t0 x = ((φ x : ℝ) : ℂ) := fun x => rfl
  simp only [e]
  rw [integral_complex_ofReal]
  exact_mod_cast φ.integral_pos.ne'

theorem two_mul_strict : StrictMono fun k : ℕ => 2 * k := by
  intro a b h
  show 2 * a < 2 * b
  omega

theorem two_mul_add_one_strict : StrictMono fun k : ℕ => 2 * k + 1 := by
  intro a b h
  show 2 * a + 1 < 2 * b + 1
  omega

/-- MUTANT of `ConvergesVolumeFirst`: the infinite volume along a volume SUBSEQUENCE `vol`. -/
def ConvergesVolumeFirstAlong {g : GaugeGroup} (C : WilsonFamily g) (vol : ℕ → ℕ)
    (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) : Prop :=
  ∀ n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
    (∀ᶠ k : ℕ in atTop, C.suitable (vol k) t) ∧ ∃ col : ℕ → ℂ,
    (∀ N, Tendsto (fun k => C.smear N (vol k) v t) atTop (𝓝 (col N))) ∧
    Tendsto col atTop (𝓝 (∫ x, t x * u v x))

theorem volumeAlong_id {g : GaugeGroup} (C : WilsonFamily g) (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) :
    ConvergesVolumeFirstAlong C id u ↔ C.ConvergesVolumeFirst u := Iff.rfl

/-- MUTANT of `ConvergesVolumeFirst`: the mesh limit along a spacing SUBSEQUENCE `sp`. -/
def ConvergesVolumeFirstSpacingAlong {g : GaugeGroup} (C : WilsonFamily g) (sp : ℕ → ℕ)
    (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) : Prop :=
  ∀ n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
    (∀ᶠ p : ℕ in atTop, C.suitable p t) ∧ ∃ col : ℕ → ℂ,
    (∀ N, Tendsto (fun p => C.smear N p v t) atTop (𝓝 (col N))) ∧
    Tendsto (fun k => col (sp k)) atTop (𝓝 (∫ x, t x * u v x))

theorem spacingAlong_id {g : GaugeGroup} (C : WilsonFamily g)
    (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) :
    ConvergesVolumeFirstSpacingAlong C id u ↔ C.ConvergesVolumeFirst u := Iff.rfl

section mutants2
variable (g : GaugeGroup) (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure)

/-- Volume subsequence: with coefficient `[p even]`, the family converges along the even volumes (to `1`), but
`ConvergesVolumeFirst` fails for every candidate limit. -/
theorem volumeSubsequence_mutant :
    ConvergesVolumeFirstAlong (cfam g haar hp hh fun _ p => if Even p then 1 else 0) (fun k => 2 * k)
        (fun _ _ => 1) ∧
      ∀ u : {n : ℕ} → (Fin n → Unit) → Points n → ℂ,
        ¬ (cfam g haar hp hh fun _ p => if Even p then 1 else 0).ConvergesVolumeFirst u := by
  set C := cfam g haar hp hh fun _ p => if Even p then (1 : ℂ) else 0 with hC
  have hins := cfam_ins g haar hp hh fun _ p => if Even p then (1 : ℂ) else 0
  constructor
  · intro n v t
    obtain ⟨P0, hP0⟩ := exists_suitable C t
    refine ⟨Controls.eventually_suitable C _ two_mul_strict t, fun N => rsumM C N P0 t, fun N => ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop P0] with k hk
      have he : Even (2 * k) := ⟨k, by omega⟩
      show rsumM C N P0 t = C.smear N (2 * k) v t
      rw [smear_ge C _ hins v t P0 hP0 N (2 * k) (by omega)]
      simp [he]
    · simp only [mul_one]
      exact rsumM_tendsto C t P0 (hP0 P0 le_rfl)
  · intro u hu
    obtain ⟨-, col, hcol, hlim⟩ := hu 1 (fun _ => ()) t0
    obtain ⟨P0, hP0⟩ := exists_suitable C t0
    have hR : ∀ N, rsumM C N P0 t0 = 0 := by
      intro N
      have hev : col N = rsumM C N P0 t0 := by
        refine tendsto_nhds_unique ((hcol N).comp two_mul_strict.tendsto_atTop)
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_ge_atTop P0] with k hk
        have he : Even (2 * k) := ⟨k, by omega⟩
        show _ = C.smear N (2 * k) (fun _ => ()) t0
        rw [smear_ge C _ hins _ t0 P0 hP0 N (2 * k) (by omega)]
        simp [he]
      have hod : col N = 0 := by
        refine tendsto_nhds_unique ((hcol N).comp two_mul_add_one_strict.tendsto_atTop)
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_ge_atTop P0] with k hk
        have ho : ¬ Even (2 * k + 1) := fun ⟨r, hr⟩ => by omega
        show _ = C.smear N (2 * k + 1) (fun _ => ()) t0
        rw [smear_ge C _ hins _ t0 P0 hP0 N (2 * k + 1) (by omega)]
        simp [ho]
      rw [← hev, hod]
    have h := rsumM_tendsto C t0 P0 (hP0 P0 le_rfl)
    simp only [hR] at h
    exact t0_integral (tendsto_nhds_unique h tendsto_const_nhds)

/-- Spacing subsequence: with coefficient `[N even]`, the volume-first limit holds along the even spacings (to
`1`), but `ConvergesVolumeFirst` fails for every candidate limit. -/
theorem spacingSubsequence_mutant :
    ConvergesVolumeFirstSpacingAlong (cfam g haar hp hh fun N _ => if Even N then 1 else 0) (fun k => 2 * k)
        (fun _ _ => 1) ∧
      ∀ u : {n : ℕ} → (Fin n → Unit) → Points n → ℂ,
        ¬ (cfam g haar hp hh fun N _ => if Even N then 1 else 0).ConvergesVolumeFirst u := by
  set C := cfam g haar hp hh fun N _ => if Even N then (1 : ℂ) else 0 with hC
  have hins := cfam_ins g haar hp hh fun N _ => if Even N then (1 : ℂ) else 0
  constructor
  · intro n v t
    obtain ⟨P0, hP0⟩ := exists_suitable C t
    refine ⟨Controls.eventually_suitable C id strictMono_id t,
      fun N => (∏ _i : Fin n, if Even N then (1 : ℂ) else 0) * rsumM C N P0 t, fun N => ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop P0] with p hp
      rw [smear_ge C _ hins v t P0 hP0 N p hp]
    · simp only [mul_one]
      refine ((rsumM_tendsto C t P0 (hP0 P0 le_rfl)).comp two_mul_strict.tendsto_atTop).congr fun k => ?_
      have he : Even (2 * k) := ⟨k, by omega⟩
      simp [he]
  · intro u hu
    obtain ⟨-, col, hcol, hlim⟩ := hu 1 (fun _ => ()) t0
    obtain ⟨P0, hP0⟩ := exists_suitable C t0
    have hcolN : ∀ N, col N = (if Even N then (1 : ℂ) else 0) * rsumM C N P0 t0 := by
      intro N
      refine tendsto_nhds_unique (hcol N) (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop P0] with p hp
      show _ = C.smear N p (fun _ => ()) t0
      rw [smear_ge C _ hins _ t0 P0 hP0 N p hp]
      simp
    have hev : Tendsto (fun k => col (2 * k)) atTop (𝓝 (∫ x, t0 x)) := by
      refine ((rsumM_tendsto C t0 P0 (hP0 P0 le_rfl)).comp two_mul_strict.tendsto_atTop).congr fun k => ?_
      have he : Even (2 * k) := ⟨k, by omega⟩
      rw [hcolN]
      simp [he]
    have hod : Tendsto (fun k => col (2 * k + 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun k => ?_
      have ho : ¬ Even (2 * k + 1) := fun ⟨r, hr⟩ => by omega
      rw [hcolN]
      simp [ho]
    have l1 := tendsto_nhds_unique (hlim.comp two_mul_strict.tendsto_atTop) hev
    have l2 := tendsto_nhds_unique (hlim.comp two_mul_add_one_strict.tendsto_atTop) hod
    exact t0_integral (l1.symm.trans l2)

/-- The two orders are not interchangeable: with coefficient `[p ≤ N]` the family converges torus first to `1`
and volume first to `∏ 0` (that is `0` for `n ≥ 1`), and each is the only continuous limit in its order. -/
theorem orders_differ :
    let C := cfam g haar hp hh fun N p => if p ≤ N then 1 else 0
    C.ConvergesIn .torusFirst (fun _ _ => 1) ∧
      C.ConvergesIn .volumeFirst (fun {n} _ _ => ∏ _i : Fin n, (0 : ℂ)) ∧
      (∀ u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ, C.ConvergesIn .torusFirst u →
        (∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u v) (WilsonFamily.separated n)) →
        ∀ (n : ℕ) (v : Fin n → C.Token) (x : Points n), x ∈ WilsonFamily.separated n → u v x = 1) ∧
      (∀ u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ, C.ConvergesIn .volumeFirst u →
        (∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u v) (WilsonFamily.separated n)) →
        ∀ (n : ℕ) (v : Fin n → C.Token) (x : Points n), x ∈ WilsonFamily.separated n →
          u v x = ∏ _i : Fin n, (0 : ℂ)) := by
  intro C
  have hins := cfam_ins g haar hp hh fun N p => if p ≤ N then (1 : ℂ) else 0
  have htf : C.ConvergesIn .torusFirst (fun _ _ => 1) := by
    intro n v t
    refine ⟨Controls.eventually_suitable C id strictMono_id t, fun _ => ∫ x, t x, fun p hp => ?_, ?_⟩
    · refine (Controls.riemann_test C t p hp).congr' ?_
      filter_upwards [eventually_ge_atTop p] with N hN
      show rsumM C N p t = C.smear N p v t
      rw [smear_const' C _ hins]
      simp [hN]
    · simp only [mul_one]
      exact tendsto_const_nhds
  have hvf : C.ConvergesIn .volumeFirst (fun {n} _ _ => ∏ _i : Fin n, (0 : ℂ)) := by
    intro n v t
    obtain ⟨P0, hP0⟩ := exists_suitable C t
    refine ⟨Controls.eventually_suitable C id strictMono_id t,
      fun N => (∏ _i : Fin n, (0 : ℂ)) * rsumM C N P0 t, fun N => ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max P0 (N + 1))] with p hp
      rw [smear_ge C _ hins v t P0 hP0 N p (le_of_max_le_left hp)]
      have hpN : ¬ p ≤ N := by have := le_of_max_le_right hp; omega
      simp [hpN]
    · have e : ∫ x, t x * (∏ _i : Fin n, (0 : ℂ)) = (∏ _i : Fin n, (0 : ℂ)) * ∫ x, t x := by
        rw [integral_mul_const, mul_comm]
      rw [e]
      exact (rsumM_tendsto C t P0 (hP0 P0 le_rfl)).const_mul _
  refine ⟨htf, hvf, fun u hu hc => ?_, fun u hu hc => ?_⟩
  · exact unique_torusFirst C u (fun _ _ => 1) hu htf hc (fun _ _ => continuousOn_const)
  · exact unique_volumeFirst C u (fun {n} _ _ => ∏ _i : Fin n, (0 : ℂ)) hu hvf hc
      (fun _ _ => continuousOn_const)

end mutants2

/-! ## Non-vacuity: a Haar probability measure exists, so the mutant families exist for every group -/

/-- The unitary group is compact (proved here to keep the imports minimal). -/
theorem isCompact_unitary' (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin (n+1)) ℂ : Set (Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) := by
  have hbox : IsCompact (Set.pi univ fun _ : Fin (n+1) =>
      Set.pi univ fun _ : Fin (n+1) => Metric.closedBall (0:ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset ?_ ?_
  · have : (Matrix.unitaryGroup (Fin (n+1)) ℂ : Set (Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) =
        {A | star A * A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_eq ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id) continuous_const
  · intro A hA i _ j _
    simpa using entry_norm_bound_of_unitary hA i j

theorem haar_prob_exists (g : GaugeGroup) :
    ∃ haar : Measure g.image, IsProbabilityMeasure haar ∧ haar.IsHaarMeasure := by
  haveI : CompactSpace (UnitaryRepresentation g.n) := isCompact_iff_compactSpace.mp (isCompact_unitary' g.n)
  haveI : CompactSpace g.image := isCompact_iff_compactSpace.mp g.imageClosed.isCompact
  refine ⟨Measure.haarMeasure ⊤, ⟨?_⟩, inferInstance⟩
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts g.image))
  simpa using this

/-- For every gauge group: a Part-B-shaped family converging volume first along the even volumes only. -/
theorem volumeSubsequence_not_enough (g : GaugeGroup) :
    ∃ (C : WilsonFamily g) (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ),
      ConvergesVolumeFirstAlong C (fun k => 2 * k) u ∧
        ∀ u' : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ, ¬ C.ConvergesVolumeFirst u' := by
  obtain ⟨haar, hp, hh⟩ := haar_prob_exists g
  exact ⟨_, _, volumeSubsequence_mutant g haar hp hh⟩

/-- For every gauge group: a Part-B-shaped family converging volume first along the even spacings only. -/
theorem spacingSubsequence_not_enough (g : GaugeGroup) :
    ∃ (C : WilsonFamily g) (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ),
      ConvergesVolumeFirstSpacingAlong C (fun k => 2 * k) u ∧
        ∀ u' : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ, ¬ C.ConvergesVolumeFirst u' := by
  obtain ⟨haar, hp, hh⟩ := haar_prob_exists g
  exact ⟨_, _, spacingSubsequence_mutant g haar hp hh⟩

/-! ## (d) Controls recommended by an adversarial review -/

section review
variable (g : GaugeGroup) (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure)

/-- **Review control 1.** The converse of `orders_differ`: with coefficient `[N ≤ p]` the family converges volume
first to `1` and torus first to `∏ 0` (that is `0` for `n ≥ 1`), each the only continuous limit in its order.
With `orders_differ`, neither order's limit determines the other's, in either direction. -/
theorem orders_differ_converse :
    let C := cfam g haar hp hh fun N p => if N ≤ p then 1 else 0
    C.ConvergesIn .volumeFirst (fun _ _ => 1) ∧
      C.ConvergesIn .torusFirst (fun {n} _ _ => ∏ _i : Fin n, (0 : ℂ)) ∧
      (∀ u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ, C.ConvergesIn .volumeFirst u →
        (∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u v) (WilsonFamily.separated n)) →
        ∀ (n : ℕ) (v : Fin n → C.Token) (x : Points n), x ∈ WilsonFamily.separated n → u v x = 1) ∧
      (∀ u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ, C.ConvergesIn .torusFirst u →
        (∀ (n : ℕ) (v : Fin n → C.Token), ContinuousOn (u v) (WilsonFamily.separated n)) →
        ∀ (n : ℕ) (v : Fin n → C.Token) (x : Points n), x ∈ WilsonFamily.separated n →
          u v x = ∏ _i : Fin n, (0 : ℂ)) := by
  intro C
  have hins := cfam_ins g haar hp hh fun N p => if N ≤ p then (1 : ℂ) else 0
  have hvf : C.ConvergesIn .volumeFirst (fun _ _ => 1) := by
    intro n v t
    obtain ⟨P0, hP0⟩ := exists_suitable C t
    refine ⟨Controls.eventually_suitable C id strictMono_id t, fun N => rsumM C N P0 t, fun N => ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max P0 N)] with p hp
      rw [smear_ge C _ hins v t P0 hP0 N p (le_of_max_le_left hp)]
      have hNp : N ≤ p := le_of_max_le_right hp
      simp [hNp]
    · simp only [mul_one]
      exact rsumM_tendsto C t P0 (hP0 P0 le_rfl)
  have htf : C.ConvergesIn .torusFirst (fun {n} _ _ => ∏ _i : Fin n, (0 : ℂ)) := by
    intro n v t
    refine ⟨Controls.eventually_suitable C id strictMono_id t, fun _ => (∏ _i : Fin n, (0 : ℂ)) * ∫ x, t x,
      fun p hp => ?_, ?_⟩
    · refine ((rsumM_tendsto C t p hp).const_mul (∏ _i : Fin n, (0 : ℂ))).congr' ?_
      filter_upwards [eventually_gt_atTop p] with N hN
      rw [smear_const' C _ hins]
      have hNp : ¬ N ≤ p := by omega
      simp [hNp]
    · have e : ∫ x, t x * (∏ _i : Fin n, (0 : ℂ)) = (∏ _i : Fin n, (0 : ℂ)) * ∫ x, t x := by
        rw [integral_mul_const, mul_comm]
      rw [e]
      exact tendsto_const_nhds
  refine ⟨hvf, htf, fun u hu hc => ?_, fun u hu hc => ?_⟩
  · exact unique_volumeFirst C u (fun _ _ => 1) hu hvf hc (fun _ _ => continuousOn_const)
  · exact unique_torusFirst C u (fun {n} _ _ => ∏ _i : Fin n, (0 : ℂ)) hu htf hc
      (fun _ _ => continuousOn_const)

end review

section congr
variable {g : GaugeGroup} (den : ℕ → ℕ+) (hden : StrictMono fun N => (den N).val) (beta : ℕ → ℕ → ℝ)
  (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure)
  (Tok : Type) (P : Tok → LoopPolynomial)

/-- Two families of Part B's shape (`WilsonLatticeOrigin.wilson`) whose coefficients agree at spacing `N` have the same
smeared moments at that spacing, on every torus. -/
theorem wilson_smear_congr (c c' : (N p : ℕ) → (t : Tok) → Fin (P t).terms → ℂ) (N : ℕ) (hN : c N = c' N)
    (p : ℕ) {n : ℕ} (v : Fin n → Tok) (t : WilsonFamily.SeparatedTest n) :
    (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c).smear N p v t =
      (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c').smear N p v t := by
  have e : ∀ q s, c N q s = c' N q s := fun q s => congrFun (congrFun hN q) s
  unfold WilsonFamily.smear WilsonFamily.finiteMoment
  simp only [WilsonLatticeOrigin.wilson, e]
  rfl

theorem eventually_eq_of_finite (c c' : (N p : ℕ) → (t : Tok) → Fin (P t).terms → ℂ)
    (hfin : {N | c N ≠ c' N}.Finite) : ∀ᶠ N in atTop, c N = c' N := by
  rw [← Nat.cofinite_eq_atTop]
  exact Filter.eventually_cofinite.2 hfin

theorem convergesTF_congr_aux (c c' : (N p : ℕ) → (t : Tok) → Fin (P t).terms → ℂ)
    (h : ∀ᶠ N in atTop, c N = c' N) (u : {n : ℕ} → (Fin n → Tok) → Points n → ℂ)
    (hc : (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c).ConvergesIn .torusFirst u) :
    (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c').ConvergesIn .torusFirst u := by
  intro n v t
  obtain ⟨hs, row, hrow, hlim⟩ := hc n v t
  refine ⟨hs, row, fun p hp' => (hrow p hp').congr' ?_, hlim⟩
  filter_upwards [h] with N hN
  exact wilson_smear_congr den hden beta haar hp hh Tok P c c' N hN p v t

/-- **Review control 2, torus first.** Changing the coefficients of a Part-B-shaped family at finitely many
spacings (on every torus) changes neither torus-first convergence nor the limit. -/
theorem convergesTF_congr_finite (c c' : (N p : ℕ) → (t : Tok) → Fin (P t).terms → ℂ)
    (hfin : {N | c N ≠ c' N}.Finite) (u : {n : ℕ} → (Fin n → Tok) → Points n → ℂ) :
    (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c).ConvergesIn .torusFirst u ↔
      (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c').ConvergesIn .torusFirst u := by
  have h := eventually_eq_of_finite Tok P c c' hfin
  exact ⟨convergesTF_congr_aux den hden beta haar hp hh Tok P c c' h u,
    convergesTF_congr_aux den hden beta haar hp hh Tok P c' c (h.mono fun _ hN => hN.symm) u⟩

/-- **Review control 2, volume first.** Changing the coefficients at finitely many spacings preserves volume-first
convergence and the limit, PROVIDED the changed family still has an infinite-volume limit at each changed spacing
(`hex`). Without `hex` the claim is false: `convergesVF_congr_needs_limit`. -/
theorem convergesVF_congr_finite (c c' : (N p : ℕ) → (t : Tok) → Fin (P t).terms → ℂ)
    (hfin : {N | c N ≠ c' N}.Finite)
    (hex : ∀ (n : ℕ) (v : Fin n → Tok) (t : WilsonFamily.SeparatedTest n) (N : ℕ), c N ≠ c' N →
      ∃ l : ℂ, Tendsto (fun p => (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c').smear N p v t)
        atTop (𝓝 l))
    (u : {n : ℕ} → (Fin n → Tok) → Points n → ℂ)
    (hc : (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c).ConvergesIn .volumeFirst u) :
    (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok P c').ConvergesIn .volumeFirst u := by
  classical
  have h := eventually_eq_of_finite Tok P c c' hfin
  intro n v t
  obtain ⟨hs, col, hcol, hlim⟩ := hc n v t
  refine ⟨hs, fun N => if hN : c N = c' N then col N else (hex n v t N hN).choose, fun N => ?_, ?_⟩
  · by_cases hN : c N = c' N
    · dsimp only
      rw [dif_pos hN]
      exact (hcol N).congr fun p => wilson_smear_congr den hden beta haar hp hh Tok P c c' N hN p v t
    · dsimp only
      rw [dif_neg hN]
      exact (hex n v t N hN).choose_spec
  · refine hlim.congr' ?_
    filter_upwards [h] with N hN
    rw [dif_pos hN]

end congr

section cwil
variable {g : GaugeGroup} (den : ℕ → ℕ+) (hden : StrictMono fun N => (den N).val) (beta : ℕ → ℕ → ℝ)
  (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure) (Tok : Type)

/-- Constant insertions on Part B's family shape (any spacings, couplings, Haar measure, tokens): every token is
the constant loop polynomial, with coefficient `a N p v` (spacing- and volume-dependent). `cfam` is the case
`Tok = Unit`, `den`, `β = 0`. -/
def cwil (a : ℕ → ℕ → Tok → ℂ) : WilsonFamily g :=
  WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok (fun _ => constPoly) (fun N p v _ => a N p v)

theorem cwil_ins (a : ℕ → ℕ → Tok → ℂ) :
    ∀ N p v x U, (cwil den hden beta haar hp hh Tok a).insertion N p v x U = a N p v := by
  intro N p v x U
  change constPoly.eval (fun _ => a N p v) U x = a N p v
  simp [LoopPolynomial.eval, constPoly]

/-- At a spacing `N` where the coefficients converge in the volume (`a N p v → l v`), the smeared moments converge
in the volume to `(∏ l) ·` (Riemann sum on a torus the test function fits). -/
theorem cwil_smear_tendsto (a : ℕ → ℕ → Tok → ℂ) (N : ℕ) (l : Tok → ℂ)
    (ha : ∀ v, Tendsto (fun p => a N p v) atTop (𝓝 (l v))) {n : ℕ} (v : Fin n → Tok)
    (t : WilsonFamily.SeparatedTest n) (P0 : ℕ)
    (hP0 : ∀ p, P0 ≤ p → (cwil den hden beta haar hp hh Tok a).suitable p t) :
    Tendsto (fun p => (cwil den hden beta haar hp hh Tok a).smear N p v t) atTop
      (𝓝 ((∏ i, l (v i)) * rsumM (cwil den hden beta haar hp hh Tok a) N P0 t)) := by
  have hprod : Tendsto (fun p => ∏ i, a N p (v i)) atTop (𝓝 (∏ i, l (v i))) :=
    tendsto_finsetProd _ fun i _ => ha (v i)
  refine (hprod.mul_const (rsumM (cwil den hden beta haar hp hh Tok a) N P0 t)).congr' ?_
  filter_upwards [eventually_ge_atTop P0] with p hp'
  rw [smear_ge _ a (cwil_ins den hden beta haar hp hh Tok a) v t P0 hP0 N p hp']

theorem convergesVF_coeff_aux (a b : ℕ → ℕ → Tok → ℂ) (ainf : ℕ → Tok → ℂ)
    (ha : ∀ N v, Tendsto (fun p => a N p v) atTop (𝓝 (ainf N v)))
    (hb : ∀ N v, Tendsto (fun p => b N p v) atTop (𝓝 (ainf N v)))
    (u : {n : ℕ} → (Fin n → Tok) → Points n → ℂ)
    (hc : (cwil den hden beta haar hp hh Tok a).ConvergesIn .volumeFirst u) :
    (cwil den hden beta haar hp hh Tok b).ConvergesIn .volumeFirst u := by
  intro n v t
  obtain ⟨hs, col, hcol, hlim⟩ := hc n v t
  obtain ⟨P0, hP0⟩ := exists_suitable (cwil den hden beta haar hp hh Tok a) t
  have e : ∀ N, col N = (∏ i, ainf N (v i)) * rsumM (cwil den hden beta haar hp hh Tok a) N P0 t := fun N =>
    tendsto_nhds_unique (hcol N) (cwil_smear_tendsto den hden beta haar hp hh Tok a N (ainf N) (ha N) v t P0 hP0)
  refine ⟨hs, col, fun N => ?_, hlim⟩
  rw [e N]
  exact cwil_smear_tendsto den hden beta haar hp hh Tok b N (ainf N) (hb N) v t P0 hP0

/-- **Review control 3 (R3: volume dependence is inert volume first).** Constant insertions whose coefficients
converge in the volume, `a N p v → ainf N v` as `p → ∞`, have exactly the volume-first limits of the constant
insertions with coefficients `ainf` (no volume dependence). -/
theorem convergesVF_coeff_limit (a : ℕ → ℕ → Tok → ℂ) (ainf : ℕ → Tok → ℂ)
    (ha : ∀ N v, Tendsto (fun p => a N p v) atTop (𝓝 (ainf N v)))
    (u : {n : ℕ} → (Fin n → Tok) → Points n → ℂ) :
    (cwil den hden beta haar hp hh Tok a).ConvergesIn .volumeFirst u ↔
      (cwil den hden beta haar hp hh Tok fun N _ v => ainf N v).ConvergesIn .volumeFirst u :=
  ⟨convergesVF_coeff_aux den hden beta haar hp hh Tok a _ ainf ha (fun _ _ => tendsto_const_nhds) u,
    convergesVF_coeff_aux den hden beta haar hp hh Tok _ a ainf (fun _ _ => tendsto_const_nhds) ha u⟩

/-- Corollary (extends `constant_convergesVF`): if `a N p v → c v` as `p → ∞` at every spacing, the family
converges volume first to the products of the `c`. -/
theorem convergesVF_coeff_limit_const (a : ℕ → ℕ → Tok → ℂ) (c : Tok → ℂ)
    (ha : ∀ N v, Tendsto (fun p => a N p v) atTop (𝓝 (c v))) :
    (cwil den hden beta haar hp hh Tok a).ConvergesIn .volumeFirst (fun {n} v _ => ∏ i : Fin n, c (v i)) := by
  have h := constant_convergesVF (cwil den hden beta haar hp hh Tok fun _ _ v => c v) c
    fun N p v x U => cwil_ins den hden beta haar hp hh Tok _ N p v x U
  exact (convergesVF_coeff_limit den hden beta haar hp hh Tok a (fun _ => c) ha _).2 h

/-- Control 2 for constant insertions: changing the coefficients at finitely many spacings, to coefficients that
converge in the volume there, preserves volume-first convergence and the limit (the side condition of
`convergesVF_congr_finite` holds by `cwil_smear_tendsto`). -/
theorem convergesVF_congr_finite_cwil (a a' : ℕ → ℕ → Tok → ℂ) (hfin : {N | a N ≠ a' N}.Finite)
    (ha' : ∀ N, a N ≠ a' N → ∃ l : Tok → ℂ, ∀ v, Tendsto (fun p => a' N p v) atTop (𝓝 (l v)))
    (u : {n : ℕ} → (Fin n → Tok) → Points n → ℂ)
    (hc : (cwil den hden beta haar hp hh Tok a).ConvergesIn .volumeFirst u) :
    (cwil den hden beta haar hp hh Tok a').ConvergesIn .volumeFirst u := by
  have hsub : {N | (fun p v (_ : Fin (constPoly).terms) => a N p v) ≠ (fun p v _ => a' N p v)} ⊆
      {N | a N ≠ a' N} := by
    intro N hN h
    have h' : a N = a' N := h
    apply hN
    show _ = _
    rw [h']
  refine convergesVF_congr_finite den hden beta haar hp hh Tok (fun _ => constPoly) _ _ (hfin.subset hsub)
    (fun n v t N hN => ?_) u hc
  have hne : a N ≠ a' N := fun h => hN (by rw [h])
  obtain ⟨l, hl⟩ := ha' N hne
  obtain ⟨P0, hP0⟩ := exists_suitable (cwil den hden beta haar hp hh Tok a') t
  exact ⟨_, cwil_smear_tendsto den hden beta haar hp hh Tok a' N l hl v t P0 hP0⟩

end cwil

section needs
variable (g : GaugeGroup) (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure)

/-- **The side condition of `convergesVF_congr_finite` is needed.** There is a spacing `N0` such that: the constant
insertion `1` converges in both orders (to the products `∏ 1`); changing its coefficient at the SINGLE spacing `N0`
to `[p even]` keeps torus-first convergence (same limit) but destroys volume-first convergence for every candidate
limit (at `N0` the infinite-volume limit does not exist). So in the volume-first order a pathology at one spacing of
the sequence voids convergence; in the torus-first order it cannot. -/
theorem convergesVF_congr_needs_limit :
    ∃ N0 : ℕ,
      (cfam g haar hp hh fun _ _ => 1).ConvergesIn .volumeFirst (fun {n} _ _ => ∏ _i : Fin n, (1 : ℂ)) ∧
      (cfam g haar hp hh fun _ _ => 1).ConvergesIn .torusFirst (fun {n} _ _ => ∏ _i : Fin n, (1 : ℂ)) ∧
      (cfam g haar hp hh fun N p => if N = N0 ∧ ¬ Even p then 0 else 1).ConvergesIn .torusFirst
        (fun {n} _ _ => ∏ _i : Fin n, (1 : ℂ)) ∧
      ∀ u : {n : ℕ} → (Fin n → Unit) → Points n → ℂ,
        ¬ (cfam g haar hp hh fun N p => if N = N0 ∧ ¬ Even p then 0 else 1).ConvergesIn .volumeFirst u := by
  set C1 := cfam g haar hp hh fun _ _ => (1 : ℂ) with hC1
  have hins1 := cfam_ins g haar hp hh fun _ _ => (1 : ℂ)
  obtain ⟨P0, hP0⟩ := exists_suitable C1 t0
  -- some spacing has a nonzero Riemann sum of `t0`, since these tend to `∫ t0 ≠ 0`
  obtain ⟨N0, hN0⟩ : ∃ N0, rsumM C1 N0 P0 t0 ≠ 0 := by
    by_contra hall'
    have hall : ∀ N, rsumM C1 N P0 t0 = 0 := fun N => by_contra fun h => hall' ⟨N, h⟩
    have h := rsumM_tendsto C1 t0 P0 (hP0 P0 le_rfl)
    simp only [hall] at h
    exact t0_integral (tendsto_nhds_unique h tendsto_const_nhds)
  refine ⟨N0, constant_convergesVF C1 (fun _ => 1) hins1,
    Controls.constant_converges C1 (fun _ => 1) hins1 id strictMono_id, ?_, ?_⟩
  · have hfin : {N : ℕ | (fun (p : ℕ) (_ : Unit) (_ : Fin (constPoly).terms) => (1 : ℂ)) ≠
        (fun (p : ℕ) _ _ => if N = N0 ∧ ¬ Even p then (0 : ℂ) else 1)}.Finite := by
      refine (Set.finite_singleton N0).subset fun N hN => ?_
      by_contra h
      have h' : N ≠ N0 := h
      apply hN
      show _ = _
      funext p _ _
      simp [h']
    exact (convergesTF_congr_finite den den_strict (fun _ _ => 0) haar hp hh Unit (fun _ => constPoly) _ _ hfin
      _).1 (Controls.constant_converges C1 (fun _ => 1) hins1 id strictMono_id)
  · intro u hu
    have hins2 := cfam_ins g haar hp hh fun N p => if N = N0 ∧ ¬ Even p then (0 : ℂ) else 1
    obtain ⟨-, col, hcol, -⟩ := hu 1 (fun _ => ()) t0
    have hev : col N0 =
        rsumM (cfam g haar hp hh fun N p => if N = N0 ∧ ¬ Even p then (0 : ℂ) else 1) N0 P0 t0 := by
      refine tendsto_nhds_unique ((hcol N0).comp two_mul_strict.tendsto_atTop)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop P0] with k hk
      have he : Even (2 * k) := ⟨k, by omega⟩
      show _ = (cfam g haar hp hh fun N p => if N = N0 ∧ ¬ Even p then (0 : ℂ) else 1).smear N0 (2 * k)
        (fun _ => ()) t0
      rw [smear_ge _ _ hins2 _ t0 P0 hP0 N0 (2 * k) (by omega)]
      simp [he]
    have hod : col N0 = 0 := by
      refine tendsto_nhds_unique ((hcol N0).comp two_mul_add_one_strict.tendsto_atTop)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop P0] with k hk
      have ho : ¬ Even (2 * k + 1) := fun ⟨r, hr⟩ => by omega
      show _ = (cfam g haar hp hh fun N p => if N = N0 ∧ ¬ Even p then (0 : ℂ) else 1).smear N0 (2 * k + 1)
        (fun _ => ()) t0
      rw [smear_ge _ _ hins2 _ t0 P0 hP0 N0 (2 * k + 1) (by omega)]
      simp [ho]
    exact hN0 (hev.symm.trans hod)

end needs

/-! ## (e) Optional mutant: mixed orders -/

section mixed
variable {g : GaugeGroup} {T : QFTCandidate} (R : WilsonLatticeOrigin g T)

/-- MUTANT, NOT what the statement says: the fields converge in order `o₁` and the completeness clause `closed`
is read in order `o₂`. `WilsonLatticeOrigin.Valid` uses ONE order for every clause; `validMixed_self` shows that
the diagonal `o₁ = o₂` is exactly `ValidIn`. -/
structure ValidMixed (o₁ o₂ : LimitOrder) : Prop where
  spans : Submodule.span ℂ (Set.range R.field) = ⊤
  twoLoop : TwoLoopRunning R.family
  converges : R.family.ConvergesIn o₁ (fun v => T.schwinger (R.field ∘ v))
  closed : ∀ (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) (U : {n : ℕ} → (Fin n → Unit) → Points n → ℂ),
    (R.single P c).ConvergesIn o₂ U →
    (∃ w : Points 2 → ℂ, (R.osPair P c).ConvergesWordIn o₂ ![false, true] w) →
    ∃ (ℓ : T.labels.carrier) (c' : (N p : ℕ) → Fin P.terms → ℂ),
      (R.singleVol P c').ConvergesIn o₂ U ∧
      (R.extendedVol P c').ConvergesIn o₂ (fun v => T.schwinger (fun k => (v k).elim ℓ R.field))

theorem validMixed_self (o : LimitOrder) : ValidMixed R o o ↔ R.ValidIn o :=
  ⟨fun h => ⟨h.spans, h.twoLoop, h.converges, h.closed⟩, fun h => ⟨h.spans, h.twoLoop, h.converges, h.closed⟩⟩

end mixed

end YangMills.Controls.OrderOfLimits
