-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/ShortDistance.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Statement
import YangMillsTarget.Controls.TrivialAndFreeFail
import YangMillsTarget.Controls.V5

/-! # Controls for the two short-distance laws of Part C

Part C (`QFTCandidate.StressAndInteraction`, `YangMillsTarget.Statement`) states, for the Ward-normalized stress
tensor `Tij`, two short-distance laws besides the leading trace law:

* the stress-tensor two-point law `r⁸ ⟨T_ij(−r/2 e_t) T_kl(r/2 e_t)⟩_c → (4 dim g/π⁴) I_{ij,kl}(e_t)`
  (`ShortDistance.ttStructure`, `QFTCandidate.connectedPair`);
* the next-to-leading trace law `(L / log L)(r⁸ L² ⟨ΘΘ⟩_c − A) → −(102/121) A`, `L = log(1/r)`,
  `A = 3 dim g/π⁴` (`QFTCandidate.TraceLawNextOrder`).

This file holds:

1. Controls on these clauses: values of `ttStructure`, its trace, uniqueness of the amplitude and of the
   next-to-leading coefficient, wrong-constant mutants, a witness (vanishing connected two-point functions) that
   fails each law on its own, the next-to-leading law ⇒ the leading trace law, and
   `connectedPair Θ Θ = connectedTwoBase Θ` (the one-field form the Target used before Q42).
2. The strengthening check: Part C without the two laws (the previous version of the Target), restated as a local
   definition (`StressAndInteractionBase`), is implied by Part C; so is the previous `IsYangMills`, and the previous
   problem.

Target v6 (adopted 2026-12-10): `StressAndInteractionBase` contains the v5 clause `NotWickOfFree`, which v6 weakens to
`NotWickTheory` (Q283), so v6 does not imply it. Section 2 is therefore rebased on the frozen v5 copy
(`Controls.V5.StressAndInteractionV5`, `IsYangMillsV5`, `MillenniumYangMillsV5`): it checks the step v3 → v5 as
before; the step v5 → v6 is in `Controls.V5`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.ShortDistance
open Function Filter Set Topology
open YangMills.ShortDistance (inversionAlongTime kronecker ttStructure)
open YangMills.Controls.V5 (StressAndInteractionV5 IsYangMillsV5 MillenniumYangMillsV5)

/-! ## 1. Controls on the two laws -/

theorem ttStructure_tt : ttStructure timeAxis timeAxis timeAxis timeAxis = 3 / 4 := by
  norm_num [ttStructure, inversionAlongTime, kronecker]

theorem ttStructure_shear : ttStructure 0 1 0 1 = 1 / 2 := by
  norm_num [ttStructure, inversionAlongTime, kronecker, timeAxis, Fin.ext_iff]

theorem ttStructure_mixed : ttStructure timeAxis 0 timeAxis 0 = -1 / 2 := by
  norm_num [ttStructure, inversionAlongTime, kronecker, timeAxis, Fin.ext_iff]

theorem ttStructure_offdiag : ttStructure 0 0 1 1 = -1 / 4 := by
  norm_num [ttStructure, inversionAlongTime, kronecker, timeAxis, Fin.ext_iff]

/-- The structure is traceless in the first pair: the law predicts `r⁸ ⟨Θ T_kl⟩_c → 0`, consistent with the trace
law (which makes `r⁸ ⟨ΘΘ⟩_c` vanish like `1/log²`). -/
theorem ttStructure_trace (k l : Axis) : ∑ i, ttStructure i i k l = 0 := by
  simp only [Fin.sum_univ_four, ttStructure, inversionAlongTime, kronecker, timeAxis]
  fin_cases k <;> fin_cases l <;> simp [Fin.last] <;> norm_num

/-- Control helper (not part of the Target): the stress-tensor two-point law with amplitude `c`. -/
def StressTwoPointLawWith (T : QFTCandidate) (Tij : Axis → Axis → T.labels.carrier) (c : ℝ) : Prop :=
  ∀ i j k l : Axis, Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij i j) (Tij k l) r) (𝓝[>] 0)
    (𝓝 ((c * ttStructure i j k l : ℝ) : ℂ))

variable {T : QFTCandidate}

/-- The TT clause of Part C is exactly `StressTwoPointLawWith` at `c = 4 dim g/π⁴`. -/
theorem partC_tt_iff (g : GaugeGroup) (Tij : Axis → Axis → T.labels.carrier) :
    (∀ i j k l : Axis, Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij i j) (Tij k l) r) (𝓝[>] 0)
      (𝓝 ((4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * ttStructure i j k l : ℝ) : ℂ))) ↔
      StressTwoPointLawWith T Tij (4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) :=
  Iff.rfl

/-- Amplitude uniqueness: the two-point law determines its amplitude. -/
theorem stressTwoPoint_amplitude_unique {Tij : Axis → Axis → T.labels.carrier} {c c' : ℝ}
    (h : StressTwoPointLawWith T Tij c) (h' : StressTwoPointLawWith T Tij c') : c = c' := by
  have e := tendsto_nhds_unique (h 0 1 0 1) (h' 0 1 0 1)
  have e' : c * ttStructure 0 1 0 1 = c' * ttStructure 0 1 0 1 := by exact_mod_cast e
  rw [ttStructure_shear] at e'
  linarith

/-- Wrong-amplitude mutant: any `c ≠ 4 dim g/π⁴` is incompatible with the TT clause. -/
theorem not_stressTwoPoint_mutant (g : GaugeGroup) {Tij : Axis → Axis → T.labels.carrier} {c : ℝ}
    (hc : c ≠ 4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) :
    ¬ (StressTwoPointLawWith T Tij (4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) ∧
      StressTwoPointLawWith T Tij c) :=
  fun ⟨h, h'⟩ => hc (stressTwoPoint_amplitude_unique h h').symm

/-- Wrong-amplitude mutant, explicit: `2 dim g/π⁴` (half the right `C_T`) is incompatible, for simple `g`. -/
theorem stressTwoPoint_half_mutant (g : GaugeGroup) (hg : g.IsSimple) {Tij : Axis → Axis → T.labels.carrier} :
    ¬ (StressTwoPointLawWith T Tij (4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) ∧
      StressTwoPointLawWith T Tij (2 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4)) := by
  apply not_stressTwoPoint_mutant g
  have hpi : Real.pi ^ 4 ≠ 0 := by positivity
  have hpos : (0 : ℝ) < Module.finrank ℝ g.lieAlgebra := by exact_mod_cast finrank_pos_of_isSimple g hg
  intro h
  rw [div_left_inj' hpi] at h
  linarith

/-- Wrong-amplitude mutant, explicit: `4 dim g/(256 π⁴)` (a `(2π)⁴`-type normalisation slip) is incompatible,
for simple `g`. -/
theorem stressTwoPoint_256_mutant (g : GaugeGroup) (hg : g.IsSimple) {Tij : Axis → Axis → T.labels.carrier} :
    ¬ (StressTwoPointLawWith T Tij (4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) ∧
      StressTwoPointLawWith T Tij (4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / (256 * Real.pi ^ 4))) := by
  apply not_stressTwoPoint_mutant g
  have hpi : (0 : ℝ) < Real.pi ^ 4 := by positivity
  have hpos : (0 : ℝ) < Module.finrank ℝ g.lieAlgebra := by exact_mod_cast finrank_pos_of_isSimple g hg
  intro h
  rw [div_eq_div_iff (by positivity) hpi.ne'] at h
  nlinarith

/-- Witness control: vanishing connected two-point functions (trivial and gauge-blind theories) fail the TT law on
its own, independently of the trace law. -/
theorem not_stressTwoPoint_of_connected_zero (g : GaugeGroup) (hg : g.IsSimple)
    {Tij : Axis → Axis → T.labels.carrier}
    (h0 : ∀ A B : T.labels.carrier, ∀ᶠ r in 𝓝[>] (0 : ℝ), T.connectedPair A B r = 0) :
    ¬ StressTwoPointLawWith T Tij (4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) := by
  intro h
  have hz : Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij 0 1) (Tij 0 1) r) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h0 (Tij 0 1) (Tij 0 1)] with r hr
    simp [hr]
  have e := tendsto_nhds_unique (h 0 1 0 1) hz
  have e' : 4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * ttStructure 0 1 0 1 = 0 := by
    exact_mod_cast e
  rw [ttStructure_shear] at e'
  have hpos : (0 : ℝ) < Module.finrank ℝ g.lieAlgebra := by exact_mod_cast finrank_pos_of_isSimple g hg
  have : (0 : ℝ) < 4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * (1 / 2) :=
    mul_pos (div_pos (by linarith) (by positivity)) (by norm_num)
  linarith

/-- The same witness fails the whole new Part C through the TT clause alone. -/
theorem not_partC_of_connectedPair_zero (g : GaugeGroup) (hg : g.IsSimple)
    (h0 : ∀ A B : T.labels.carrier, ∀ᶠ r in 𝓝[>] (0 : ℝ), T.connectedPair A B r = 0) :
    ¬ T.StressAndInteraction g := by
  rintro ⟨Tij, σ, -, -, -, -, -, -, -, htt, -⟩
  exact not_stressTwoPoint_of_connected_zero g hg h0 htt

/-- NLO coefficient uniqueness when `A ≠ 0`. -/
theorem traceNLO_coeff_unique {Θ : T.labels.carrier} {A a a' : ℝ} (hA : A ≠ 0)
    (h : T.TraceLawNextOrder Θ A a) (h' : T.TraceLawNextOrder Θ A a') : a = a' := by
  have e := tendsto_nhds_unique h h'
  have e' : a * A = a' * A := by exact_mod_cast e
  exact mul_right_cancel₀ hA e'

/-- The Part C amplitude `3 dim g/π⁴` is nonzero for simple `g`. -/
theorem traceAmplitude_ne_zero (g : GaugeGroup) (hg : g.IsSimple) :
    (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) ≠ 0 := by
  have hpos : (0 : ℝ) < Module.finrank ℝ g.lieAlgebra := by exact_mod_cast finrank_pos_of_isSimple g hg
  exact (div_pos (by linarith) (by positivity)).ne'

/-- NLO mutants: coefficient `−51/121` (half) is incompatible with `−102/121`, for simple `g`. -/
theorem traceNLO_half_mutant (g : GaugeGroup) (hg : g.IsSimple) {Θ : T.labels.carrier} :
    ¬ (T.TraceLawNextOrder Θ (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121)) ∧
      T.TraceLawNextOrder Θ (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(51 / 121))) := by
  rintro ⟨h, h'⟩
  have := traceNLO_coeff_unique (traceAmplitude_ne_zero g hg) h h'
  norm_num at this

/-- NLO mutants: the opposite sign `+102/121` is incompatible with `−102/121`, for simple `g`. -/
theorem traceNLO_sign_mutant (g : GaugeGroup) (hg : g.IsSimple) {Θ : T.labels.carrier} :
    ¬ (T.TraceLawNextOrder Θ (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121)) ∧
      T.TraceLawNextOrder Θ (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (102 / 121)) := by
  rintro ⟨h, h'⟩
  have := traceNLO_coeff_unique (traceAmplitude_ne_zero g hg) h h'
  norm_num at this

/-- NLO mutant: a vanishing NLO coefficient `0` is incompatible with `−102/121`, for simple `g`. -/
theorem traceNLO_zero_mutant (g : GaugeGroup) (hg : g.IsSimple) {Θ : T.labels.carrier} :
    ¬ (T.TraceLawNextOrder Θ (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121)) ∧
      T.TraceLawNextOrder Θ (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) 0) := by
  rintro ⟨h, h'⟩
  have := traceNLO_coeff_unique (traceAmplitude_ne_zero g hg) h h'
  norm_num at this

/-- `log(1/r) → ∞` as `r → 0⁺`. -/
theorem tendsto_log_inv_nhdsGT : Tendsto (fun r : ℝ => Real.log r⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- `log L / L → 0` along `L = log(1/r)`. -/
theorem tendsto_loglog_div_log :
    Tendsto (fun r : ℝ => Real.log (Real.log r⁻¹) / Real.log r⁻¹) (𝓝[>] 0) (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_log_inv_nhdsGT

/-- The NLO law (any coefficient) implies the leading trace law: it is a strengthening. -/
theorem traceNLO_imp_trace {Θ : T.labels.carrier} {A a : ℝ} (h : T.TraceLawNextOrder Θ A a) :
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair Θ Θ r) (𝓝[>] 0)
      (𝓝 ((A : ℝ) : ℂ)) := by
  have hprod := (tendsto_loglog_div_log).smul h
  rw [zero_smul] at hprod
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (Real.log (Real.log r⁻¹) / Real.log r⁻¹) •
      ((Real.log r⁻¹ / Real.log (Real.log r⁻¹)) • ((r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair Θ Θ r
        - ((A : ℝ) : ℂ))) = (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair Θ Θ r - ((A : ℝ) : ℂ) := by
    filter_upwards [tendsto_log_inv_nhdsGT.eventually_gt_atTop 1] with r hr
    have hL : Real.log r⁻¹ ≠ 0 := (by linarith : (0 : ℝ) < Real.log r⁻¹).ne'
    have hLL : Real.log (Real.log r⁻¹) ≠ 0 := (Real.log_pos hr).ne'
    have h1 : (Real.log (Real.log r⁻¹) / Real.log r⁻¹) * (Real.log r⁻¹ / Real.log (Real.log r⁻¹)) = 1 := by
      rw [div_mul_div_comm, mul_comm (Real.log (Real.log r⁻¹)) (Real.log r⁻¹), div_self (mul_ne_zero hL hLL)]
    rw [smul_smul, h1, one_smul]
  have hsub := hprod.congr' hev
  simpa using hsub.add_const ((A : ℝ) : ℂ)

/-- Witness control: vanishing connected two-point functions also fail the NLO clause on its own. -/
theorem not_traceNLO_of_connected_zero (g : GaugeGroup) (hg : g.IsSimple) {Θ : T.labels.carrier}
    (h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), T.connectedPair Θ Θ r = 0) :
    ¬ T.TraceLawNextOrder Θ (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121)) := by
  intro h
  have hlim := traceNLO_imp_trace h
  have hz : Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair Θ Θ r) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h0] with r hr
    simp [hr]
  have e := tendsto_nhds_unique hlim hz
  have : (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) = 0 := by exact_mod_cast e
  exact traceAmplitude_ne_zero g hg this

/-- The connected two-point function of one field as the Target wrote it before Q42 (`QFTCandidate.connectedTwo`,
removed from `Statement.lean`): both insertions given by `fun _ : Fin 2 => Θ`, the one-point function squared. -/
def connectedTwoBase (T : QFTCandidate) (Θ : T.labels.carrier) (r : ℝ) : ℂ :=
  T.schwinger (fun _ : Fin 2 => Θ) (timeAxisPair r) -
    T.schwingerAt (fun _ : Fin 1 => Θ) (fun _ => 0) ^ 2

/-- **Old form = new form.** For one field, `connectedPair Θ Θ` (used by the Target since Q42) is the reviewed
`connectedTwo Θ` it replaces (`connectedTwoBase`). -/
theorem connectedPair_self (T : QFTCandidate) (Θ : T.labels.carrier) (r : ℝ) :
    T.connectedPair Θ Θ r = connectedTwoBase T Θ r := by
  have : (![Θ, Θ] : Fin 2 → T.labels.carrier) = fun _ => Θ := by
    funext i; fin_cases i <;> rfl
  unfold QFTCandidate.connectedPair connectedTwoBase
  rw [this, sq]

/-! ## 2. The strengthening check: Part C ⇒ Part C without the two laws -/

/-- Part C of the previous version of the Target, without the two short-distance laws (the same clauses, in the
same order, under another name). -/
def StressAndInteractionBase (T : QFTCandidate) (g : GaugeGroup) : Prop :=
  ∃ (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
    T.WardTranslation Tij σ ∧
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • connectedTwoBase T (∑ i, Tij i i) r) (𝓝[>] 0)
      (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) ∧
    T.NotWickOfFree (∑ i, Tij i i) ∧
    -- the trace is Hermitian and a Lorentz scalar
    T.theory.adjointLabel (∑ i, Tij i i) = ∑ i, Tij i i ∧
    ∀ s : T.theory.poincare.Symmetry, T.theory.poincare.onLabels s (∑ i, Tij i i) = ∑ i, Tij i i

/-- **Strengthening.** Part C (of v5, frozen) implies Part C without the two laws. -/
theorem stressAndInteractionV5_toBase {g : GaugeGroup} (h : StressAndInteractionV5 T g) :
    StressAndInteractionBase T g := by
  obtain ⟨Tij, σ, hσ, hs, hw, hl, hn, ha, hp, -, -⟩ := h
  simp only [connectedPair_self] at hl
  exact ⟨Tij, σ, hσ, hs, hw, hl, hn, ha, hp⟩

/-- Inside Part C, the leading trace clause also follows from the NLO clause. -/
theorem StressAndInteraction.leading_of_nlo {g : GaugeGroup} (h : T.StressAndInteraction g) :
    ∃ Tij : Axis → Axis → T.labels.carrier,
      Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r)
        (𝓝[>] 0)
        (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) := by
  obtain ⟨Tij, -, -, -, -, -, -, -, -, -, hnlo, -⟩ := h
  exact ⟨Tij, traceNLO_imp_trace hnlo⟩

/-- `IsYangMills` of the previous version of the Target (same structure, Part C replaced by
`StressAndInteractionBase`). -/
structure IsYangMillsBase (g : GaugeGroup) (T : QFTCandidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ R : WilsonLatticeOrigin g T, R.Valid
  physics : StressAndInteractionBase T g

/-- The problem of the previous version of the Target. -/
def MillenniumYangMillsBase : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMillsBase g T ∧ T.MassGap

/-- **Strengthening.** `IsYangMills` (of v5, frozen) implies the previous `IsYangMills`: the two laws let in no new
witness. -/
theorem isYangMillsV5_toBase {g : GaugeGroup} {T : QFTCandidate} (h : IsYangMillsV5 g T) : IsYangMillsBase g T :=
  ⟨h.qft, h.lattice, stressAndInteractionV5_toBase h.physics⟩

theorem millennium_imp_base : MillenniumYangMillsV5 → MillenniumYangMillsBase := by
  intro h g hg hc
  obtain ⟨T, hT, hgap⟩ := h g hg hc
  exact ⟨T, isYangMillsV5_toBase hT, hgap⟩

end YangMills.Controls.ShortDistance
