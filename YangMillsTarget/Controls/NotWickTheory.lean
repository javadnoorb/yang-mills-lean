-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/NotWickTheory.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Controls.V5

/-! # Controls for the v6 non-triviality clause `NotWickTheory` (Q283; adopted 2026-12-10)

From `drafts/q283/StatementV6Draft.lean` (study `notes/study-Q283-notwick-v6-2026-12-10.md` §4.2), merged into the
v6 draft: `IsYangMillsV6` / `MillenniumYangMillsV6` of that draft are `IsYangMills` / `MillenniumYangMills` here
(which also carry Q284's rotation clause and Q285's representation choice).

**Proved here or in the files named:**
* `notWickTheoryOfNotWickOfFree` (S1, TRUE): `QFTCandidate.notWickTheory_of_notWickOfFree`
  (`Controls.TrivialAndFreeFail`).
* `v5ImpV6PartC` (S2 for Part C, TRUE): `Controls.V5.stressAndInteractionNoRotation_of_v5`. The draft's S2
  (`IsYangMills` v5 ⇒ v6) does not hold for the merged v6, which also asks the rotation clause (Q284) and, after the
  G8 fix F1, an automorphism condition on the chosen representation (Q285); its merged forms are
  `Controls.V5.isYangMills_of_v5Rot` and `Controls.V5.millennium_of_v5Rot`.
* `notOfWickV6` (C1, TRUE): `Controls.not_of_wick`, whose hypothesis is verbatim `¬ NotWickTheory`.
* `not_mutantNoLog` (M3 is FALSE): `f r = r⁻⁸` has `r⁸ f r = 1`.

**Stated only (proofs owed; each is a `Prop` with its intended verdict):** C2 `NotWickTheoryFailsOnConstants`, C3
`TraceLawExcludesPowerLaws`, C4 `NotOfPowerLaw` (TRUE); M1 `MutantJointFromSingle`, M2 `MutantThetaLawsExcludeWick`
(FALSE); option B (for comparison only): `GaussianHasZeroCumulant4` (TRUE), `MutantNonGaussianExcludesWick`
(FALSE). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.NotWickV6
open Function Filter Topology
open YangMills.Controls.V5

/-! ## 1. v6 is a weakening of v5 in the Wick clause (TRUE, proved) -/

/-- **S1 (TRUE).** The trace alone not Wick implies the theory not Wick. -/
def NotWickTheoryOfNotWickOfFree : Prop :=
  ∀ (T : QFTCandidate) (Θ : T.labels.carrier), T.NotWickOfFree Θ → T.NotWickTheory

theorem notWickTheoryOfNotWickOfFree : NotWickTheoryOfNotWickOfFree := by
  intro T Θ h
  exact QFTCandidate.notWickTheory_of_notWickOfFree T Θ h

/-- **S2, Part C (TRUE).** v5 Part C ⇒ Part C with the v6 Wick clause (the rotation clause of Q284 aside). -/
def V5ImpV6PartC : Prop :=
  ∀ (g : GaugeGroup) (T : QFTCandidate), StressAndInteractionV5 T g → StressAndInteractionNoRotation T g

theorem v5ImpV6PartC : V5ImpV6PartC := by
  intro g T h
  exact stressAndInteractionNoRotation_of_v5 h

/-! ## 2. Negative controls under v6 -/

/-- **C1 (TRUE).** `Controls.not_of_wick`, verbatim hypothesis, against v6. -/
def NotOfWickV6 : Prop :=
  ∀ (g : GaugeGroup) (T : QFTCandidate),
    (∃ (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) (P : T.labels.carrier → WickPolynomial k),
      ∀ (n : ℕ) (a : Fin n → T.labels.carrier) (y : Fin n → Spacetime), Injective y →
        T.schwingerAt a y = QFTCandidate.wickCorrelationOf W (fun i => P (a i)) y) → ¬ IsYangMills g T

theorem notOfWickV6 : NotOfWickV6 := by
  intro g T h
  exact Controls.not_of_wick g T h

/-- **C2 (TRUE; stated).** The clause bites on the trivial theory and on gauge-blind constant fields: a theory whose
Euclidean functions are products of constants (one per field) is a Wick theory with `k = 0` (each field the constant
Wick polynomial `c ℓ`; the empty family of slots has exactly one, empty, pairing). -/
def NotWickTheoryFailsOnConstants : Prop :=
  ∀ (T : QFTCandidate) (c : T.labels.carrier → ℂ),
    (∀ (n : ℕ) (a : Fin n → T.labels.carrier) (y : Fin n → Spacetime), Injective y →
      T.schwingerAt a y = ∏ i, c (a i)) → ¬ T.NotWickTheory

/-- **C3 (TRUE; stated; the free-theory guard, independent of the Wick clause).** The trace law excludes every
two-point function that is, near `0`, a finite sum of powers: `r⁸ log²(1/r) · Σ c_k r^{-d_k}` never tends to a
nonzero limit. So every scale-invariant theory (free massless gluons, any CFT, a generalized free field of definite
dimension) fails Part C. -/
def TraceLawExcludesPowerLaws : Prop :=
  ∀ (A : ℝ), A ≠ 0 → ∀ (m : ℕ) (c : Fin m → ℂ) (d : Fin m → ℝ) (f : ℝ → ℂ),
    (∀ᶠ r in 𝓝[>] (0 : ℝ), f r = ∑ k, c k * ((Real.rpow r (-(d k)) : ℝ) : ℂ)) →
    ¬ Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • f r) (𝓝[>] 0) (𝓝 ((A : ℝ) : ℂ))

/-- **C4 (TRUE; stated; from C3).** A candidate all of whose fields have power-law connected two-point functions
near `0` fails `IsYangMills` (v6) for every group with simple Lie algebra (also fails v5). -/
def NotOfPowerLaw : Prop :=
  ∀ (g : GaugeGroup) (T : QFTCandidate), g.IsSimple →
    (∀ Θ : T.labels.carrier, ∃ (m : ℕ) (c : Fin m → ℂ) (d : Fin m → ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), T.connectedPair Θ Θ r = ∑ k, c k * ((Real.rpow r (-(d k)) : ℝ) : ℂ)) →
    ¬ IsYangMills g T

/-! ## 3. Mutants (each must be FALSE) -/

/-- A hierarchy of Euclidean functions on a set of labels `L` (no axioms): the abstract shape of `T.schwingerAt`. -/
abbrev Hier (L : Type) := ∀ {n : ℕ}, (Fin n → L) → (Fin n → Spacetime) → ℂ

/-- The hierarchy is a joint Wick theory. -/
def JointWick {L : Type} (S : Hier L) : Prop :=
  ∃ (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) (P : L → WickPolynomial k),
    ∀ (n : ℕ) (a : Fin n → L) (y : Fin n → Spacetime), Injective y →
      S a y = QFTCandidate.wickCorrelationOf W (fun i => P (a i)) y

/-- The label `θ` alone is a Wick polynomial (the shape of `¬ NotWickOfFree θ`). -/
def SingleWick {L : Type} (S : Hier L) (θ : L) : Prop :=
  ∃ (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) (P : WickPolynomial k),
    ∀ (n : ℕ) (y : Fin n → Spacetime), Injective y →
      S (fun _ : Fin n => θ) y = QFTCandidate.wickCorrelationOf W (fun _ => P) y

/-- **M1 (must be FALSE; stated): "v6 is as strong as v5"**, at the level of hierarchies: one Wick label makes the
whole hierarchy Wick. Refutation (owed): `L = Bool`; on words of `true` only, the Gaussian hierarchy (`k = 1`,
`W ≡ 1`, `P = φ`); a word containing `false` at `n = 1` gives the time coordinate of the point. A Wick one-point
function is the constant coefficient, independent of the point, so the hierarchy is not jointly Wick. -/
def MutantJointFromSingle : Prop :=
  ∀ (L : Type) (S : Hier L) (θ : L), SingleWick S θ → JointWick S

/-- **M2 (must be FALSE; stated): "the trace laws exclude a Wick trace."** Refutation (owed; the Gaussian version of
the Q50b fake): `k = 1`, `P = φ`, `W x = f ‖x‖` with `f r = A (1 + a log L / L) / (r⁸ L²)`, `L = log(1/r)`. -/
def MutantThetaLawsExcludeWick : Prop :=
  ∀ (S : Hier Unit) (A a : ℝ), A ≠ 0 →
    Tendsto (fun r : ℝ => (Real.log r⁻¹ / Real.log (Real.log r⁻¹)) •
        ((r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) •
          (S (fun _ : Fin 2 => ()) (timeAxisPair r).ofLp - S (fun _ : Fin 1 => ()) (fun _ => 0) ^ 2)
          - ((A : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 ((a * A : ℝ) : ℂ)) →
    ¬ SingleWick S ()

/-- **M3 (must be FALSE): the trace law without its `log²`.** With the weight `r⁸` alone, C3 fails: `f r = A r⁻⁸`
(one power) has `r⁸ f r = A`. So the logarithm is what excludes the scale-invariant (free) theories. -/
def MutantNoLog : Prop :=
  ∀ (A : ℝ), A ≠ 0 → ∀ (m : ℕ) (c : Fin m → ℂ) (d : Fin m → ℝ) (f : ℝ → ℂ),
    (∀ᶠ r in 𝓝[>] (0 : ℝ), f r = ∑ k, c k * ((Real.rpow r (-(d k)) : ℝ) : ℂ)) →
    ¬ Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • f r) (𝓝[>] 0) (𝓝 ((A : ℝ) : ℂ))

/-- `r⁸ · r^(-8) = 1` for `r > 0`, as a complex number. -/
theorem pow8_smul_rpow_neg8 (r : ℝ) (hr : 0 < r) :
    (r ^ 8 : ℝ) • ((Real.rpow r (-8) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
  have h1 : Real.rpow r (-8) = (r ^ 8)⁻¹ := by
    rw [Real.rpow_eq_pow, show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [h1, Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 8 hr.ne')]

/-- **M3 is FALSE**: `A = 1`, `m = 1`, `c = 1`, `d = 8`, `f r = r^(-8)`. -/
theorem not_mutantNoLog : ¬ MutantNoLog := by
  intro h
  refine h 1 one_ne_zero 1 (fun _ => 1) (fun _ => 8) (fun r => ((Real.rpow r (-8) : ℝ) : ℂ)) ?_ ?_
  · filter_upwards with r
    simp
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (pow8_smul_rpow_neg8 r hr).symm

/-! ## 4. Option B, for comparison only (not recommended; stated) -/

/-- The connected four-point function at `y 0, …, y 3` of a one-label hierarchy `s`. -/
def cumulant4 (s : {n : ℕ} → (Fin n → Spacetime) → ℂ) (y : Fin 4 → Spacetime) : ℂ :=
  let s1 := fun i => s ![y i]
  let s2 := fun i j => s ![y i, y j]
  let s3 := fun i j k => s ![y i, y j, y k]
  s ![y 0, y 1, y 2, y 3]
    - (s1 0 * s3 1 2 3 + s1 1 * s3 0 2 3 + s1 2 * s3 0 1 3 + s1 3 * s3 0 1 2)
    - (s2 0 1 * s2 2 3 + s2 0 2 * s2 1 3 + s2 0 3 * s2 1 2)
    + 2 * (s1 0 * s1 1 * s2 2 3 + s1 0 * s1 2 * s2 1 3 + s1 0 * s1 3 * s2 1 2
          + s1 1 * s1 2 * s2 0 3 + s1 1 * s1 3 * s2 0 2 + s1 2 * s1 3 * s2 0 1)
    - 6 * (s1 0 * s1 1 * s1 2 * s1 3)

/-- Option B: the trace is not Gaussian (a nonzero connected four-point function somewhere). -/
def TraceNonGaussian (T : QFTCandidate) (Θ : T.labels.carrier) : Prop :=
  ∃ y : Fin 4 → Spacetime, Injective y ∧ cumulant4 (fun z => T.schwingerAt (fun _ => Θ) z) y ≠ 0

/-- **B-C (TRUE; stated).** A Gaussian label (a Wick polynomial of degree ≤ 1, symmetric kernels) has vanishing
connected four-point function at every injective `y`. -/
def GaussianHasZeroCumulant4 : Prop :=
  ∀ (S : Hier Unit) (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) (P : WickPolynomial k),
    (∀ j, ((P.mono j).length ≤ 1)) →
    (∀ a b x, W a b x = W b a (-x)) →
    (∀ (n : ℕ) (y : Fin n → Spacetime), Injective y →
      S (fun _ : Fin n => ()) y = QFTCandidate.wickCorrelationOf W (fun _ => P) y) →
    ∀ y : Fin 4 → Spacetime, Injective y → cumulant4 (fun z => S (fun _ => ()) z) y = 0

/-- **B-M (must be FALSE; stated).** "Option B excludes every Wick trace": refuted by `k = 1`, `W ≡ 1`, `P = φ²`
(`κ₄(X² − 1) = 48`). -/
def MutantNonGaussianExcludesWick : Prop :=
  ∀ (S : Hier Unit), SingleWick S () → ∀ y : Fin 4 → Spacetime, Injective y →
    cumulant4 (fun z => S (fun _ => ()) z) y = 0

end YangMills.Controls.NotWickV6
