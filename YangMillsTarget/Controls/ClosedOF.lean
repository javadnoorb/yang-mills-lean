-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Controls/ClosedOF.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Statement
import YangMillsTarget.Controls.ConnectedGroups

/-! # Controls for option O-F of `closed` (Q165, 2026-12-05; adopted as Target v5 on 2026-12-05)

Option O-F adds to the hypothesis of `WilsonLatticeOrigin.ValidIn.closed` the convergence of the REFLECTION
PAIRING of the loop polynomial `P` (coefficients `c`): the two-point word `![false, true]` of `R.osPair P c`, i.e.
the two-point function of the lattice OS conjugate `(P.osConj, c̄)` (first point) with `(P, c)` (second point),
in the same order `o` (`WilsonFamily.ConvergesWordIn`). Record: `notes/gate-OF-2026-12-05.md`.

**(a) Consistency and sanity (proved).**
* `convergesWordIn_of_convergesIn`: `ConvergesWordIn` is the one-word slice of `ConvergesIn`.
* `ClosedCurrent` / `ValidInCurrent` / `IsYangMillsCurrent` / `MillenniumCurrent`: the clause BEFORE O-F
  (Statement at 862ebc1), verbatim; `validIn_of_current`, `isYangMills_of_current`, `millennium_of_current`: the
  current Target implies the O-F Target (O-F only weakens `closed`; every other clause is unchanged).
* `eval_osConj`: `osConj` IS the lattice OS conjugate: `(P.osConj)_{c̄} (U, x) = conj (P_c (θU, θx))`, with `θ` the
  time reflection of sites and links (`latticeReflSite`, `latticeReflect`, as in `targets/LUVSpec.lean`; lemmas
  ported from `targets/ReflectionClosedControls.lean`, Q44).
* `osConj_osConj_loops`: the conjugate of the conjugate has the original loops.

**(b) Mutant (FALSE, proved false).** `OSConjNoBar`: the conjugate WITHOUT complex-conjugated coefficients is the
OS conjugate. `not_osConjNoBar`: the constant polynomial with coefficient `i` refutes it.

**(c) Guards of the loophole table (proved where they are lattice identities).**
* `pairing_of_parity`: if `P` has definite reflection parity (`(P.osConj)_{c̄} = ζ · P_c` pointwise), the pairing
  hypothesis FOLLOWS from the own-moment hypothesis (O-F adds nothing for such `P`).
* `spatialPlaq_parity`: `a tr U_□ + ā tr U_□⁻¹` of a spatial plaquette has parity `ζ = 1` for every `a`: this covers
  `Re tr U_□` (`a = 1/2`) and the C-odd `Im tr U_□` (`a = -i/2`). So `pairing_spatialPlaq`: for these polynomials
  O-F's `closed` is triggered exactly when the current one is.
* `pairing_phase_invariant`: the pairing is blind to unimodular, spacing-dependent phases of the coefficients (in
  particular to signs `(-1)^N`): the hypothesis can never fail because of a sign or phase convention.
* `osPair_indep`: the pairing family depends on the realization only through its spacings, couplings and Haar
  measure, not on its fields, loops, coefficients or the candidate `T`: the realization cannot void it (the guard
  against a C-odd field whose sign alternates with the volume).

**(d) The free-U(1) clover `F⁺` (STATED, not proved).** `cloverFplus` (the 16 loops of `Im tr` of the clover
leaves of `F₀₁ + F₂₃`), `fplusCoeff` (`a⁻³ · (∓ i/2)`), and `FreeU1FplusExcluded`: at large fixed coupling in
compact U(1), the own moments converge (the CURRENT `closed` is triggered, and is false there at tree level: G8
Q160 §3.2) while the reflection pairing does not converge in either order (O-F's `closed` is not triggered).
Tree level: computed (`notes/gate-OF-2026-12-05.md` §3); Wilson measure: [heuristic]. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Controls.ClosedOF
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators
open YangMills.LoopPolynomial (pathRev timeFlip)

/-! ## (a) Consistency -/

theorem convergesWordIn_of_convergesIn {g : GaugeGroup} (C : WilsonFamily g) (o : LimitOrder)
    {U : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (h : C.ConvergesIn o U) {n : ℕ} (v : Fin n → C.Token) :
    C.ConvergesWordIn o v (U v) := by
  cases o
  · exact fun t => h n v t
  · exact fun t => h n v t

section current
variable {g : GaugeGroup} {T : QFTCandidate} (R : WilsonLatticeOrigin g T)

/-- The completeness clause BEFORE O-F (Statement.lean at 862ebc1), verbatim. -/
def ClosedCurrent (o : LimitOrder) : Prop :=
  ∀ (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) (U : {n : ℕ} → (Fin n → Unit) → Points n → ℂ),
    (R.single P c).ConvergesIn o U →
    ∃ (ℓ : T.labels.carrier) (c' : (N p : ℕ) → Fin P.terms → ℂ),
      (R.singleVol P c').ConvergesIn o U ∧
      (R.extendedVol P c').ConvergesIn o (fun v => T.schwinger (fun k => (v k).elim ℓ R.field))

/-- Part B in order `o` BEFORE O-F, verbatim. -/
structure ValidInCurrent (o : LimitOrder) : Prop where
  spans : Submodule.span ℂ (Set.range R.field) = ⊤
  twoLoop : TwoLoopRunning R.family
  converges : R.family.ConvergesIn o (fun v => T.schwinger (R.field ∘ v))
  closed : ClosedCurrent R o

/-- O-F only adds a hypothesis to `closed`: the current Part B implies the O-F Part B. -/
theorem validIn_of_current (o : LimitOrder) (h : ValidInCurrent R o) : R.ValidIn o :=
  ⟨h.spans, h.twoLoop, h.converges, fun P c U hU _ => h.closed P c U hU⟩

end current

/-- `IsYangMills` BEFORE O-F (v6: with v6's choice of representation, so that only `closed` differs). -/
structure IsYangMillsCurrent (g : GaugeGroup) (T : QFTCandidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ g' : GaugeGroup, Nonempty (g.image ≃ₜ* g'.image) ∧ g'.TraceSeesAutomorphisms ∧
    ∃ (R : WilsonLatticeOrigin g' T) (o : LimitOrder), ValidInCurrent R o
  physics : T.StressAndInteraction g

theorem isYangMills_of_current (g : GaugeGroup) (T : QFTCandidate) (h : IsYangMillsCurrent g T) :
    IsYangMills g T := by
  obtain ⟨g', he, hadm, R, o, hR⟩ := h.lattice
  exact ⟨h.qft, ⟨g', he, hadm, R, o, validIn_of_current R o hR⟩, h.physics⟩

/-- The Millennium problem BEFORE O-F. -/
def MillenniumCurrent : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMillsCurrent g T ∧ T.MassGap

/-- The current Target implies the O-F Target (O-F is weaker, never stronger). -/
theorem millennium_of_current (h : MillenniumCurrent) : MillenniumYangMills := by
  intro g hg hc
  obtain ⟨T, hT, hgap⟩ := h g hg hc
  exact ⟨T, isYangMills_of_current g T hT, hgap⟩

/-! ## (a) `osConj` is the lattice OS conjugate -/

section Lemmas
variable {g : GaugeGroup} {l : ℕ+}

/-- The time reflection of a site (as `targets/LUVSpec.lean`). -/
def latticeReflSite (x : Site l) : Site l := fun a => if a = timeAxis then -x a else x a

/-- The time reflection of a configuration (as `targets/LUVSpec.lean`): a time link from `x` becomes the
inverse of the time link ending at `θx`. -/
def latticeReflect (U : Configuration g l) : Configuration g l :=
  fun e => if e.2 = timeAxis then (U (latticeReflSite e.1 - Pi.single timeAxis 1, e.2))⁻¹
    else U (latticeReflSite e.1, e.2)

theorem latticeReflSite_invol (x : Site l) : latticeReflSite (latticeReflSite x) = x := by
  funext a; by_cases h : a = timeAxis <;> simp [latticeReflSite, h]

theorem refl_add_space (x : Site l) (i : Axis) (hi : i ≠ timeAxis) :
    latticeReflSite (x + Pi.single i 1) = latticeReflSite x + Pi.single i 1 := by
  funext a
  by_cases h : a = timeAxis
  · subst h; simp [latticeReflSite, Pi.single_eq_of_ne (Ne.symm hi)]
  · simp [latticeReflSite, h]

theorem refl_sub_space (x : Site l) (i : Axis) (hi : i ≠ timeAxis) :
    latticeReflSite (x - Pi.single i 1) = latticeReflSite x - Pi.single i 1 := by
  funext a
  by_cases h : a = timeAxis
  · subst h; simp [latticeReflSite, Pi.single_eq_of_ne (Ne.symm hi)]
  · simp [latticeReflSite, h]

theorem refl_add_time (x : Site l) :
    latticeReflSite (x + Pi.single timeAxis 1) = latticeReflSite x - Pi.single timeAxis 1 := by
  funext a
  by_cases h : a = timeAxis
  · subst h; simp [latticeReflSite]; ring
  · simp [latticeReflSite, h]

theorem refl_sub_time (x : Site l) :
    latticeReflSite (x - Pi.single timeAxis 1) = latticeReflSite x + Pi.single timeAxis 1 := by
  funext a
  by_cases h : a = timeAxis
  · subst h; simp [latticeReflSite]; ring
  · simp [latticeReflSite, h]

/-- The endpoint of a path from `x`. -/
def endpt : Site l → List (Axis × Bool) → Site l
  | x, [] => x
  | x, (i, true) :: rest => endpt (x + Pi.single i 1) rest
  | x, (i, false) :: rest => endpt (x - Pi.single i 1) rest

theorem holonomy_append (U : Configuration g l) (x : Site l) (γ δ : List (Axis × Bool)) :
    holonomy U x (γ ++ δ) = holonomy U x γ * holonomy U (endpt x γ) δ := by
  induction γ generalizing x with
  | nil => simp [holonomy, endpt]
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    cases b <;> simp [holonomy, endpt, ih, mul_assoc]

theorem endpt_append (x : Site l) (γ δ : List (Axis × Bool)) :
    endpt x (γ ++ δ) = endpt (endpt x γ) δ := by
  induction γ generalizing x with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    cases b <;> simp [endpt, ih]

theorem pathRev_cons (s : Axis × Bool) (γ : List (Axis × Bool)) :
    pathRev (s :: γ) = pathRev γ ++ [(s.1, !s.2)] := by
  simp [pathRev]

theorem endpt_pathRev (x : Site l) (γ : List (Axis × Bool)) : endpt (endpt x γ) (pathRev γ) = x := by
  induction γ generalizing x with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    rw [pathRev_cons, endpt_append]
    cases b
    · simp only [endpt, ih]; simp [endpt]
    · simp only [endpt, ih]; simp [endpt]

theorem holonomy_pathRev_endpt (U : Configuration g l) (x : Site l) (γ : List (Axis × Bool)) :
    holonomy U (endpt x γ) (pathRev γ) = (holonomy U x γ)⁻¹ := by
  induction γ generalizing x with
  | nil => simp [holonomy, endpt, pathRev]
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    rw [pathRev_cons, holonomy_append]
    cases b
    · simp only [endpt, holonomy, ih, endpt_pathRev, Bool.not_false]
      simp [mul_inv_rev]
    · simp only [endpt, holonomy, ih, endpt_pathRev, Bool.not_true]
      simp [mul_inv_rev]

theorem endpt_eq (x : Site l) (γ : List (Axis × Bool)) :
    endpt x γ = x + fun a => ((displacement γ a : ℤ) : ZMod l.val) := by
  induction γ generalizing x with
  | nil => funext a; simp [endpt, displacement]
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    cases b
    · rw [endpt, ih]; funext a
      by_cases h : a = i
      · subst h; simp [displacement]; ring
      · simp [displacement, Pi.single_eq_of_ne h]
    · rw [endpt, ih]; funext a
      by_cases h : a = i
      · subst h; simp [displacement]; ring
      · simp [displacement, Pi.single_eq_of_ne h]

theorem endpt_closed (x : Site l) {γ : List (Axis × Bool)} (hγ : displacement γ = 0) : endpt x γ = x := by
  rw [endpt_eq, hγ]; funext a; simp

theorem holonomy_pathRev (U : Configuration g l) (x : Site l) {γ : List (Axis × Bool)}
    (hγ : displacement γ = 0) : holonomy U x (pathRev γ) = (holonomy U x γ)⁻¹ := by
  have := holonomy_pathRev_endpt U x γ
  rwa [endpt_closed x hγ] at this

/-- The holonomy of the reflected field from the reflected site is the holonomy of the time-flipped path. -/
theorem holonomy_reflect (U : Configuration g l) (x : Site l) (γ : List (Axis × Bool)) :
    holonomy (latticeReflect U) (latticeReflSite x) γ = holonomy U x (timeFlip γ) := by
  induction γ generalizing x with
  | nil => simp [holonomy, timeFlip]
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    have ih' : ∀ y, holonomy (latticeReflect U) (latticeReflSite y) rest =
        holonomy U y (List.map (fun s => (s.1, if s.1 = timeAxis then !s.2 else s.2)) rest) := ih
    simp only [timeFlip, List.map_cons]
    by_cases hi : i = timeAxis
    · subst hi
      cases b
      · simp only [Bool.not_false, holonomy]
        rw [← refl_add_time x, ih']
        simp [latticeReflect, latticeReflSite_invol, holonomy]
      · simp only [Bool.not_true, holonomy]
        rw [← refl_sub_time x, ih']
        simp [latticeReflect, latticeReflSite_invol, holonomy]
    · cases b
      · simp only [holonomy, if_neg hi]
        rw [← refl_sub_space x i hi, ih']
        simp only [latticeReflect, if_neg hi, latticeReflSite_invol]
      · simp only [holonomy, if_neg hi]
        rw [← refl_add_space x i hi, ih']
        simp only [latticeReflect, if_neg hi, latticeReflSite_invol]

theorem conj_trace (u : g.image) : starRingEnd ℂ u.val.val.trace = (u⁻¹).val.val.trace := by
  have h : (u⁻¹).1.1 = star u.1.1 := rfl
  rw [h, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rfl

theorem trace_os (U : Configuration g l) (x : Site l) {γ : List (Axis × Bool)} (hγ : displacement γ = 0) :
    (holonomy U x (pathRev (timeFlip γ))).val.val.trace =
      starRingEnd ℂ (holonomy (latticeReflect U) (latticeReflSite x) γ).val.val.trace := by
  rw [holonomy_reflect, conj_trace, holonomy_pathRev U x (LoopPolynomial.timeFlip_closed hγ)]

/-- **`osConj` is the lattice OS conjugate**: with conjugated coefficients it evaluates at `(U, x)` to the
complex conjugate of `P` at the reflected configuration and site. -/
theorem eval_osConj (P : LoopPolynomial) (c : Fin P.terms → ℂ) (U : Configuration g l) (x : Site l) :
    P.osConj.eval (fun t => starRingEnd ℂ (c t)) U x =
      starRingEnd ℂ (P.eval c (latticeReflect U) (latticeReflSite x)) := by
  unfold LoopPolynomial.eval
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_list_prod, List.map_map]
  congr 1
  simp only [LoopPolynomial.osConj, List.map_map]
  congr 1
  refine List.map_congr_left fun γ hγ => ?_
  exact trace_os U x (P.closed t γ hγ)

end Lemmas

theorem pathRev_pathRev (γ : List (Axis × Bool)) : pathRev (pathRev γ) = γ := by
  simp [pathRev, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]

theorem timeFlip_timeFlip (γ : List (Axis × Bool)) : timeFlip (timeFlip γ) = γ := by
  simp only [timeFlip, List.map_map]
  conv_rhs => rw [← List.map_id γ]
  refine List.map_congr_left fun s _ => ?_
  obtain ⟨i, b⟩ := s
  by_cases h : i = timeAxis <;> simp [h]

theorem pathRev_timeFlip (γ : List (Axis × Bool)) : pathRev (timeFlip γ) = timeFlip (pathRev γ) := by
  simp only [pathRev, timeFlip, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  by_cases h : s.1 = timeAxis <;> simp [h]

/-- The conjugate of the conjugate has the original loops (`Θ² = 1` at the level of stencils). -/
theorem osConj_osConj_loops (P : LoopPolynomial) (t : Fin P.terms) :
    P.osConj.osConj.loops t = P.loops t := by
  simp only [LoopPolynomial.osConj, List.map_map]
  conv_rhs => rw [← List.map_id (P.loops t)]
  refine List.map_congr_left fun γ _ => ?_
  simp only [Function.comp_apply, id]
  rw [pathRev_timeFlip, pathRev_pathRev, timeFlip_timeFlip]

/-! ## (b) Mutant: the conjugate without conjugated coefficients is NOT the OS conjugate -/

/-- MUTANT (must be FALSE): `osConj` with the SAME (not conjugated) coefficients is the OS conjugate. -/
def OSConjNoBar : Prop :=
  ∀ (g : GaugeGroup) (l : ℕ+) (P : LoopPolynomial) (c : Fin P.terms → ℂ) (U : Configuration g l) (x : Site l),
    P.osConj.eval c U x = starRingEnd ℂ (P.eval c (latticeReflect U) (latticeReflSite x))

/-- The constant loop polynomial: one term, the empty product of loops. -/
def constPoly : LoopPolynomial where
  terms := 1
  loops _ := []
  closed _ γ hγ := by simp at hγ

theorem not_osConjNoBar : ¬ OSConjNoBar := by
  intro h
  have := h Controls.ConnectedGroups.su2Group 1 constPoly (fun _ => Complex.I) (fun _ => 1) 0
  simp [LoopPolynomial.eval, LoopPolynomial.osConj, constPoly] at this
  -- `this : I = -I` (or simp has already closed the goal)
  all_goals first
    | exact Complex.I_ne_zero this
    | (have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination this
       simp at h2)

/-! ## (c) Guards -/

section guards
variable {g : GaugeGroup} {T : QFTCandidate} (R : WilsonLatticeOrigin g T)

/-- Smeared moments of two Part-B-shaped families with the same lattice data whose insertion products are
proportional (factor `ζ`) are proportional. -/
theorem wilson_smear_mul (den : ℕ → ℕ+) (hden : StrictMono fun N => (den N).val) (beta : ℕ → ℕ → ℝ)
    (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure)
    {Tok Tok' : Type} (Q : Tok → LoopPolynomial) (Q' : Tok' → LoopPolynomial)
    (a : (N p : ℕ) → (t : Tok) → Fin (Q t).terms → ℂ) (a' : (N p : ℕ) → (t : Tok') → Fin (Q' t).terms → ℂ)
    {n : ℕ} (v : Fin n → Tok) (v' : Fin n → Tok') (ζ : ℂ)
    (h : ∀ (N p : ℕ) (l : ℕ+) (U : Configuration g l) (x : Fin n → Site l),
      ∏ i, (Q (v i)).eval (a N p (v i)) U (x i) = ζ * ∏ i, (Q' (v' i)).eval (a' N p (v' i)) U (x i))
    (N p : ℕ) (t : WilsonFamily.SeparatedTest n) :
    (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok Q a).smear N p v t =
      ζ * (WilsonLatticeOrigin.wilson den hden beta haar hp hh Tok' Q' a').smear N p v' t := by
  have hint : ∀ (l : ℕ+) (β : ℝ) (x : Fin n → Site l),
      (∫ U, ∏ i, (Q (v i)).eval (a N p (v i)) U (x i) ∂wilsonLaw g l β haar) =
        ζ * ∫ U, ∏ i, (Q' (v' i)).eval (a' N p (v' i)) U (x i) ∂wilsonLaw g l β haar := by
    intro l β x
    rw [← integral_const_mul]
    congr 1
    funext U
    exact h N p l U x
  simp only [WilsonFamily.smear, WilsonFamily.finiteMoment, WilsonLatticeOrigin.wilson, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [WilsonFamily.mesh, WilsonFamily.place]
  have key : ∀ A B I₁ I₂ : ℂ, I₁ = ζ * I₂ → A * (B * I₁) = ζ * (A * (B * I₂)) := fun A B I₁ I₂ e => by
    rw [e]; ring
  exact key _ _ _ _ (hint _ _ x)

/-- **Definite reflection parity: O-F adds nothing.** If `(P.osConj)_{c̄} = ζ · P_c` pointwise, the reflection
pairing converges whenever the own moments converge (to `ζ` times the own two-point limit). -/
theorem pairing_of_parity (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) (ζ : ℂ)
    (hζ : ∀ (N : ℕ) (l : ℕ+) (U : Configuration g l) (x : Site l),
      P.osConj.eval (fun k => starRingEnd ℂ (c N k)) U x = ζ * P.eval (c N) U x)
    (o : LimitOrder) {U : {n : ℕ} → (Fin n → Unit) → Points n → ℂ} (hU : (R.single P c).ConvergesIn o U) :
    (R.osPair P c).ConvergesWordIn o ![false, true] (fun x => ζ * U (fun _ => ()) x) := by
  have hsm : ∀ (N p : ℕ) (t : WilsonFamily.SeparatedTest 2),
      (R.osPair P c).smear N p ![false, true] t = ζ * (R.single P c).smear N p (fun _ => ()) t := by
    intro N p t
    refine wilson_smear_mul _ _ _ _ _ _ _ _ _ _ _ _ ζ (fun N p l U x => ?_) N p t
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, cond_true,
      cond_false]
    rw [hζ]
    ring
  have hint : ∀ t : WilsonFamily.SeparatedTest 2,
      (∫ x, t x * (ζ * U (fun _ => ()) x)) = ζ * ∫ x, t x * U (fun _ => ()) x := by
    intro t
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  cases o
  · intro t
    obtain ⟨e1, row, e2, e3⟩ := hU 2 (fun _ => ()) t
    refine ⟨e1, fun p => ζ * row p, fun p hp => ?_, ?_⟩
    · simp only [hsm]
      exact (e2 p hp).const_mul ζ
    · simp only [hint]
      exact e3.const_mul ζ
  · intro t
    obtain ⟨e1, col, e2, e3⟩ := hU 2 (fun _ => ()) t
    refine ⟨e1, fun N => ζ * col N, fun N => ?_, ?_⟩
    · simp only [hsm]
      exact (e2 N).const_mul ζ
    · simp only [hint]
      exact e3.const_mul ζ

/-- The scaling of a loop polynomial's value with its coefficients. -/
theorem eval_const_mul (P : LoopPolynomial) (a : ℂ) (c : Fin P.terms → ℂ) {l : ℕ+} (U : Configuration g l)
    (x : Site l) : P.eval (fun k => a * c k) U x = a * P.eval c U x := by
  simp only [LoopPolynomial.eval, Finset.mul_sum, mul_assoc]

/-- **The pairing is blind to unimodular phases of the coefficients** (for instance signs `(-1)^N`). -/
theorem pairing_phase_invariant (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) (ζ : ℕ → ℂ)
    (hζ : ∀ N, ‖ζ N‖ = 1) (N p : ℕ) (t : WilsonFamily.SeparatedTest 2) :
    (R.osPair P (fun N k => ζ N * c N k)).smear N p ![false, true] t = (R.osPair P c).smear N p ![false, true] t := by
  refine (wilson_smear_mul _ _ _ _ _ _ _ _ _ _ _ _ 1 (fun N p l U x => ?_) N p t).trans (one_mul _)
  · have hz : starRingEnd ℂ (ζ N) * ζ N = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ N]
      norm_num
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, cond_true,
      cond_false, map_mul]
    rw [eval_const_mul, eval_const_mul]
    linear_combination (P.osConj.eval (fun k => starRingEnd ℂ (c N k)) U (x 0) * P.eval (c N) U (x 1)) * hz

/-- **The pairing family does not see the realization's fields** (nor the candidate `T`): two realizations with the
same spacings, couplings and Haar measure have the same pairing family. -/
theorem osPair_indep {T' : QFTCandidate} (R' : WilsonLatticeOrigin g T') (hd : R.denominator = R'.denominator)
    (hb : R.beta = R'.beta) (hh : R.haar = R'.haar) (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) :
    R.osPair P c = R'.osPair P c := by
  obtain ⟨d, ds, r, b, bv, h, hpr, hinv, I, f, lp, cf⟩ := R
  obtain ⟨d', ds', r', b', bv', h', hpr', hinv', I', f', lp', cf'⟩ := R'
  cases hd; cases hb; cases hh
  rfl

/-- A plaquette loop in the spatial `(0, 1)` plane (time is axis `3`). -/
def spatialPlaqLoop : List (Axis × Bool) := [(0, true), (1, true), (0, false), (1, false)]

/-- `tr U_□` and `tr U_□⁻¹` of the spatial plaquette, as two terms. With coefficients `(a, ā)`: `Re tr U_□` for
`a = 1/2`, the C-odd `Im tr U_□` for `a = -i/2`. -/
def spatialPlaq : LoopPolynomial where
  terms := 2
  loops t := if t.val = 0 then [spatialPlaqLoop] else [pathRev spatialPlaqLoop]
  closed t γ hγ := by
    fin_cases t <;> simp at hγ <;> subst hγ <;> decide

/-- The coefficients `(a, ā)`. -/
def plaqCoeff (a : ℂ) : Fin spatialPlaq.terms → ℂ := fun t => if t.val = 0 then a else starRingEnd ℂ a

/-- **Sanity instance: the spatial plaquette `a tr U_□ + ā tr U_□⁻¹` has reflection parity `+1`** for every `a`. -/
theorem spatialPlaq_parity (a : ℂ) {l : ℕ+} (U : Configuration g l) (x : Site l) :
    spatialPlaq.osConj.eval (fun k => starRingEnd ℂ (plaqCoeff a k)) U x = 1 * spatialPlaq.eval (plaqCoeff a) U x := by
  have h1 : timeFlip spatialPlaqLoop = spatialPlaqLoop := by decide
  have h2 : timeFlip (pathRev spatialPlaqLoop) = pathRev spatialPlaqLoop := by decide
  have h3 : pathRev (pathRev spatialPlaqLoop) = spatialPlaqLoop := pathRev_pathRev _
  have hs : ∀ f : Fin spatialPlaq.terms → ℂ, ∑ t, f t = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    fun f => Fin.sum_univ_two f
  have hs' : ∀ f : Fin spatialPlaq.osConj.terms → ℂ, ∑ t, f t = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    fun f => Fin.sum_univ_two f
  unfold LoopPolynomial.eval
  rw [hs, hs']
  simp [LoopPolynomial.osConj, spatialPlaq, plaqCoeff, h1, h2, h3]
  ring

/-- **Guard (sub-sector exclusion, C-odd sector): for `Re tr U_□` and `Im tr U_□` of a spatial plaquette, and any
spacing-dependent `a N`, O-F's pairing hypothesis follows from the own-moment hypothesis.** -/
theorem pairing_spatialPlaq (a : ℕ → ℂ) (o : LimitOrder) {U : {n : ℕ} → (Fin n → Unit) → Points n → ℂ}
    (hU : (R.single spatialPlaq (fun N => plaqCoeff (a N))).ConvergesIn o U) :
    ∃ w : Points 2 → ℂ, (R.osPair spatialPlaq (fun N => plaqCoeff (a N))).ConvergesWordIn o ![false, true] w :=
  ⟨_, pairing_of_parity R spatialPlaq (fun N => plaqCoeff (a N)) 1
    (fun N _ U x => spatialPlaq_parity (a N) U x) o hU⟩

end guards

/-! ## (d) The free-U(1) clover `F⁺` (STATED) -/

/-- The four clover leaves at the base site in the `(i, j)` plane, all counterclockwise in `(i, j)`, and their
reverses (for `Im tr = (tr W - tr W⁻¹)/(2i)`). -/
def cloverLoops (i j : Axis) : List (List (Axis × Bool)) :=
  let leaves := [[(i, true), (j, true), (i, false), (j, false)], [(j, true), (i, false), (j, false), (i, true)],
    [(i, false), (j, false), (i, true), (j, true)], [(j, false), (i, true), (j, true), (i, false)]]
  leaves ++ leaves.map pathRev

/-- The 16 loops of the clover `F₀₁ + F₂₃` (self-dual; time is axis `3`). -/
def fplusLoops : List (List (Axis × Bool)) := cloverLoops 0 1 ++ cloverLoops 2 3

theorem fplusLoops_closed : ∀ γ ∈ fplusLoops, displacement γ = 0 := by decide

/-- The clover `F⁺ = F₀₁ + F₂₃` as a loop polynomial: one loop per term. -/
def cloverFplus : LoopPolynomial where
  terms := fplusLoops.length
  loops t := [fplusLoops.get t]
  closed t γ hγ := by
    rw [List.mem_singleton] at hγ
    subst hγ
    exact fplusLoops_closed _ (by simp)

/-- The coefficients `a⁻³ · (∓ i/2)` (`a = 1/den N`): `Im tr` of each leaf, amplified by `a⁻³`. -/
def fplusCoeff {g : GaugeGroup} {T : QFTCandidate} (R : WilsonLatticeOrigin g T) (N : ℕ) :
    Fin cloverFplus.terms → ℂ :=
  fun t => ((R.denominator N : ℕ) : ℂ) ^ 3 * (if t.val % 8 < 4 then -Complex.I / 2 else Complex.I / 2)

/-- **STATED, NOT PROVED** ([computed] at tree level: G8 Q160 §3.2 and `notes/gate-OF-2026-12-05.md` §3;
[heuristic] for the Wilson measure). In compact U(1) at any large fixed coupling, the `a⁻³` clover `F⁺` triggers the
CURRENT `closed` (its own moments converge, to a Gaussian with the artifact covariance) but NOT O-F's: its
reflection pairing (`‖F⁺(f)Ω‖²`-type, growing like `a⁻²`) does not converge in either order. -/
def FreeU1FplusExcluded : Prop :=
  ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ (g : GaugeGroup) (T : QFTCandidate) (R : WilsonLatticeOrigin g T),
    g.n = 0 → g.image = ⊤ → (∀ N p, R.beta N p = b) → ∀ o : LimitOrder,
      (∃ U : {n : ℕ} → (Fin n → Unit) → Points n → ℂ, (R.single cloverFplus (fplusCoeff R)).ConvergesIn o U) ∧
      ¬ ∃ w : Points 2 → ℂ, (R.osPair cloverFplus (fplusCoeff R)).ConvergesWordIn o ![false, true] w

end YangMills.Controls.ClosedOF
