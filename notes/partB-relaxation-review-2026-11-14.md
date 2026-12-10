# Adversarial review of the relaxed Part B (`LatticeOrigin`), 2026-11-14

Object: the uncommitted Part B of `decouple/IsYangMills.lean` (checksum `b20aa2ca…`, identical to
`bridge/IsYangMills.lean`). What changed against the committed version:

* spacings `1/denominator N` along any strictly increasing integer sequence with `D (N+1) ≤ B · D N` (`ratio`),
  instead of `1/(N+1)` for every `N`;
* couplings `beta N p` (spacing `N`, volume `p`) with `betaVolume`: `β N p → βinf N` as `p → ∞`, uniformly in `N`;
* coefficients `coeff N p i k` with `coeffVolume`: for each `N, i, k`, a limit as `p → ∞`;
* `closed` still uses extension coefficients `c N` that do not depend on the volume.

Reason for the change: `notes/gross-group-YM-audit-2026-11-14.md` §3.2, items 1 and 2 (a block-RG construction with
`D_N = Π b_k` and volume-tuned `β_{N,p}`, `c̃_{N,p,j}` fails the old Part B for reasons that are not physics).

Question: can a prover now meet Part B with something that is NOT the continuum limit of Wilson lattice Yang–Mills?

Method: reasoning about the definitions (`PublicWilson.lean`: `WilsonFamily`, `smear`, `Converges`;
`StrongSpec2.lean`: `TwoLoopRunning`, `LoopPolynomial`; `IsYangMills.lean` Part B), plus one Lean check (item a),
compiled in the Codespace. Compile status of the whole chain: section 6.

## 0. Verdicts in brief

| Item | Verdict |
|---|---|
| (a) volume-dependent coefficients | `coeffVolume` is **vacuous** (proved, section 1). The real change is: coefficients are arbitrary in `(N, p)`. That cannot change the lattice state, so it cannot select a phase or a subsequence of volumes, and genuine finite-size effects vanish anyway. Not a hole for the meaning of B. Fix: delete `coeffVolume` or replace it with a real (uniform, relative) condition; and correct the docstring. |
| (b) bounded ratio, cherry-picking | Bounded ratio excludes **sparse** sequences only. It does not exclude **arithmetic** selection (all `D` multiples of `m`, or 3-smooth, chosen adaptively among ratios `{2, 3}`) or **log-phase** locking (`D = 2^N`). Two `R` can give two `T`; both pass `IsYangMills`. Not a hole for the Millennium problem (JW does not ask universality); a documented weakening. "Every bounded-ratio sequence" is equivalent to the old every-spacing clause (interleaving), so there is no middle ground of that form. |
| (c) `betaVolume` vs `TwoLoopRunning` | Consistent, not redundant as formal clauses. `betaVolume`'s real content: the O(1) offset of `β` from the two-loop trajectory (the log of the lattice scale `Λ_L`) converges as the volume grows. For genuine Yang–Mills it follows from `converges` plus the mass scale; it is a cheap safeguard against per-volume scale tuning. Keep. |
| (d) `closed` with volume-independent extension coefficients | Not too weak for genuine fields (renormalization is UV; `c N` suffices). But `closed`'s HYPOTHESIS involves the realization's own fields, which the prover controls: a sign-alternating C-odd field voids the hypothesis for every C-odd polynomial, so the C-odd sector can be dropped. **Pre-existing** (old Part B: sign `(−1)^N`); the relaxation adds the channel `(−1)^{min(p,N)}`, which passes `coeffVolume`. Serious only for groups with C-odd loop traces (SU(n), n ≥ 3); empty for SU(2). Fix proposed (section 4). |
| Old known-failure table | Every row still holds (section 5); the "subsequence" row's wording should change. |

## 1. (a) Volume-dependent coefficients

### 1.1 `coeffVolume` constrains nothing

In `Converges`, at each fixed volume `p` only the tail `N → ∞` of `smear N p` matters, and `smear N p` depends on
the coefficients only through `coeff N p`. So for any array `c N p`, the array `c' N p := c N (min p N)`

* is eventually constant in `p` for each `N` (equal to `c N N` once `p ≥ N`), so it passes `coeffVolume`;
* agrees with `c N p` once `N ≥ p`, so every fixed-volume mesh limit, and hence `Converges`, is unchanged.

Checked in Lean (scratch file, not committed; compiled in the Codespace against the new `IsYangMills.lean`, see
section 6):

```lean
theorem coeffVolume_vacuous {g : GaugeGroup} (den : ℕ → ℕ+) (hden : StrictMono fun N => (den N).val)
    (beta : ℕ → ℕ → ℝ) (haar : MeasureTheory.Measure g.image) (hpr : MeasureTheory.IsProbabilityMeasure haar)
    (hh : haar.IsHaarMeasure) (Tok : Type) (P : Tok → LoopPolynomial)
    (c : (N p : ℕ) → (t : Tok) → Fin (P t).terms → ℂ) :
    (∀ N t k, ∃ z : ℂ, Tendsto (fun p => c N (min p N) t k) atTop (𝓝 z)) ∧
    ∀ U : {n : ℕ} → (Fin n → Tok) → Points n → ℂ,
      (wilson den hden beta haar hpr hh Tok P (fun N p => c N (min p N))).Converges id U ↔
        (wilson den hden beta haar hpr hh Tok P c).Converges id U
```

(Proof, 25 lines: part 1 by `tendsto_const_nhds.congr'` past `p ≥ N`; part 2 by `tendsto_congr'`, since the two
`smear N p` agree for `N ≥ p` after unfolding `smear`, `finiteMoment`, `mesh`, `place`, `wilson` and `min_eq_left`.
Axioms: propext, Classical.choice, Quot.sound.)

(The same trick does not work for `betaVolume`, which is uniform in `N`: section 3.)

So the relaxed Part B in effect allows **arbitrary** coefficients `coeff N p`. The docstring's "with a limit as the
volume grows" describes no constraint.

### 1.2 What arbitrary `coeff N p` can and cannot do

The coefficients act on the observables only: the measure at `(N, p)` is still the Wilson law at `β N p` with Haar
measure, on a periodic torus, at θ = 0. At each volume the prover chooses, for each field, a finite vector of
coefficients of a fixed stencil of loop traces (after the mesh limit: a renormalized combination of the same
monomials). So:

* **Tuning away finite-size effects** (e.g. a volume-dependent subtraction of the identity, so that `⟨O⟩_p` is exact
  at every `p`): allowed, and harmless. Genuine finite-size effects vanish as `p → ∞` anyway, so the limit is the
  same.
* **Selecting a phase**: impossible. A linear recombination of observables does not change the state. If the volume
  limit of the Wilson measures has several accumulation points, the correlations of the recombined fields are still
  correlations in those states.
* **Faking convergence of correlations**: only if two accumulation points `ω₁`, `ω₂` of the volume sequence are
  related by a map that carries the stencil combinations of one into those of the other (in practice a symmetry:
  `ω₂ = ω₁ ∘ C`, with the sign of the C-odd fields flipped). Then the prover can pass `converges` where the
  untransformed fields would not, but the limit `T` is then a restriction of `ω₁` itself: still Wilson lattice
  Yang–Mills. For unrelated accumulation points, finitely many coefficients per field cannot match the infinitely
  many constraints (all `n`, all tests, all mixed token lists) of `Converges`. This is an argument, not a proof.
* **Rescaling a field by a volume-dependent factor `h(p)`**: possible, but `T`'s normalization is fixed by Part C
  (Ward identity) and Part A (multilinearity), as before; a factor with no limit makes `converges` fail.

So no new witness. But Part B no longer says "the Wilson measures have a volume limit along all volumes"; it says
"there are volume-dependent identifications of the fields under which all correlations converge". The docstring
(and the known-failure table, section 5) should say so.

### 1.3 Proposed fix (either one)

Honest version: delete `coeffVolume`, and say in the docstring that the coefficients may depend arbitrarily on the
volume (it changes nothing, by 1.1).

Real constraint: uniform relative convergence (renormalization constants diverge with `N`, so the error is relative):

```lean
  coeffVolume : ∃ c : (N : ℕ) → (i : Index) → Fin (loops i).terms → ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ, ∀ p, P ≤ p → ∀ N i k, ‖coeff N p i k - c N i k‖ ≤ ε * ‖c N i k‖
```

Genuine Yang–Mills meets it with volume-independent coefficients. Whether the Gross-group construction does depends on
whether its RG-transported `c̃_{N,p,j}` have finite-volume corrections uniform in the RG depth, which their note does
not say. I recommend the honest version unless there is a reason to want the constraint.

## 2. (b) Bounded ratio and cherry-picking

### 2.1 What `ratio` excludes

`ratio` with `StrictMono` makes `log D_N` go to infinity with bounded steps (`≤ log B`). It excludes sparse
sequences (`D_N = 2^(2^N)`, or "the spacings where the artifacts happen to be small" chosen at super-exponential
gaps).

It does not exclude:

* **Adaptive choice among ratios `{2, 3}`**: every such sequence passes `ratio` with `B = 3`. The values lie in the
  3-smooth numbers `2^a 3^b`, a set of density zero, so adaptivity selects among uncountably many log-dense
  sequences.
* **Arithmetic selection**: all `D_N` multiples of a fixed `m`, or all even (so every torus side `(p+1)·D_N` is even).
* **Log-phase locking**: if the lattice correlations at fixed `p` oscillated in `log D` with period `log 2` (no limit
  over all spacings), `D_N = 2^N` samples one phase.

### 2.2 Does any of this let a non-Yang–Mills theory in?

No known mechanism. All three are failures of universality of the Wilson action, which nobody expects. The one
arithmetic effect known in this repository is the staggered-sign map (`targets/LUVSpec.lean`, `WrongSignSchedule`):
for groups containing `-1`, on even sides, the Wilson law at `−β` maps to the law at `β`. It relates a negative-β
schedule to Yang–Mills; Part B requires `β` near the positive two-loop trajectory, uniformly in `p`, so even sides give
nothing new.

### 2.3 Two different `R`, two different `T`

`IsYangMills g T` is existential over `R`. Two realizations with sequences `D` and `D'` could give two theories `T`,
`T'`, both passing `IsYangMills`, and `MillenniumYangMills` lets the prover pick one. Does it matter?

* If both are continuum limits of Wilson lattice Yang–Mills along log-dense sequences with two-loop couplings, the
  exact trace law and `closed`, each is a legitimate "Yang–Mills reached by the Wilson lattice", and the problem asks
  for existence. Jaffe–Witten do not ask universality or uniqueness; the "Known gaps" list already says so.
* Interleaving: if `D` and `D'` both pass `ratio`, their sorted union does too (with the larger `B`). So "the limit is
  the same for every bounded-ratio sequence" is equivalent to "the limit exists along every integer `D → ∞`", i.e.
  the old every-spacing clause (modulo volume dependence). There is no middle ground of the form "all sequences in the
  class".

Verdict: not a hole for the Millennium problem; a weakening against the old Part B that should be documented
(add to S2: "a construction along ONE log-dense sequence counts; universality is not asked").

### 2.4 Optional strengthenings (not recommended now)

Arithmetic and log-phase selection could be excluded without full universality by asking for realizations along
the affine images of the sequence (multiples kill log-phase locking, since `log m mod log b` is dense; the shift `r`
kills residue classes):

```lean
structure IsYangMills (g : GaugeGroup) (T : Candidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ R : LatticeOrigin g T, R.Valid ∧
    ∀ (m : ℕ+) (r : ℕ), ∃ R' : LatticeOrigin g T, R'.Valid ∧
      ∀ N, (R'.denominator N).val = m * (R.denominator N).val + r
  physics : T.StressAndInteraction g
```

This excludes the Gross-group construction again (its `D_N` are products of odd `b_k ≥ 3`), which is why I do not
recommend it. Full universality, if wanted, is simply the old clause:

```lean
  universal : ∀ (D : ℕ → ℕ+), StrictMono (fun N => (D N).val) →
    ∃ R : LatticeOrigin g T, R.Valid ∧ R.denominator = D
```

### 2.5 Note: the Gross-group sequence may fail `ratio`

Their `b_k ≥ 3` are odd and nondecreasing with `log b_N / log D_N → 0`: `b_k` may grow without bound, and then
`D_{N+1}/D_N = b_N` is unbounded and `ratio` fails. Only the bounded case (`b_k` eventually constant) passes. If the
point of the relaxation is to admit their construction, `ratio` could be weakened to their condition,

```lean
  ratio : Tendsto (fun N => Real.log ((denominator (N + 1)).val : ℝ) / Real.log ((denominator N).val : ℝ))
    atTop (𝓝 1)
```

which still excludes doubly exponential sparsity (`D_N = 2^(2^N)` has log-ratio `2`) but admits gaps growing like
`D_{N+1}/D_N = 2^{2N+1}` (`D_N = 2^{N²}`), a little more room for selection than bounded ratio. The conclusions of
2.2–2.3 are unchanged.

## 3. (c) `betaVolume` (uniform in `N`) against `TwoLoopRunning` (uniform in `p`)

Write `β N p = τ_N + δ(N, p)` with `τ_N = s L + (51/121) s log L`, `L = log D_N`.

* `TwoLoopRunning`: `|δ(N, p)| ≤ K` for all large `N` and all `p`.
* `betaVolume`: `δ(N, p)` converges as `p → ∞`, uniformly in `N`.

Consistent: `β N p = τ_N + δ(p)` with `δ(p) → 0` satisfies both. Neither implies the other: `β N p = τ_N + K sin p`
passes `TwoLoopRunning` and fails `betaVolume`; `β N p = 0` passes `betaVolume` and fails `TwoLoopRunning`.

Real content of `betaVolume`. The min-trick of 1.1 does not apply (uniformity in `N` reaches the tail `N ≥ p`).
Since only the tail `N → ∞` at each `p` matters, `betaVolume` amounts to (when the limits `δ_p := lim_N δ(N, p)`
exist): `δ_p` converges as `p → ∞`. An O(1) shift of `β` changes the lattice scale, `aΛ_L ∝ e^{−β/s}` up to the
two-loop factor, so `δ_p` is the log of the physical scale at volume `p`. `betaVolume` forbids tuning the physical
scale per volume.

Redundant for genuine Yang–Mills: with `δ_p` bounded (by `TwoLoopRunning`) and oscillating, the fixed-volume limits
would be Yang–Mills at scale `Λ_p` in boxes of side `p`; volume coefficients can rescale fields (`Λ_p^Δ`) but not
positions, and Yang–Mills has a mass scale, so `converges` already forces `Λ_p` to converge. Not harmful: it is cheap,
and it closes the per-volume scale channel without relying on the mass gap. Keep it.

Does it exclude a valid construction? The Gross group's `β_{N,p}` is tuned so that `N` RG steps reach a fixed `β̄`.
Their construction gives only the slope uniformly in `p` (and only one-loop), so it fails `TwoLoopRunning` anyway (item
3 of §3.2 of their note, deliberate). For a two-loop version, `betaVolume` would ask the finite-volume corrections to
the tuning to be uniform in the RG depth, which is plausible (they come from the last, coarse RG steps) but not shown.

## 4. (d) `closed` with volume-independent extension coefficients

### 4.1 The asymmetry itself is fine

`closed` asks completeness only for polynomials `P` with coefficients `c N`. This is the weaker obligation for the
prover (fewer families to cover). For genuine Yang–Mills it still tests every local loop polynomial: renormalization
(multiplicative constants, mixing, subtraction of lower operators and the identity) is a short-distance matter, and
volume-independent coefficients make the fixed-volume mesh limits exist. Allowing `c N p` in `closed` would be a
stronger obligation; genuine Yang–Mills presumably meets it too. Either is acceptable.

### 4.2 The hole: the prover's own fields enter `closed`'s hypothesis

The hypothesis of `closed` is `(R.extend P c).Converges id U`: convergence of all correlations of `P` **jointly with
the realization's fields**, whose coefficients the prover chooses. A prover can make the hypothesis false for a whole
sector of `P`s:

* Take `B = Im tr W_γ` (a loop polynomial: `(tr W_γ − tr W_{γ⁻¹}) / 2i`) for a loop `γ`. Charge conjugation `U ↦ Ū`
  maps `SU(n)` to itself, fixes the Haar measure and the Wilson action, and maps `B ↦ −B`. So every lattice
  correlation with an odd number of C-odd insertions vanishes exactly, at every `(N, p)`.
* Put `B` in the realization with coefficients `(−1)^{min(p, N)} b` (new form; passes `coeffVolume`) or `(−1)^N b` (old
  form). The realization's own correlations do not see the sign (odd counts vanish exactly, even counts are
  sign-free), so `converges` holds if it holds for the honest `B`.
* For any C-odd `P` with a nonzero correlation with `B` (e.g. `Im tr W_{γ'}` for another loop), the mixed function
  `⟨P B⟩` carries the sign `(−1)^p` (or `(−1)^N`), so it has no limit, and `closed` asks nothing about `P`.

So `T` may consist of the C-even fields plus the single C-odd field `B`. This reopens S1 (sub-sector field content)
in the C-odd sector. It is **pre-existing**: the old Part B allowed the same with `(−1)^N`. The relaxation adds a
second channel. Severity: serious in principle for groups with C-odd loop traces (`SU(n)`, `n ≥ 3`); empty for
`SU(2)` (traces are real). Mitigation in practice: the states `B · (C-even polynomials) · Ω` may already be dense in
the C-odd sector, in which case the Hilbert space and the gap are those of the full theory; not shown.

### 4.3 Proposed fix

Ask the hypothesis of `P` alone (its own correlations), and let the conclusion pick coefficients `c'` (allowed to
depend on the volume, to undo sign games in the realization) with the same self-correlations, under which the joint
family converges to `T` with some field `ℓ`:

```lean
/-- `P` alone, with coefficients `c N` (one token). -/
def alone (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) : WilsonFamily g :=
  wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar Unit (fun _ => P)
    (fun N _ _ => c N)

/-- `P` alone, with volume-dependent coefficients. -/
def aloneV (P : LoopPolynomial) (c : (N p : ℕ) → Fin P.terms → ℂ) : WilsonFamily g :=
  wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar Unit (fun _ => P)
    (fun N p _ => c N p)

/-- The realization plus `P` with volume-dependent coefficients. -/
def extendV (P : LoopPolynomial) (c : (N p : ℕ) → Fin P.terms → ℂ) : WilsonFamily g :=
  wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar (Option R.Index)
    (fun o => o.elim P R.loops)
    (fun N p o => match o with
      | none => c N p
      | some i => R.coeff N p i)

  -- in `Valid`, replacing `closed`:
  closed : ∀ (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) (U : {n : ℕ} → (Fin n → Unit) → Points n → ℂ),
    (R.alone P c).Converges id U →
    ∃ (ℓ : T.labels.carrier) (c' : (N p : ℕ) → Fin P.terms → ℂ),
      (R.aloneV P c').Converges id U ∧
      (R.extendV P c').Converges id (fun v => T.schwinger (fun k => (v k).elim ℓ R.field))
```

Why each part: the hypothesis no longer mentions the prover's fields, so it cannot be voided by them. `c'` may differ
from `c` (a sign flip to match the realization, or an honest renormalization where `c` was a sign game of its own),
but `aloneV … c'` must reproduce the same self-correlations `U`, so `c' = 0, ℓ = 0` is not available unless `U = 0`.
For genuine Yang–Mills with honest fields, `c' = c` works whenever `c` is honest. Cost: `closed` becomes a stronger
obligation (every self-convergent `P`, not only jointly convergent ones), which genuine Yang–Mills is expected to
meet (the joint limit of all local fields). The positive controls do not touch `closed` (`IsYangMillsPartial` omits
Part B), so nothing proved changes.

## 5. The old known-failure table under the new Part B

| Failure mode | Excluded by (old) | Still excluded? |
|---|---|---|
| constant field posing as a second unit (`e = 2·1`) | A: multilinearity | yes, Part A unchanged |
| rescaling a field to fit an amplitude | C: Ward normalization | yes; per-volume rescaling by coefficients does not change `T`'s normalization, which C fixes on `T` |
| generalized free field mimicking the two-point law | C: `NotWickOfFree` | yes, Part C unchanged |
| limits along a chosen subsequence of volumes; several phases | B: every volume; A: unique vacuum | yes: `Converges id` (every volume) unchanged; coefficients cannot change the state (1.2), so cannot select a phase; per-volume scale tuning closed by `betaVolume` (3). Spacings: ONE log-dense sequence now (2), not every spacing |
| the wrong group; the θ angle | B: Wilson action for `g` at θ = 0 | yes, unchanged |
| a strong-coupling (non-continuum) limit | B: two-loop running | yes: `TwoLoopRunning` still uniform in `p` and forces `β → ∞` along `log D_N → ∞` |
| sub-sector field content (S1) | B: `closed` | partly: C-odd sector escape, pre-existing, a second channel now (4.2) |

The table row in the file ("B: every volume, and a spacing sequence with bounded ratios") is correct; I would add
"coefficients may depend on the volume (observables only; the lattice state is the Wilson law)".

## 6. Compile status (GitHub Codespace [name redacted], 2026-11-14)

Uploaded from the working tree (uncommitted `IsYangMills.lean`, checksum `b20aa2ca…` in both copies) into `/tmp/pbx`
in the Codespace; every Lean command under `flock /tmp/ym-build.lock`. No proof needed any change: nothing outside
`IsYangMills.lean` touches the changed Part B fields, except the untracked `targets/LUVSpec.lean`, which the session
had already adapted (snapshot `7213b65d…` compiled; it has changed since).

| Project | Files | Result |
|---|---|---|
| `decouple/` (4.32.0 / 81a5d257) | PublicTheory, PublicWilson, ChallengeSpec, StrongSpec, StrongSpec2, IsYangMills, IsYangMillsControls, IsYangMillsPartial; TwoDSpec, TwoDContSpec, YMGapSpec, LUVSpec | all exit 0, no errors or warnings |
| `derive/` in `upstream/` (restored build cache) | StrongSpec, StrongSpec2, StrongSpec3, IsYangMills, IsYangMillsPartial, Rung1, Rung2, Rung3c–3f, IsYMPartial | all exit 0 |
| `bridge/` (4.35.0-rc4 / 1f414401, OSReconstruction cf0904e3) | `lake build`, every root incl. BridgeSchwinger2, RPLimit, ReverseBridgeSpec | 9915 jobs, success, no `sorry` |
| scratch (not committed) | `CoeffVolumeVacuous.lean` (section 1.1), `PartBFixCheck.lean` (the Lean text of sections 1.3, 2.4, 2.5, 4.3 typechecks) | exit 0 |

`#print axioms`, each exactly `[propext, Classical.choice, Quot.sound]`: `YangMills.Clean.not_of_connected_zero`,
`not_of_wick`, `partialPositiveControl`, `LatticeOrigin.coeffVolume_vacuous`; `YangMills.Bridge.isYangMillsBridge`,
`partAImpliesWightman`, `massGapImpliesSpectralGap`, `spectralPartUsed`, `assemblyUsed`, `easyPart`,
`kernelExtension`. `leanchecker` was not run.

Codespace cost: under contention from other agents every file took about 7 minutes (Mathlib import with page-cache
thrashing); the bridge build took 3 h 47 min.
