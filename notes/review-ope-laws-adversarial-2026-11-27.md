# Adversarial review of the OPE laws (Target v4 draft: laws 1 and 2 in Part C), Q29 (2026-11-27)

Reviewer: subagent, read-only on the Lean code (no Lean edits, no builds; the Codespace quota is used up). Reviewed:
a separate worktree of the working repository [path redacted], branch `ope-laws` @d379538, `git diff main -- decouple/IsYangMills.lean`
(the same diff is in `bridge/IsYangMills.lean`; `tools/check_copies.py` on the branch: all copies identical). Read in
full: `decouple/IsYangMills.lean` on the branch; `Hierarchy.timePair` (`decouple/ChallengeSpec.lean`), `Axis`,
`timeAxis` (`decouple/PublicTheory.lean`), `TwoLoopRunning` (`decouple/StrongSpec2.lean`); every Lean file that
destructures or builds `StressAndInteraction`. Background: `notes/study-ope-clauses-2026-11-27.md` (Q28), style of
`notes/review-o2-adversarial-2026-11-27.md`. The Gauntlet does not apply (no gap mechanism is proposed).

Own scripts (written for this review, not reusing `q28_*`; run on the maintainer's computer at nice 19, one core, under 3 min in all):
`notes/scripts/q29_review_tt.py`, `q29_review_ward.py`, `q29_review_running.py`.

## Verdict: NO FATAL PROBLEM. Law 1 OK. Law 2 OK (LOW concerns). The change cannot land as is: FIX NEEDED in four places outside the statement (MEDIUM)

| item | verdict | severity |
|---|---|---|
| Law 1 (`r⁸⟨T_ij T_kl⟩_c → (4 dim g/π⁴) I_{ij,kl}(e_t)`), truth for Yang–Mills | **OK** | none |
| Law 1, constants and signs incl. the mixed `(t,i),(t,i)` components | **OK**, verified by computation | none |
| Law 2 (`(L/log L)(r⁸L²⟨ΘΘ⟩_c − A) → −(102/121)A`), truth | **OK** | LOW (rests on the same perturbative premise as the trace law, one order further) |
| Law 2, usefulness | OK, but note: excludes nothing new, converges like `1/log L` with a Λ-dependent coefficient | LOW |
| Existential `Tij`, σ, improvements | **OK**: no loophole, no extra burden | none |
| Exclusion of genuine Yang–Mills (SO(3), quotients, representations) | **OK**: excludes none | none |
| Admits anything new | **no** (added conjuncts, same `Tij`, σ) | none |
| Lean text of the two laws | **OK** (from source; not compiled) | none |
| P1 not compiled, no Recheck | **FIX NEEDED** before landing | MEDIUM (process) |
| P2 `bridge/BridgeSchwinger2.lean:995` (`traceIsBridgeLabel`, PROVED) breaks | **FIX NEEDED** (one pattern) | MEDIUM |
| P3 `targets/ReductionSkeleton.lean` (`Realizes.partC`; `reductionSkeleton` PROVED) breaks; `targets/LUVSpec.lean` `PartC` no longer mirrors Part C | **FIX NEEDED** (a statement change to LUVSpec: Statement Gate) | MEDIUM |
| P4 `decouple/OPEProposal.lean` now redeclares `YangMills.Clean.OPE.*` | **FIX NEEDED** (retire or rewrite) | LOW |
| P5 docstring: three "Known gaps" bullets now false or stale; status/compile lines | **FIX NEEDED** (text below) | LOW–MEDIUM |

Five-line summary:
1. Law 1 is true for Yang–Mills with exactly these constants: free Maxwell `C_T = 4/π⁴`, all 256 Euclidean
   components on the time axis match the Lean `ttStructure` (exact SymPy), and the `T` used is Ward-normalized with
   σ = +1 in the Target's own form of the identity (numerical flux, 32 tests, all four `j`, including the mixed
   components). The `−1/2` of `(t,i),(t,i)` is right: the Ward identity forces `T_{ti}` = i × (Hermitian `T⁰ⁱ`).
2. Law 2: `−b₁/b₀² = −102/121` for every compact simple group (ratio invariant under any rescaling of the coupling or
   of `C_A`); symbolic expansion and a numerical RG flow with arbitrary `b₂`, `k₁`, scale and start value all
   give −0.842975 (Richardson in `1/log L`). The factor 2 relative to `51/121` is right for `L = log(1/r)`.
3. No sign depends on σ (both laws are quadratic in `T`); constant shifts `T + cδ·1` (which pass the Ward identity)
   drop out of connected functions; improvement terms make both limits diverge, so the choice of `Tij` is unique for
   the laws.
4. Law 2 adds proof burden and no exclusion power; it is a faithfulness clause that no numerical evidence can ever
   test (the remainder is `c/log L` with `c` of order `log Λ / b₀`; at `L = 10⁴` the quantity is −15.8 in one
   scheme, −1.5 in another). Keep it only as the user's choice (the study already rated it "optional").
5. The diff breaks two PROVED results (`traceIsBridgeLabel`, `reductionSkeleton`) and leaves stale docstring text;
   fixes are mechanical except LUVSpec, which is a mirror statement and goes through the Statement Gate.

## How the new clause reads (from the code, before the authors' claims)

Inside the existing `∃ (Tij) (σ), (σ = ±1) ∧ symmetric ∧ WardTranslation ∧ trace law ∧ NotWickOfFree ∧ Hermitian ∧
scalar`, two conjuncts are appended, about the SAME `Tij`:

* law 1: for all `i j k l : Fin 4`, `r ↦ r⁸ • connectedPair (Tij i j) (Tij k l) r` tends, as `r → 0⁺`, to the real
  number `4·finrank ℝ 𝔤 / π⁴ · ttStructure i j k l` (cast to ℂ). `connectedPair A B r` = `schwinger ![A,B] (timePair r)
  − S(A at 0)·S(B at 0)`; `timePair r` puts the two points at time coordinates `−r/2`, `+r/2`, spatial part 0, and the
  time coordinate is `Fin.last 3 = timeAxis`, the same axis `inversionTime` singles out (checked in `ChallengeSpec`
  and `PublicTheory`). Separation `r`, so `r⁸` is the right power (no `2⁸` slip).
* `ttStructure i j k l = (I_ik I_jl + I_il I_jk)/2 − δ_ij δ_kl/4`, `I = diag(1,1,1,−1)` (time last). This is the
  conformal spin-2 structure at `x̂ = ±e_t` (it is even in `x̂`, so the orientation of the pair is irrelevant).
* law 2: `TraceNLOLawWith Θ A a`: `(log r⁻¹ / log log r⁻¹) • ((r⁸ (log r⁻¹)²) • connectedTwo Θ r − A) → a·A` with
  `Θ = Σ_i Tij i i`, `A = 3·finrank/π⁴`, `a = −102/121`.

## 1. Truth for real Yang–Mills

### 1.1 Law 1, the constant `C_T = 4/π⁴` per gluon. Verdict: OK. Verified by computation

`q29_review_tt.py`: Euclidean Feynman-gauge propagator `⟨A_μA_ν⟩ = δ_μν/(4π²x²)`, `S = ¼∫F²`,
`T_μν = F_μα F_να − ¼ δ_μν F²`, exact Wick contraction (SymPy), separation 1 on axis 3, compared with a literal Python
transcription of the Lean `inversionTime`/`kron`/`ttStructure`:

* calibration `⟨F²F²⟩ π⁴ r⁸ = 48` (the number behind `A = 3 dim g/π⁴`);
* **all 256 components** of `r⁸⟨T_ij T_kl⟩` equal `(4/π⁴)·ttStructure(i,j,k,l)`: 0 mismatches;
* samples (×π⁴): `(tt,tt) = 3`, `(t0,t0) = −2`, `(01,01) = 2`, `(00,00) = 3`, `(00,11) = −1`, `(tt,00) = −1`,
  `(tt,t0) = 0`, `(01,02) = 0`; `Σ_i ttStructure(i,i,k,l) = 0` for all `k,l`; the free `Σ_i T_ii ≡ 0`.

Literature (general knowledge, not re-read for this review): Osborn–Petkou: free vector in 4D has
`C_T = 12 × C_T(real scalar) = 12 × 1/(3π⁴) = 4/π⁴`; Q28 matched Zoller–Chetyrkin eq. (4.1) independently. Consistent.

### 1.2 Law 1, normalization by the Target's Ward identity. Verdict: OK. Verified by computation

The worry: the law is only meaningful for the normalization the Target's `WardTranslation` fixes, written with
Euclidean derivatives in all four directions. `q29_review_ward.py` evaluates the Target's identity literally for free
Maxwell: `χ` → indicator of a ball of radius `R` around `x₀`, so the left side is `−∮ n_i ⟨T_ij(y) F_ab(x₀) F_cd(x₁)⟩
dS` (3-sphere, Gauss–Legendre 36×36×72), the right side `∂_j^{x₀}⟨F_ab(x₀)F_cd(x₁)⟩`, `x₁ = (0.4,−0.3,0.2,1.7)`. Result:
**σ = +1.000000 in all 32 tests**: all four `j` (so the sum over `i` includes the time-index components `T_{tj}` for
spatial `j`, and `T_{tt}` for `j = t`), four (B, q) pairs each, `R = 0.5` and `0.9` (equal flux: conservation).
So the `T` whose correlators were computed in 1.1 is exactly a Ward-normalized `Tij` with σ = +1, components and all.

### 1.3 Law 1, signs of the mixed components `(t,i),(t,i)`. Verdict: OK (−1/2 is right)

Three independent reasons:
* computation: 1.1 and 1.2 use the same Euclidean `T`; it is Ward-normalized (1.2) and gives `(t0,t0) = −2/π⁴`.
* analytic continuation (by hand): Minkowski conservation `∂_t T⁰ʲ + ∂_k Tᵏʲ = 0` with `t = −iτ` becomes
  `∂_τ(iT⁰ʲ) + ∂_k Tᵏʲ = 0` for the Schwinger functions. The Target's Ward identity is the Euclidean
  `Σ_i ∂_i T_ij` form, so it forces the label `Tij t k` to be `±i` times the Hermitian `T⁰ᵏ` (labels form a ℂ-space,
  so this is allowed; no other clause asks `T_{tk}` to be Hermitian: only `Θ` is). Then `⟨T_{tk} T_{tk}⟩ = i²⟨T⁰ᵏ
  e^{−rH} T⁰ᵏ⟩ < 0`.
* reflection positivity (general knowledge): `ΘT_{tk}(x) = −T_{tk}(θx)` (one time index), so `⟨ΘA·A⟩ ≥ 0` gives
  `⟨T_{tk}(−r/2)T_{tk}(r/2)⟩ ≤ 0`; `T_tt`, `T_kl` (zero or two time indices) give positive diagonal values.
A theory whose `Tij t k` were the Hermitian components would fail the Ward identity, not law 1.

### 1.4 Law 1 in the interacting theory. Verdict: OK. General knowledge (not computed)

`T` is conserved and finite (no anomalous dimension; Collins–Duncan–Joglekar), so by the RG
`⟨T_ij(x)T_kl(0)⟩ = x⁻⁸ Ψ_{ij,kl}(x̂; ḡ²(1/|x|))` with `Ψ(·; 0)` the free value of `dim g` Maxwell fields. Corrections:
`O(ḡ²) = O(1/L)` (several tensor structures appear beyond leading order, all multiplied by `ḡ²`), condensate terms
`O(r⁴Λ⁴)`. All go to zero. This needs only that the UV limit is `dim g` free gluons, weaker than the trace law (which
also needs the `ḡ⁴` factor). Wilson's gauge action has no doublers, so no extra UV species.

**Zero-limit components.** For `ttStructure = 0` (e.g. `(tt,t0)`, `(01,02)`, `(t0,12)`): the vector–scalar and
vector–tensor ones vanish exactly by SO(3) rotations about the time axis (no rank-1 or symmetric rank-3 invariant;
ε is antisymmetric); the rest are `O(ḡ²) → 0`. Imaginary parts: components with one `T_{tk}` carry a factor `i` but
vanish by the same SO(3) argument; the others are real. So the complex limit claimed (a real number) is right for
every `i j k l`.

**Consistency with Θ.** `Σ_i ttStructure(i,i,k,l) = 0` (computed), so law 1 gives `r⁸⟨Θ T_kl⟩ → 0` and
`r⁸⟨ΘΘ⟩ → 0`, as the trace law (`∝ 1/L²`) and `⟨ΘT⟩ ∝ ḡ²` require. No conflict between laws 1 and the trace law.
Note (harmless coincidence): the `(tt,tt)` coefficient `4·¾ = 3` equals the trace law's `3`; different objects.

### 1.5 Law 2, the coefficient `−b₁/b₀² = −102/121`. Verdict: OK. Verified by computation

`q29_review_running.py`:
* `b₀ = 11C_A/(48π²)`, `b₁ = 34C_A²/(3(16π²)²)` (pure YM; general knowledge: Caswell, Jones 1974; the group enters
  only through `C_A`): `b₁/b₀² = 102/121`, and `b₁/(2b₀²) = 51/121`, the number in `TwoLoopRunning`.
* **group independence and `h^∨` normalization:** under `g → λg` (any trace form, any normalization of `C_A`, e.g.
  `C_A = h^∨` or `2h^∨`), `b₀ → b₀/λ²`, `b₁ → b₁/λ⁴`; the ratio stays `102/121` (computed). Both powers of `C_A`
  match, so no group dependence survives.
* **leading amplitude, same conventions:** `Θ = −(b₀g²/2)F²_can`, `g² = 1/(2b₀L)`, `⟨F²F²⟩ = 48 dim/π⁴` give
  `A = 3 dim/π⁴`, `b₀`-free (computed). Consistent with the existing trace law.
* **the factor 2:** `1/ḡ² = 2b₀ℓ + (b₁/b₀) log ℓ + C + …`, `ℓ = log(μ/Λ) = L + log c`, so
  `ḡ⁴ = (2b₀L)⁻²(1 − (b₁/b₀²) log L/L + O(1/L))`: the square doubles `b₁/(2b₀²)`. Symbolic series (ε = 1/L, `log L`
  kept as an independent symbol): coefficient of `log L/L` = `−B₁/B₀²`; everything else at order `1/L` is
  `−2 log c − C/B₀ + k₁/(2B₀) + B₁/B₀²` (no `log L`). With `L' = log(1/r²) = 2L` the coefficient would halve; the Lean
  uses `log r⁻¹` both in `L²` and in `L/log L`, consistent with `A`. Correct as written.
* **what cannot change it:** the scheme (`ḡ' = ḡ(1 + cḡ²)`: `O(1/L)`), Λ and `μ = c/r` (`O(1/L)`), the two-loop term of
  `β/2g` (`(β/2g)² = (b₀ḡ²/2)²(1 + 2(b₁/b₀)ḡ²)`: `O(1/L)`, no log), the NLO coefficient `k₁` of `⟨[F²][F²]⟩`, `b₂`
  (`O(log L/L²)`), power corrections and IR renormalons (`O(r⁴Λ⁴)`), contact terms (at `r = 0` only), improvements
  (none for a scalar of dimension 4 in pure YM).
* **numerical RG flow** (60 digits; `u = 1/ḡ²`, `dℓ/du = 1/(2b₀ + 2b₁/u + 2b₂/u²)` integrated exactly, SU(3)),
  three settings `(b₂, k₁, u₀, c) = (0,0,10,1), (0.01,5,3,2), (−0.002,−7,50,0.3)`: raw values at `L = 10⁴…10⁴⁸`
  range from −78.8 to −0.90; extrapolated in `1/log L` from `L = 10³², 10⁴⁸`: **−0.842975** in all three
  (`−102/121 = −0.8429752`).

Premise (same kind as the trace law, one order further): `r⁸⟨ΘΘ⟩ = Φ(ḡ²(1/r))` with `Φ(a) = Φ₂a²(1 + O(a))`
as an asymptotic statement about the nonperturbative theory. The leading law needs `1 + o(1)`; law 2 needs
`1 + O(a)` (or `o(a log(1/a))`). Standard expectation, not a theorem anywhere. **Risk of falsity: low.**

### 1.6 Law 2, usefulness. LOW concerns (no fix required; user's choice)

* The remainder is `c₁/log L` with `c₁ ∝ −C/B₀ + …` (computed: the `ε¹` term without `log L`), i.e. of order
  `log Λ/b₀`, large and scheme-dependent. The quantity in the law is −15.8 at `L = 10⁴` (`r = e^{−10⁴}`) in one setting
  and −1.5 in another. As a limit it is correct; as a check it is invisible to any lattice or numerical evidence.
* It excludes nothing that Parts B and C did not already exclude (Q28 says the same). It adds proof burden: control
  of the physical correlator to relative `O(ḡ²)`, i.e. two-loop-accurate running of a continuum correlator, where the
  reviewed Target ties only the bare lattice coupling to two loops.
* It implies the leading trace law (Q28's `traceNLO_imp_trace`), so the leading conjunct becomes redundant (harmless).
A stronger but equally true alternative, if a cleaner form is wanted: `r⁸L²⟨ΘΘ⟩_c = A(1 − (102/121) log L/L) + O(1/L)`
(a big-O remainder). Not recommended over the present form: more burden, same zero exclusion power.

## 2. The existential choice of `Tij` and σ. Verdict: OK, no loophole, no over-strong burden

* **σ = −1:** if `(T, +1)` works, `(−T, −1)` works; both laws are quadratic in `T` (law 2 through `Θ` twice), so no
  sign changes. A prover cannot use σ to flip any constant.
* **What else passes the Ward identity:** (i) `T_ij + c δ_ij·1`: `∫∂_iχ = 0` for compact `χ`, so it passes; connected
  functions subtract it exactly (multilinearity), so both laws are unchanged; the Hermitian/scalar clauses survive
  for real `c`. Harmless. (ii) identically conserved improvements `∂∂Y`: in pure YM every gauge-invariant local field
  has dimension ≥ 4, so an improvement has dimension ≥ 6 and `r⁸⟨(T+X)(T+X)⟩ ∼ r⁻⁴/L²` diverges: law 1 FAILS for any
  improved tensor (the trace law already failed for an improved trace). So the laws pin `Tij` up to (i), and the
  burden is on the canonical `T` only, which satisfies them. (iii) A Ward-null field with faster decay would have to be
  a symmetric identically conserved tensor of dimension < 2: none in YM.
* **Lattice side:** the lattice `T` needs a finite renormalization `Z_T`, subtraction of the identity and mixing with
  `δ_μν F²` (Caracciolo–Curci–Menotti–Pelissetto 1990; gradient-flow renormalization, Suzuki 2013; general
  knowledge). The Target never mentions the lattice `T`: it asks for a continuum field satisfying the continuum Ward
  identity, inside the span of the lattice-limit fields. `Z_T` and the `F²` mixing are fixed by the Ward identity, the
  identity mixing drops out of connected functions. Law 1 adds no lattice demand beyond the one the Ward identity
  already made.
* **Contact terms:** laws 1 and 2 are at separated points (`r > 0`, `𝓝[>] 0`); contact terms are invisible. The Ward
  identity's own contact term is the one that fixes the normalization (1.2).

## 3. Lean-level reading (from source; not compiled). Verdict: OK

* `(r ^ 8 : ℝ) • connectedPair …` and `((… : ℝ) : ℂ)`: real scalar action on ℂ, a real limit cast to ℂ; parses as
  `((4·d)/π⁴)·ttStructure`. `-(102 / 121)` elaborates in ℝ (the argument type). In `TraceNLOLawWith`, `•` binds tighter
  than `-`, so it is `(L/log L) • ((r⁸L²) • c₂ − A)` as intended; `((A : ℝ) : ℂ)` is a no-op cast.
* `𝓝[>] 0`: only `r` near `0⁺` matters; `log log r⁻¹ > 0` for `r < 1/e`. At `r = 1/e` the division is by 0
  (Lean: `x/0 = 0`) and for `r ∈ (1/e, 1)` the log is negative: irrelevant to the filter.
* `connectedPair` vs `connectedTwo`: `![Θ, Θ]` and `fun _ : Fin 2 => Θ` are equal by `funext`/`Fin.cases`; one-point
  functions at `0` and squared vs product: the same. Q28's `connectedPair_self` states this; fine.
* Pair orientation: `ttStructure` is symmetric under `(ij) ↔ (kl)`, and the true correlator is too (permutation
  symmetry of `schwinger` + Euclidean inversion `x ↦ −x`, which is in SO(4) and fixes even-rank tensors).
* `def _root_.YangMills.Clean.OPE.inversionTime` inside `namespace Candidate` declares `YangMills.Clean.OPE.*`; the
  references `OPE.inversionTime`, `OPE.ttStructure` from `YangMills.Clean.Candidate` resolve to it (no other `OPE`
  namespace exists in the imports: only `Hierarchy.OPEPoints`-type names). The section variable `T` is not used, so it
  is not added as an argument. `if i = timeAxis` uses `DecidableEq (Fin 4)`. No issue seen; compile to confirm.
* `IsYangMillsControls.lean` (`rintro ⟨_, _, ⟨Tij, σ, _, _, _, hlim, _⟩⟩` and the `hwick` one) still matches: the
  trailing `_` absorbs the new conjuncts. `O2Controls.lean` uses `StressAndInteraction` only as a whole. OK.

## 4. Exclusions and admissions. Verdict: OK

* **Admits nothing new:** the new `StressAndInteraction` is the old one with two conjuncts added inside the same
  `∃ Tij σ`; it implies the old one by dropping them (Q28 drafted `IsYangMillsOPE.toIsYangMills`). Parts A, B and
  `MillenniumYangMills` are unchanged.
* **Excludes no genuine Yang–Mills:** both constants depend only on `finrank ℝ 𝔤 = dim G` and on `b₁/b₀²`, which is
  group-independent. SU(2) and SO(3) have the same Lie algebra: same constants. Non-simply-connected groups and
  quotients: the UV (`dim G` gluons, local RG) does not see the global form. Reducible or non-fundamental faithful
  representations: `g.lieAlgebra` is the same; the representation only enters the lattice action (Part B), not the
  laws. `so(2n+1)` vs `sp(2n)`: same dim, same laws (no new exclusion, none needed: Part B fixes the group).
  θ = 0 (Part B): the laws are the θ = 0 values; at short distance θ does not enter at any perturbative order anyway.

## 5. Findings that need a fix before the change lands (outside the two laws)

**P1 (MEDIUM, process).** The branch is not compiled (commit message; Codespace HTTP 402). "Proved"/"reviewed" status
cannot be claimed; the docstring's `Compiles: … Recheck passed 2026-11-24` line describes `main`, not this text.
Fix: compile `decouple` and `bridge`, Recheck, then update the line.

**P2 (MEDIUM): `bridge/BridgeSchwinger2.lean:995` breaks a PROVED theorem.** `traceIsBridgeLabel` does
`obtain ⟨Tij, σ, _, _, _, _, hNW, hherm, hscal⟩ := hP` and then uses `hscal` as the rotation statement; with the new
conjuncts `hscal : (∀ s, …) ∧ law1 ∧ law2`, so `⟨hherm, hscal⟩ : ScalarHermitian` fails. Exact fix:
`obtain ⟨Tij, σ, _, _, _, _, hNW, hherm, hscal, _⟩ := hP`. `isYangMillsBridge_of_rToE` depends on it.

**P3 (MEDIUM): `targets/ReductionSkeleton.lean` `Realizes.partC` breaks (`reductionSkeleton`, PROVED 2026-11-22).**
It builds `T.StressAndInteraction g` from `E.PartC g` (`targets/LUVSpec.lean:325`, documented as "as
`Candidate.StressAndInteraction`") with `refine ⟨…, ?_, ?_, ?_, ?_⟩`; the last goal is now a three-part conjunction
and the `intro s` bullet fails. Fix: add the two laws to `LUVSpec.PartC` (with an `E.connectedPair` mirroring
`connectedPair`), extend the `obtain`/`refine` patterns, and prove a transport lemma `Realizes.connectedPair_eq`
alongside `Realizes.connectedTwo_eq` (`ReductionSkeleton.lean:202`); law 2 transports with the same `congr'` as the
trace law. LUVSpec is a stated specification: changing it is a Statement Gate item (show the user the diff).
Alternative: leave LUVSpec as is and state the reduction for the old Part C only, which would make `reductionSkeleton`
no longer a reduction of the Target. Not recommended.

**P4 (LOW): `decouple/OPEProposal.lean`** declares `namespace OPE` with `inversionTime`, `kron`, `ttStructure` and
imports `IsYangMills`; now that the Target declares `YangMills.Clean.OPE.*`, the file would fail with duplicate
declarations if built (it is not a lakefile root, so nothing breaks today). Fix: delete its duplicate definitions and
`connectedPair`/`TraceNLOLawWith`, keep the controls against the Target's names (they become the controls of v4; move
them to `IsYangMillsControls.lean` or a sibling root so they are compiled and rechecked).

**P5 (LOW–MEDIUM): docstring of `IsYangMills.lean`, now false or stale.**
* "S3: the constants `3 dim g / π⁴` and `51/121` must hold exactly" → "S3: the constants `3 dim g / π⁴`,
  `4 dim g / π⁴` (with the tensor `I_{ij,kl}(e_t)`, Euclidean components: `(t,k),(t,k)` negative) and `102/121`
  (law 2; `51/121` in Part B) must hold exactly; a convention slip would make the problem unprovable. Rechecked
  2026-11-27 (notes/review-ope-laws-adversarial-2026-11-27.md)."
* "Agreement with perturbation theory beyond leading order (all orders, for all fields) is NOT required; only the
  two-loop running of the lattice coupling and the leading trace law." → "… is NOT required; only the two-loop running
  of the lattice coupling, the trace law to next-to-leading order (its `log L/L` term, fixed by the two universal
  β coefficients), and the leading stress-tensor two-point law."
* "The Ward identity fixes `Tij` only up to identically conserved improvement terms; for the trace this is harmless …
  Only `Θ` is used." → "… up to identically conserved improvement terms and constant shifts `c δ_ij·1`. Shifts drop out
  of every connected function. Improvements have dimension ≥ 6 in pure Yang–Mills (every gauge-invariant scalar has
  dimension ≥ 4), so they make the trace law and the stress-tensor law diverge: the laws are met only by the
  unimproved tensor. All components of `Tij` are used (the two-point law); its trace `Θ` in the trace laws."
* Header "Status: REVIEWED …" → add "Target v4 draft (laws 1, 2): adversarial review 2026-11-27 (this note), not
  compiled" until P1 is done.

## 6. Controls recommended (for P4's compiled controls file)

* sanity: `ttStructure` values `(tt,tt) = 3/4`, `(01,01) = 1/2`, `(t0,t0) = −1/2`, `(00,11) = −1/4`, `(tt,t0) = 0`;
  `Σ_i ttStructure i i k l = 0` (all already drafted in Q28).
* mutants (must be incompatible with law 1 / law 2): amplitude `2 dim g/π⁴` (a misremembered `C_T`) and
  `4 dim g/(256π⁴)` (the `2⁸` slip of a `±r` pair); the sign mutant `(t0,t0) = +1/2` (Hermitian `T_{t0}`), i.e. the
  structure with `|inversionTime|`; law 2 with `+102/121`, `−51/121` (the forgotten square) and `0`.
* witness: a theory with vanishing connected two-point functions fails law 1 (drafted).

## 7. Questions for outside experts (adds to Q28 §6)

1. Is it standard that the Euclidean Ward-normalized `T_{tk}` is `i` times the Hermitian `T⁰ᵏ`, so that
   `⟨T_{tk}T_{tk}⟩ < 0` on the time axis, and would an expert prefer the law stated for spatial components only (which
   avoids the convention) at no loss of content? (Reviewer view: keep all components; the Ward identity fixes them.)
2. For law 2: is the perturbative premise `Φ = Φ₂ḡ⁴(1 + O(ḡ²))` (nonperturbative asymptotics) any harder to
   establish than the leading `1 + o(1)`, in the eyes of a constructive field theorist?

## What was verified by computation vs general knowledge

* **Computed (this review, own scripts):** `⟨F²F²⟩ = 48/π⁴`; all 256 components of law 1 against the Lean
  `ttStructure` (time axis = Fin.last 3); Ward normalization σ = +1 in the Target's form, 32 tests incl. mixed
  components; `b₁/b₀² = 102/121` and its invariance under coupling rescaling; `A = 3 dim/π⁴` `b₀`-free; the symbolic
  `log L/L` coefficient and the absence of `log L` in all scheme/Λ/`k₁` terms; numerical RG flow → −0.842975 in three
  settings.
* **From the code (read):** `timePair` geometry, axis conventions, parsing and coercions, which files break (P2, P3,
  P4), the controls' `rintro` patterns.
* **General knowledge (not re-read):** non-renormalization of `T`; Osborn–Petkou `C_T`; the two-loop β for pure YM
  for every group; reflection positivity sign rule; absence of improvements below dimension 6 in pure YM; lattice `T`
  renormalization literature; power-suppression of condensate and renormalon terms.

## Process notes

* No Lean file edited; nothing built; nothing public. The Routes table row for Q29 is the session's to add.
* Scripts: `notes/scripts/q29_review_tt.py` (exact, ~1 min), `q29_review_ward.py` (numpy, seconds),
  `q29_review_running.py` (SymPy + mpmath, ~1 min).
