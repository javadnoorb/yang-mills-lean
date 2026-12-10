# Pre-publication adversarial review of Target v4 as a whole (Q32, 2026-11-27)

Reviewer: subagent, read-only on Lean and on the drafts (no Lean file or draft edited; no build: the Codespace is
unavailable). Read as an outside expert who has never seen the project would read it.

Read in full: `ym-target/YangMillsTarget/{Statement,Lattice,Ingredients,Theory,Challenge}.lean`,
`Controls/{Negative,ConnectedGroupsSpec}.lean`, the statement lists and headers of `Controls/{OrderOfLimits,
ShortDistance,ConnectedGroups}.lean` and `Controls/Support/{NoBlindTrace,NoConstant}.lean`; the drafts
the publication drafts (README, TRANSPARENCY, CHANGELOG, CREDITS, CONTRIBUTING, NOTICE) [local path redacted] (state of
2026-11-27 ~17:50, after the Q33 reference fixes); the previous reviews
`notes/review-IsYangMills-prepublication-2026-11-24.md`, `notes/review-o2-adversarial-2026-11-27.md`,
`notes/review-ope-laws-adversarial-2026-11-27.md`; for context `decouple/IsYangMillsPartial.lean`,
`notes/gross-group-YM-audit-2026-11-14.md` §0/§3.3, `verify-logs/q31-target-snapshot-v4-2026-11-27.md`, ROADMAP Q27–Q36.
The kernel identity of `ym-target/` with `decouple/IsYangMills.lean` was taken as given (Q27/Q30 logs).

Script (own code; it reuses no q28/q29 script): `notes/scripts/q32_checks.py` (copy of
a scratch copy of the script [local path redacted]), SymPy + NumPy, nice 19, one core, under 1 min.

Tags: **[code]** = verified by reading the Lean; **[computed]** = by the script; **[GK]** = general knowledge,
not re-read for this review; **[physics]** = standard expectation, not a theorem.

---

## 0. Verdict

**NO FATAL PROBLEM.** I found no theory that satisfies `IsYangMills g T ∧ T.MassGap` without being (a Wilson-lattice
continuum limit of) Yang–Mills for `g`, and no clause that I expect to be false for real Yang–Mills. The structural
reason is unchanged since v1: Part B fixes the STATE (the Wilson measure for `g.image` at θ = 0, β on the two-loop
trajectory), `spans` + W1 cyclicity fix the Hilbert space, `closed` fixes the field content, and Part A then fixes the
Wightman theory. v3 (either order) and v4 (two laws) changed none of this: v3 is a disjunction in the order, v4 only
adds conjuncts on the same `Tij`, and the two do not interact (the laws are statements about the continuum `T`, whatever
order produced it).

What is wrong is mostly **text**, and two of those are publication blockers: the README's description of Part C and
the whole of TRANSPARENCY were not brought to v4 (D1, D2). One evidence gap needs saying in the drafts (E1: no
positive control is in the release). The Lean header has six small inaccuracies (H1–H6). One physics point about the
group class was not visible before v2 and is still there (G1: reducible representations).

| # | Finding | Kind | Severity | How verified |
|---|---|---|---|---|
| D1 | README describes Part C as v3 (no stress-tensor law, no NLO law, no Hermitian/scalar clause); "three short-distance laws" counted differently from TRANSPARENCY; JW table pointer goes to the pre-v3 table | stale public text | **SERIOUS** (blocker, text only) | [code] vs draft |
| D2 | TRANSPARENCY not updated for v4: no §2 rows for Q28/Q29/v4/Q27/Q30/Q31; §2 snapshot row points to the v3 log (`q26`), README to `q31`; §3 omits the v4 and renaming approvals; §5 "exact constants" lists 2 of 5; §5 open questions lack the v4 ones; §6 omits the Q31 round-1 scan failure | stale public text | **SERIOUS** (blocker, text only) | draft vs logs |
| E1 | No positive control in the release: nothing published shows that Parts A and C (v4) are jointly satisfiable; the working repo's partial positive control covers only A + Ward + leading trace law + Hermitian trace, against the pre-v4 Part C | evidence gap | **SERIOUS** (publication honesty) | [code] |
| G1 | "Every faithful representation" includes reducible ones such as `fund ⊕ m·adj` of SU(2) (connected, so v2 kept them): metastable centre-flipped links with fugacity `a^0.89` (m = 1) per link, so their density per physical volume diverges like `a^−3.1` in the continuum limit; expected harmless, not standard physics | scope / burden | MINOR | [computed] + [physics] |
| N1 | `NotWickOfFree`: with arbitrary kernels `W` the two-point function never excludes anything (solvable pointwise); exclusion lives entirely at n ≥ 3. True for YM [physics], proof burden unchanged (F2 of 2026-11-24) | burden (carried over) | SERIOUS as burden; user decision on record (keep, ask an expert) | [code] + argument |
| C1 | `closed`: full composite classification; rotating-coefficient worry F5(i); cross-order escape R2 | burden (carried over) | MINOR | [code] |
| R4 | mixtures rejected by W0 + `closed` only via the cluster theorem (not in Lean) | argument outside Lean (carried over) | MINOR | [GK] |
| L2 | NLO law rests on `Φ(a) = Φ₂a²(1 + O(a))` nonperturbatively | premise (carried over) | MINOR | [GK] |
| H1 | header: the trivial theory "passes A, B and the Ward identity": it does not pass B's `closed` if any renormalized loop polynomial has non-constant correlations (which genuine YM needs) | docstring overclaim | MINOR | [code] |
| H2 | header: "W0 includes a unique vacuum, so there is one phase": true only together with `closed` and the cluster theorem (R4) | docstring overclaim | MINOR | [code] |
| H3 | header: exact-constant list omits the one-loop slope `11 C_A/(24π²)` and the Casimir convention (`2N²` for SU(N)), which have zero slack too | docstring omission | MINOR | [code] + [computed] |
| H4 | header: `NotWickOfFree` bullet "B would have to exclude it" understates (B does; M5, 2026-11-24 item 2); TRANSPARENCY says so but the header was never fixed | stale docstring (known) | MINOR | [code] |
| H5 | header: "should be rechecked against the literature by the reviewer" (the amplitude) is stale after three independent rechecks; "at any order of correlation" is ambiguous | stale / ambiguous | MINOR | [code] |
| H6 | header: "Spin(N)" includes Spin(4) (not simple) and small N; `betaVolume` gloss "the bare coupling of the infinite-volume theory does not depend on the volume" muddled | wording | MINOR | [code] |
| D3 | TRANSPARENCY §5 "weaker" list omits: only the TRANSLATION Ward identity (no rotation/Lorentz Ward identity, `T` not required to generate Lorentz transformations; spins of fields not stated) | omission | MINOR | [code] |
| D4 | CONTRIBUTING lists only `3 dim g/π⁴`, `51/121` among the constants to attack | stale | MINOR | draft |
| D5 | sources for the v4 constants (Osborn–Petkou `C_T`; Zoller–Chetyrkin, matched in Q28) absent from TRANSPARENCY §4 and CREDITS | omission | MINOR | draft (grep) |
| D6 | CHANGELOG v4: no merge commit / log names (v1–v3 entries have them) | consistency | MINOR | draft |

Top 3 fixes: (1) D1 + D2: bring README Part C and TRANSPARENCY §2/§3/§5/§6 to v4 (text below, §6); (2) E1: say in
README "Controls" and TRANSPARENCY §5/§7 that the release has negative and mutant controls only, and what the working
repository's partial positive control does and does not cover; (3) H1–H6 in one docstring pass through the Statement
Gate (diff to the user), with G1 added to the known gaps and the expert questions.

---

## 1. Witnesses: is there a theory that passes and is not Yang–Mills?

Each witness against every clause; the column "blocked by" names the FIRST clause that fails (others may fail too).

| Witness | Blocked by | Notes | How |
|---|---|---|---|
| trivial (`H = ℂ`, labels `ℂ·1`, `Tij = 0`) | C trace law (`not_of_connected_zero`); also law 1 (`not_partC_of_connectedPair_zero`), NLO law, `NotWickOfFree` (the empty Wick polynomial `J = 0` reproduces it: 1 at n = 0, 0 for n ≥ 1) | it does pass A and the Ward identity; B's `closed` fails too whenever any renormalized loop polynomial converges non-trivially (H1) | [code] |
| `dim g` free Maxwell fields | C trace law (Θ ≡ 0), NLO law, `NotWickOfFree` | it PASSES A, the Ward identity (σ = +1, q29) and law 1 EXACTLY (all 256 components, [computed] here again with independent code): law 1 alone excludes nothing free | [computed] |
| generalized free fields, finite Wick polynomials of them | `NotWickOfFree` (Control 2), B | — | [code] |
| Wick polynomials of infinitely many GFFs | B (the state is the Wilson measure; `spans`) | not excluded by C (H4) | [code] |
| gauge-blind (constant) insertions | A + C via B: `blind_not_validIn`, both orders | proved | [code] |
| a sub-sector (stress-tensor sector, C-even sector) | `closed` (per polynomial, alone) | the C-odd sign-alternation trick fails because `closed`'s hypothesis has spacing-only coefficients `c` | [code] |
| mixture of phases | W0 `uniqueVacuum` + `closed` (+ cluster theorem, R4) | — | [code] + [GK] |
| decoupled extra sector, `YM ⊗ (gapped theory)` | `spans` + W1 `cyclicVacuum` | the extra factor has no labels, so cyclicity leaves no room for it | [code] |
| `YM_g ⊗ YM_g` (two copies, same `g`) | C: the full `Θ` has amplitude `6 dim g/π⁴ ≠ 3 dim g/π⁴`, law 1 has `8 dim g/π⁴`; keeping `Tij` of one copy breaks the Ward identity for the other copy's fields; and B | shows the exact constants do bite on doubled theories | [code] + argument |
| right UV, wrong IR (same short-distance laws, extra massless sector or different confinement) | B only: Part C is UV-only (`𝓝[>] 0`) | the IR is pinned only by the Wilson state; a different Λ is still YM | [code] |
| another group with the same `dim` (so(2n+1) vs sp(2n), e.g. Spin(7) vs Sp(3), dim 21) | B (Haar measure and Wilson action of `g.image`) | Part C cannot tell them apart: its constants depend on `dim g` and the group-independent `102/121` only | [code] |
| a product group G×G, U(N), finite or abelian groups | `IsSimple` (first conjunct and ideal condition) | — | [code] |
| disconnected images (O(2n), {±1}×SU(3)) | `ConnectedSpace g.image` (v2) | `connectednessRestricts` | [code] |
| θ ≠ 0 | B (the Wilson weight is real and positive) | — | [code] |
| strong-coupling / fixed-β limit | `TwoLoopRunning` (β ≥ sL − O(1), uniform in p) | — | [code] |
| subsequence in volume or spacing | `Converges id` / `ConvergesVolumeFirst` over all `p` and all `N` (mutants proved) | spacing SEQUENCE is the prover's (bounded ratios): documented | [code] |
| mixed orders (fields one order, `closed` the other) | one `o` in `ValidIn` (`ValidMixed` mutant) | — | [code] |
| rescaled or improved stress tensor | Ward normalization; improvements (dim ≥ 6) make both laws diverge; σ = −1 is harmless (laws quadratic) | — | [code] + [GK] |
| a different scalar posing as Θ | impossible: Θ is `Σ i, Tij i i` of the Ward-normalized `Tij` | — | [code] |
| volume-dependent coefficients to void `closed` | `closed`'s hypothesis uses `alone` (coefficients `c N` only, ∀-quantified) | — | [code] |
| junk values of Lean (`∫` of a non-integrable = 0, `fderiv` of a non-differentiable = 0, `x/0 = 0`) | `smooth` makes every integrand in the Ward identity and in `converges` continuous with compact support inside the separated set, hence integrable; `fderiv` of a smooth function is the derivative; the NLO law's division by `log log r⁻¹` is 0 only at `r = 1/e`, outside the filter's tail. In `closed`, a pathological `U` adds obligations (∀ U), never an escape | no trap | [code] |

**v3 × v4 interplay.** None found. The order `o` selects which Wilson limit `T` is; the laws then constrain `T`. If the
two iterated orders gave different theories (not expected: finite-size effects `e^{−mL}`), the prover could pick
either, and both are Wilson continuum limits for `g`: this is JW's open "which limit" question, not a fake witness
(R5 of the v3 review).

**Where the gate is.** Every row above that is not blocked by B is blocked by B as well. Part C alone is weak as an
identifier: free Maxwell passes law 1 exactly, Part C cannot see the group beyond `dim g`, and the working repository's
partial positive control shows that A + the Ward identity + the leading trace law + a Hermitian trace are met by
OpenAI's construction, which fails B (gross-group audit §0). This is correct design (Part C is the "agrees with
asymptotic freedom" clause), but an outside reader should be told that B is the clause that makes the theory
Yang–Mills (fix in §6, TRANSPARENCY §5).

## 2. Clauses that might be false for real Yang–Mills

| Clause | Verdict | How |
|---|---|---|
| trace law `A = 3 dim g/π⁴` | correct: `⟨F²F²⟩_c π⁴ r⁸ = 48` and `A = (b₀ḡ²/2)²·48 dim/π⁴·L² = 3 dim/π⁴`, b₀-free | [computed] |
| law 1 `(4 dim g/π⁴) I_{ij,kl}(e_t)` | correct for all 256 components, independent code (field-strength propagator from `∂∂(1/4π²x²)`, Wick of `T = FF − ¼δF²`, Lean `ttStructure` transcribed): 0 mismatches; `(tt,tt) = 3`, `(t0,t0) = −2`, `(01,01) = 2`, `(00,11) = −1`, `(tt,00) = −1`, `(tt,t0) = 0` (× π⁻⁴); Σᵢ ttStructure(i,i,k,l) = 0 | [computed] |
| NLO law `−102/121` | `b₁/b₀² = 102/121`, `b₁/(2b₀²) = 51/121` (the Part B number); the factor 2 is right for `L = log r⁻¹` (q29's RG flow) | [computed] + q29 |
| `TwoLoopRunning` slope `11 C_A/(24π²)` in the trace form `−Re tr(XY)/(n+1)` | correct, and **covariant under reducible representations** (new check): for SU(2) in fund ⊕ 1, fund ⊕ 3·1, fund ⊕ adj, fund ⊕ 2adj, fund ⊕ adj ⊕ 2·1, the slope ratio `s_R/s_fund` (Casimir in the R-form) equals the β ratio that keeps the classical continuum action fixed (1.5, 2.5, 0.5, 0.444…, 0.7: exact agreement). Casimir of SU(2) fund = 8 = 2N² | [computed] |
| Ward identity, as written | correct: the conditions "χ = 1 near x₀, 0 near each xs k" make every derivative-of-δ contact term `∂(δ(y−x₀)X)` integrate to 0 and isolate the translation term; σ = +1 for the canonical Euclidean `T` (q29, numerically) | [code] + q29 |
| conventions | time is `Fin.last 3` in `timePair`, `inversionTime`, `minkowskiSquare`; the Euclidean `T_tk = i T^{0k}`, `T_tt = −T^{00}`, `Θ_E = −T^μ_μ` (Hermitian, scalar); `charFun` sign and orderedTube orientation consistent with `φ(t) = e^{iHt}φ(0)e^{−iHt}` | [code] |
| group class | connected images, every faithful representation; G1 below | [code] |
| order of limits | either iterated order; R2 (cross-order escape) LOW | [code] |
| `closed` | believed true (composite renormalization to all dimensions); C1 | [physics] |
| `NotWickOfFree` | believed true; N1 | [physics] |
| unique vacuum | θ = 0, connected G: expected (Vafa–Witten for parity; local fields blind to flux sectors for SO(3)-type images) | [GK] |
| `MassGap` | the right Lorentz-invariant form (lightlike `q ≠ 0` included); equivalent to JW's energy gap given the spectral condition | [code] |
| Part A regularity (`smooth`, `continuationBound`, `boundaryIntegrable`) | standard for Wightman theories (forward-tube bounds) | [GK] |

**G1 (MINOR): reducible representations of connected groups.** The 2026-11-24 review raised thin `Z_k` defects for
`μ_k·SU(2)`; v2 removed disconnected images, but the same mechanism exists for CONNECTED images in reducible
representations, which `MillenniumYangMills` still quantifies over (each a separate obligation). For SU(2) in
`fund ⊕ m·adj` (m ≥ 1), the centre element `−1` is a local maximum of `Re tr_R` (the adjoint part dominates:
`4m > 1`), so flipping one link by `−1` is a metastable configuration costing `6β(1 − Re tr_R(−1)/d)`. With β on the
two-loop trajectory (`s_R` computed in the R-form) the fugacity is `a^E` with `E = 0.89, 0.50, 0.34, 0.26, 0.21` for
m = 1…5 [computed], so the number of flipped links per PHYSICAL volume grows like `a^{E−4}` (`a^{−3.1}` for m = 1)
while their density per lattice link → 0. For the fundamental (m = 0) it is not a local minimum and `E = 4.46`
anyway. Since the lattice-unit density → 0 and a Z₂ gauge field at diverging coupling is frozen, I expect the
continuum limit of local observables to be SU(2) YM [physics]; but it is a mixed-action continuum limit with a
UV-dense metastable defect gas, beyond standard results. Fix: either restrict to irreducible representations
(option (c) of 2026-11-24, user decision) or add a "Known gaps" bullet and an expert question ("for reducible
representations with an adjoint-dominated Wilson action, is the continuum limit of local observables pure YM of the
same group?"). Not a reason to change the statement now.

**N1 (carried over; sharpened).** Because `W` is an arbitrary function, the connected two-point function of a Wick
polynomial is a polynomial in `W(x)` at each `x`, solvable for any target value over ℂ: `NotWickOfFree` never fails
at n = 2. At n = 3 the connected function of a degree-d Wick polynomial is a finite sum of products of pair functions
(paths and triangles), which a generic interacting three-point function is not (it has genuinely three-body
dependence from two-loop vertex integrals) [physics]. So the clause is expected true and its proof needs control of a
connected three-point (or higher) function to that structural precision: no construction program delivers it. The
user's decision (2026-11-24: keep, ask an expert) stands; state this n ≥ 3 point in the expert question.

## 3. Is `MillenniumYangMills` well-formed?

* Quantifiers [code]: `∀ g, g.IsSimple → ConnectedSpace g.image → ∃ T, IsYangMills g T ∧ T.MassGap`; the realization
  `R` is existential inside `IsYangMills`; the gap is about the same `T`. Universes fine (`Candidate : Type 1`,
  `LatticeOrigin.Index : Type`).
* Not vacuously true: `hypothesesSatisfiable` (SU(2)); the negative controls exclude the trivial and Wick-free
  witnesses; `IsYangMills` is not trivially satisfiable (§1).
* Not vacuously false, as far as reading shows: no clause found inconsistent with another (law 1's zero trace agrees
  with the trace law's `1/L²` decay, `ttStructure_trace`; the NLO law implies the leading one, `traceNLO_imp_trace`).
  But no Lean evidence of joint satisfiability is published (E1).
* `MassGap` [code]: `∃ m > 0, E({q | q ≠ 0 ∧ q² < m²}) = 0`, with `E` the PVM that W0's `spectralRepresentation` ties
  to the translations for every state; `positiveEnergy` puts the spectrum in the closed forward cone, so spacelike
  `q` are irrelevant and lightlike `q ≠ 0` are excluded. Correct.
* Coercions [code]: real limits cast to ℂ (`((… : ℝ) : ℂ)`), `(σ : ℂ)`, `finrank ℝ g.lieAlgebra = dim G`; `•` binds
  tighter than `−` in `TraceNLOLawWith`; `-(102/121)` elaborates in ℝ. Fine.
* Junk-value traps: none (§1, last row).
* `existence along one sequence, no uniqueness`: ∃ T means a construction along ONE spacing sequence and ONE order
  counts even if other choices gave other limits. Documented; JW ask no uniqueness either.

## 4. Do the docstrings and the drafts say what the Lean says?

Lean header (`Statement.lean`), against the code:
* Parts A, B, C, the failure table and the order-of-limits text match the code [code], except H1–H6.
* H1: "the trivial theory (`labels = ℂ·1`, `H = ℂ`, `Tij = 0`, which passes A, B and the Ward identity)". It passes A,
  `spans`, `converges`, `twoLoop` and the Ward identity, but `closed` demands a label for every loop polynomial with
  converging own correlations, e.g. the renormalized plaquette, whose correlations are not constant if YM exists.
  Replace "passes A, B and the Ward identity" with "passes A, the Ward identity and every clause of B except
  possibly `closed`; the trace law is what PROVABLY excludes it".
* H2: "W0 includes a unique vacuum, so there is one phase" → "W0 includes a unique vacuum; with `closed`, this rejects a
  mixture of phases (by the cluster theorem, not formalized here)".
* H3: add to the exact-constants bullet: "the one-loop slope `11 C_A/(24π²)` with `C_A` computed in the trace form
  `−Re tr(XY)/(n+1)` (`2N²` for SU(N) in the defining representation)": a wrong slope makes β drift by `Δs·L` and no
  continuum limit exists.
* H4: replace "a Wick polynomial of infinitely many is not excluded by C (B would have to exclude it)" with "… is not
  excluded by C; B excludes it (the state is the Wilson measure)".
* H5: drop "it should be rechecked against the literature by the reviewer"; say "rechecked three times (2026-11-13,
  -24, -27; review notes)". Replace "at any order of correlation" by "no single Wick representation reproduces all its
  n-point functions".
* H6: "Spin(N) (N ≥ 3, N ≠ 4)"; `betaVolume` gloss: "β N p converges as the volume grows, uniformly in the spacing".

README:
* D1: the Part C bullet is the v3 text. Proposed: "**C.** A Ward-normalized symmetric stress tensor; its trace is
  Hermitian, a Lorentz scalar, not a Wick polynomial of finitely many generalized free fields, and obeys the
  asymptotic-freedom law to next-to-leading order; the full stress-tensor two-point function has the free-gluon
  short-distance law." "Three short-distance laws" → "short-distance laws for the stress tensor's two-point function
  and its trace (to next-to-leading order)". The pointer "the comparison table in
  notes/review-IsYangMills-prepublication-2026-11-24.md §4" → this note §5 (the old table says torus-first, includes
  disconnected groups and "no OPE clause").
* E1: README "Controls (what is proved)": add "All controls are negative or mutant controls and consistency checks
  between clauses. No control shows that Parts A–C are jointly satisfiable. In the working repository a partial
  positive control (not in this release; it needs the OpenAI library) shows Part A, the Ward identity, the leading trace
  law and a Hermitian trace satisfied by OpenAI's construction, for the text before v4; nothing covers Part B,
  `NotWickOfFree`, the scalar clause or the v4 laws."

TRANSPARENCY (D2, D3), against the Lean and the logs:
* §2 lacks rows for: Q28 study of OPE clauses; Q29 adversarial review (no fatal problem; P1–P5, of which P2/P3 were
  PROVED results in the working repository broken by the v4 diff and repaired); v4 merge with the maintainer's OK;
  Q27 renaming (kernel comparison); Q30 (v4 under the new names, recheck); Q31 snapshot recheck (round 1 FAIL of the
  strict word scan on "admit" in a docstring, reworded; round 2 PASS); Q33 reference check; this review.
* §2's last row "Recheck of this snapshot (`verify-logs/q26-target-snapshot-2026-11-27.md`)" is the v3 snapshot; the
  README says `q31-target-snapshot-v4-2026-11-27.md`. Fix to q31 (round 2, 887601f).
* §3 approvals end with "the order of limits (2026-11-27)": add the v4 laws and the renaming (2026-11-27).
* §5 "Exact constants `3 dim g / π⁴` and `51/121`" → "`3 dim g/π⁴`, `4 dim g/π⁴` with the tensor `I_{ij,kl}(e_t)`
  (Euclidean components; `(t,k),(t,k)` negative), `102/121`, `51/121` and the slope `11 C_A/(24π²)`".
* §5 "Weaker": add "only the translation Ward identity is asked: no rotation (Lorentz) Ward identity, so `T` is not
  required to generate Lorentz transformations, and the spins of fields are not stated" (the header already lists
  it). Also add "Part C alone does not identify Yang–Mills (free Maxwell meets law 1; Part C sees the group only
  through `dim g`): Part B does".
* §5 open questions: add (a) the `T_tk = i T^{0k}` convention and the sign of `(t,k),(t,k)` (q29 §7.1); (b) whether the
  NLO premise is harder than the leading one (q29 §7.2); (c) G1; (d) N1's n ≥ 3 form of the `NotWickOfFree` question.
* §6: add the Q31 round-1 scan failure and the v4 diff breaking two proved results before landing.
* §4 / CREDITS (D5): add H. Osborn, A. Petkou, Ann. Phys. 231 (1994) 311 (`C_T`; used from general knowledge in q29; this citation is also from general knowledge: check it as in Q33) and
  the Zoller–Chetyrkin paper Q28 matched (with how deeply it was read; Q33 lists it as text-extracted), with their
  reading depth.

CHANGELOG (D6): v4 entry: add the merge commit (6851cea, with Q27) and the log names (`q29-ope-laws`, `q31-…`).
CONTRIBUTING (D4): the constant list as in §5 above. NOTICE: consistent with the files [code].

## 5. Jaffe–Witten comparison, refreshed for v4

JW quotations as in the 2026-11-24 review §4 (official Clay text).

| JW requirement | Target v4 (Lean) | Relation | Changed since the 2026-11-24 table |
|---|---|---|---|
| Wightman (or OS) axioms, vacuum unique up to phase | Part A: W0–W3 + Euclidean functions as the analytic continuation (joint continuity, polynomial bounds, boundary values); `uniqueVacuum` | equivalent or stronger | unchanged |
| "compact simple gauge group G" | closed subgroup of U(n+1), connected, simple Lie algebra; EVERY faithful representation a separate obligation (reducible included); SO(3), SU(N)/Z_k included | stronger (representations; G1) | v2: connected only |
| "quantum Yang–Mills" (identification) | Part B: Wilson action for `g.image`, θ = 0, Haar prior, β on the two-loop trajectory up to O(1) uniformly in the volume, fixed-stencil loop polynomials, periodic tori, ONE prover-chosen spacing sequence with bounded ratios, iterated limits in EITHER order (one order for all clauses), no subsequence in either | stronger (a construction route; universality needed for other routes) | v3: either order (was torus-first only) |
| local operators ↔ gauge-invariant local polynomials in F and covariant derivatives | `spans` + `closed` (same order): the labels are exactly the limits of loop polynomials | equivalent in spirit; R2 cross-order gap | v3 adds R2 |
| a stress tensor | symmetric `Tij`, translation Ward identity with unit normalization, Hermitian Lorentz-scalar trace; law 1 pins every component's leading two-point function | weaker in one respect (no rotation/Lorentz Ward identity), otherwise equal | v4: law 1 |
| short-distance agreement with asymptotic freedom and perturbative renormalization; OPE with prescribed local singularities | two-loop running of the bare coupling; `⟨ΘΘ⟩_c` to NLO (`A`, `−(102/121)A`); `⟨T T⟩_c` leading (`T × T → 1`); nothing for other correlators, no general OPE | weaker (no OPE beyond the identity channel of T × T, no other fields) | v4: two laws added (was: leading trace law only) |
| "non-trivial" | `A ≠ 0` and `NotWickOfFree` | stronger (`NotWickOfFree`, N1) | unchanged |
| mass gap Δ > 0 (no spectrum of H in (0, Δ)) | `∃ m > 0, E({q ≠ 0, q² < m²}) = 0` | equivalent (Lorentz covariance) | unchanged |
| limits "as the spacing → 0 and the volume → ∞" (§6, no order) | either iterated order, periodic boundary conditions; not a diagonal limit | stronger than JW in the boundary conditions and the iterated form; weaker than v2 | v3 |
| uniqueness / universality | not asked (∃ one sequence, one order) | equal (JW ask neither) | unchanged |
| θ | θ = 0 | JW silent | unchanged |
| gauge-invariant sector only | no line operators, no gauge-field Hilbert space | equal in spirit (JW speak of local operators) | unchanged |

**TRANSPARENCY §5 against the Lean.** "Stronger" list: the Wilson route, group class, `NotWickOfFree`, `closed`, order
of limits, exact constants: each matches the code [code]; the constants list is stale (D2). "Weaker" list: the OPE
item is accurate (two laws plus the bare-coupling running); missing the rotation Ward identity (D3). "Other choices":
accurate. Net: not equivalent to JW; stronger in route, representations, non-triviality and boundary conditions;
weaker in short-distance agreement and in the stress tensor's Lorentz Ward identity. No deviation admits a non-YM
witness.

## 6. Proposed text (NOT applied; drafts and Lean untouched)

All in §4 above. Statement.lean items H1–H6 (and a G1 bullet) are a docstring change to a reviewed statement: Statement
Gate, diff to the user, kernel comparison rerun (comment-only), snapshot regenerated. The draft fixes D1–D6 and E1 need
no Lean change.

## 7. Questions for outside experts (additions)

1. (G1) For a connected compact simple group in a reducible representation whose Wilson action is adjoint-dominated
   (e.g. SU(2), fund ⊕ adj), metastable centre-flipped links have density `a^{0.89}` per link along the two-loop
   trajectory. Is the continuum limit of local observables pure Yang–Mills of the same group? Should a formal target
   ask for irreducible (or defining) representations only?
2. (N1) Since the two-point function never excludes a Wick representation with arbitrary kernels, `NotWickOfFree` is a
   statement about connected n ≥ 3 functions of Θ. Is there any known method to show that the connected three-point
   function of Θ in YM is not a finite sum of products of pair functions?

## 8. What was verified how

* [computed] (`notes/scripts/q32_checks.py`): law 1 for all 256 components against the Lean `ttStructure` (0
  mismatches); `⟨F²F²⟩ = 48/π⁴`; zero trace of `ttStructure`; `102/121`, `51/121`, `A` b₀-free; Casimir 8 for SU(2)
  fund; slope covariance for five reducible representations; centre-flip exponents for fund ⊕ m·adj.
* [code]: every Lean item in §1, §3 and §4; the draft-vs-Lean comparisons.
* [GK]/[physics]: cluster theorem, Vafa–Witten, non-renormalization of T, forward-tube bounds, composite renormalization,
  the three-body structure of interacting three-point functions, the frozen Z₂ phase at diverging coupling.

## Process

No Lean file or draft edited; no build; nothing public; no outreach. Files written: this note,
`notes/scripts/q32_checks.py`, a Routes-table row.
