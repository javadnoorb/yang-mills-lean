# Adversarial review of O2 (Target v3: either order of limits in Part B), Q25 part 2 (2026-11-27)

Reviewer: subagent, read-only on the code (no Lean edits, no builds; reasoning from source). Reviewed: worktree
a separate worktree of the working repository [path redacted], branch `o2-order-of-limits` @e81ac16, `git diff main..o2-order-of-limits` on
`decouple/PublicWilson.lean`, `decouple/IsYangMills.lean`, `targets/ReductionSkeleton.lean`; read in full
`decouple/IsYangMills.lean`, `decouple/PublicWilson.lean`, the W0/W2 part of `decouple/PublicTheory.lean`,
`TwoLoopRunning` / `LoopPolynomial` in `decouple/StrongSpec2.lean`, `decouple/O2Controls.lean` (statement list,
`orders_differ`, `blind_not_validIn`); background `notes/case-order-of-limits-2026-11-27.md`, headers of
`notes/isym-attack-2026-11-13.md` and `notes/review-IsYangMills-prepublication-2026-11-24.md`.
`tools/check_copies.py`: all copies identical (bridge/ copies of IsYangMills and PublicWilson match decouple/).

## Verdict: NO FATAL PROBLEM

No candidate was found that satisfies the new `IsYangMills` and is not Yang–Mills, and no way was found for a prover
to void `closed` or to manufacture convergence through the new branch. The change is a disjunction, so it cannot
exclude a theory that passed before. What it costs: one documentation inconsistency (MEDIUM, must fix before the
change lands: the "known gaps" S2 bullet still says infinite volume first needs a universality theorem) and two LOW
structural points (a polynomial that converges only in the order the prover did NOT choose escapes `closed`; and in
the volume-first order the volume dependence of coefficients is inert, so the stated reason for `c'` being
volume-dependent no longer applies there). No fix changes the statement's mathematical content; the one
statement-text change proposed is docstring-only (R1). An optional strengthening of `closed` (R2) is discussed and
NOT recommended.

Five-line summary:
1. Mixtures/phases (angle 1): NO EXPLOIT. Periodic tori give the same symmetric state in both orders; W0's unique vacuum (hence clustering) rejects a continuum mixture, and `closed` is what makes this guard bite (every converging phase-distinguishing polynomial must be a label).
2. Volume-dependent coefficients (angle 2): NO EXPLOIT. `closed`'s hypothesis uses `alone` (coefficients depend on the spacing only, and are universally quantified), so the prover's `coeff N p` and `c' N p` cannot void it; in volume-first the volume dependence is washed out by the inner limit.
3. Coupling (angle 3): NO EXPLOIT. `twoLoop` is uniform in the volume, so the infinite-volume coupling at each spacing is within K of the two-loop law; the continuum regime is forced exactly as before.
4. `closed` (angle 4): strength kept; S1 and the C-odd escape stay closed. LOW: cross-order escape (R2), theoretical, no mechanism known.
5. Genuine YM (angle 5): not excluded (disjunction); easier only in the intended way (F4's small-torus burden is dropped); still no subsequence in either limit; closer to Jaffe–Witten, though iterated limits on periodic tori remain a choice.

## How the new branch reads (from the code, before the authors' claims)

`ConvergesVolumeFirst`: for every `n`, tokens `v`, separated test `t`: (eventually in `p`, `t` fits the torus) and
there is `col : ℕ → ℂ` with, for EVERY `N`, `smear N p v t → col N` as `p → ∞` (all `p`), and `col N → ∫ t · S`
as `N → ∞` (all `N`). At fixed `N`, once the torus contains the support, `smear N p` is a FIXED finite sum over the
lattice sites of spacing `1/den N` in `supp t` (since `place` uses `valMinAbs`, the positions of those sites do not
depend on `p`), so the inner limit is exactly the infinite-volume limit of finitely many lattice moments at
coupling `β N p → βinf N`. `ConvergesIn` is a two-case `match`; `ValidIn o` uses the one `o` in `converges` and in
all three convergences of `closed`; `Valid := ∃ o, ValidIn o`; `IsYangMills.lattice : ∃ R, R.Valid`. The implicit
binder `{n}` in `U` is universally quantified in `closed` and plays no role. `ReductionSkeleton.originOf_valid`
picks `.torusFirst` (the (L-UV) clauses are torus-first), so the reduction is unchanged.

## Angle 1. Phases and mixtures in volume-first. Verdict: NO EXPLOIT. Severity: LOW (rests on a standard theorem not formalized here)

* At fixed spacing the limit along the full sequence of periodic tori is translation invariant and, where the Gibbs
  state is not unique, a mixture (the torus-symmetric one). This is also true in torus-first: finite tori are
  symmetric and the torus-first limit is the symmetric state of the continuum theory. So the change does not bring
  phase selection back in a new form; it moves the place where it could occur from the continuum (torus-first) to
  the lattice at fixed β (volume-first).
* Lattice bulk transitions at intermediate β (first-order for SU(N), N ≥ 5, Wilson action; G2; the SO(3) adjoint
  action's Z2-monopole transition) occur at finite β. `twoLoop` puts `β N p` within K of the two-loop trajectory for
  all large N, uniformly in p, so only finitely many spacings can sit at such a β. Finitely many N are irrelevant:
  the realization can put `coeff N p = 0` there and choose `β` freely there (twoLoop is only eventual), and the
  hypothesis of `closed` is triggered by ANY `c` that works, in particular one vanishing at those N (the limit `U`
  does not change). So small-N pathologies can neither help nor block a prover.
* A mixture in the continuum limit (weights converging) would make every phase-distinguishing loop polynomial
  converge to mixture values; `closed` then forces those polynomials (as fields `ℓ`) into the labels; with W0's
  `uniqueVacuum` (translation-invariant vectors are multiples of the vacuum) and `positiveEnergy`, the Wightman
  functions cluster (standard: uniqueness of the vacuum ⇔ cluster property under the spectrum condition), and via
  `root` (equality at strictly time-ordered points) the Schwinger functions of labels cluster in Euclidean time. A
  nontrivial mixture of two distinct clustering states does not. So the unique-vacuum clause, as written, is strong
  enough, BUT only because of `closed`: without `closed` the prover could keep only phase-blind fields.
* Mixture with OSCILLATING weights: then the phase-distinguishing polynomials do not converge and escape `closed`.
  The phases differ in action density (latent heat at a first-order point), so `Θ` itself would not converge;
  Part C then fails. In the continuum regime no such coexistence is expected. Same in both orders.
* Center symmetry: loop polynomials have zero displacement (contractible loops), so Polyakov-loop / center
  breaking is invisible to every field in both orders; volume-first even avoids the small tori where it occurs.
* What would make this airtight in Lean: a lemma that `QFTAxioms` implies Euclidean clustering of label correlations
  (needs the cluster theorem; not cheap). Recommended as documentation plus expert question Q2, not as a blocker.

## Angle 2. Volume-dependent coefficients. Verdict: NO EXPLOIT. Severity: LOW (R3, a docstring point)

* Voiding `closed`: its hypothesis is `(R.alone P c).ConvergesIn o U` with `c : ℕ → ...` depending on the spacing
  only, universally quantified. The prover's levers on it are `den`, `β` (and `o`); NOT `coeff` or `c'`. So the
  `orders_differ`-type coefficients ([p ≤ N]) cannot be used to make an unwanted polynomial fail the hypothesis.
* β as a lever: in volume-first only `βinf N` matters for the inner limit (uniform convergence `betaVolume`); an
  oscillation of `β N p` around a transition point (βc ± (−1)^p/p) could make an inner limit fail, but only at
  spacings whose `βinf N` is a transition point, i.e. finitely many (angle 1), which a hypothesis-side `c` vanishing
  there neutralizes. Oscillation of the bounded offset `β − (two-loop)` in N changes the physical scale by a bounded
  oscillating factor; this destroys convergence of EVERY non-scale-invariant correlation, the prover's own `Θ`
  included, so it cannot be used selectively (same in both orders).
* Manufacturing convergence: in volume-first, at fixed N the moments are multilinear in the coefficient vector
  `a(N,p)` and the lattice moments converge in p; convergence of all n-point smears forces `a(N,p)` to converge up
  to directions with identically vanishing contributions or a symmetry sign (e.g. a C-odd field's sign), i.e. the
  inner limit is the infinite-volume lattice field with an N-dependent coefficient. An amplification
  `λ_p → ∞` along a direction with exponentially small finite-volume one-point function (P − ⟨P⟩∞) blows up the
  two-point function, so it is impossible for all n. Net: volume dependence of `coeff` and of `c'` is inert in
  volume-first. This makes the first conjunct of `closed`'s conclusion (`aloneV P c'` has the same own correlations)
  at least as strong as in torus-first.
* Escapes through `c'`: the prover chooses `c'` and `ℓ`; to satisfy the conclusion it must still produce a label
  `ℓ` whose joint correlations with the given fields equal the lattice joint limits. Killing P with `c' = c·[p ≤ N]`
  fails the first conjunct (own correlations would be 0 ≠ U). A C-odd `P` against C-even-only given fields forces
  `ℓ` in the span of the given fields (`Submodule.span` is algebraic: finite combinations) with `⟨ℓ, field_j⟩ = 0`
  for all j, so `⟨ℓ ℓ⟩ = 0` by multilinearity, contradicting `⟨P P⟩ ≠ 0`. So C-odd content must be in the realization.
* R3 (docstring): `ValidIn`'s docstring says `c'` may depend on the volume "to undo sign conventions of the
  realization". In volume-first a realization that sign-alternates a field in p does not converge (its odd joint
  correlations with C-even fields alternate), except where the alternation is invisible; the reason applies to
  torus-first. Harmless; say so in one sentence (text in Fixes).

## Angle 3. `betaVolume`, `TwoLoopRunning` and volume-first. Verdict: NO EXPLOIT. Severity: NONE

`TwoLoopRunning`: `∀ᶠ N, ∀ p, |β N p − s L − (51/121) s log L| ≤ K`. Taking `p → ∞` (betaVolume) gives the same
bound for `βinf N`. So the coupling of the infinite-volume lattice theory at spacing N is on the two-loop trajectory
up to O(1), β → ∞, and with asymptotic scaling the lattice correlation length is of order `den N` (physical length
of order one): the continuum regime is forced exactly as in torus-first. A strong-coupling (fixed-β) infinite-volume
limit, the natural home of cluster expansions, is still excluded. Both `∀ p` in twoLoop and the uniformity in N of
betaVolume are more than volume-first needs, but harmless (the prover may take β independent of p).

## Angle 4. Strength of `closed` in volume-first. Verdict: kept; one LOW cross-order escape (R2)

* S1 (sub-sector): blocked as before; the hypothesis mentions only `P`.
* C-odd sign-alternation escape: blocked as before (hypothesis is per polynomial, alone). In volume-first the
  realization cannot even sign-alternate in p usefully (inert, angle 2); it could alternate in N, but then its own
  C-odd/C-even joint correlations fail to converge.
* R2 (cross-order escape). With one order `o` for all clauses, a polynomial whose own correlations converge in the
  OTHER order but not in `o` is not covered by `closed`. A prover who picks `o` could therefore escape every sector
  that converges only in the order not chosen. Concrete candidate mechanism, pre-existing in torus-first: a
  polynomial whose continuum limit fails on the smallest tori (p = 0, side 1 in physical units, where torons and
  center breaking live) fails the torus-first hypothesis for test functions fitting that torus, while converging in
  volume-first. No such polynomial is known (UV renormalization is local and volume-independent; Bałaban's UV
  stability is on a fixed torus), and the prover's own fields (Θ in particular) would have to converge on the same
  small tori. Severity LOW. Possible strengthening (NOT recommended): hypothesis "converges in either order",
  conclusion in `o`. For genuine YM this demands a proof that the two iterated limits agree for every composite
  (`notes/case-order-of-limits` §4.2), a burden Jaffe–Witten do not impose. Recommended instead: document, and ask
  experts (Q1).
* The case note (§6) recommended that `closed` get "the same disjunction, per polynomial"; the implementation uses
  ONE order for all clauses. The implementation is the safer reading (a prover cannot pick the fields' order and
  `closed`'s order separately); the note's wording should be reconciled when it is next edited.

## Angle 5. Exclusion of genuine Yang–Mills; easier in a way that matters? Verdict: NO EXPLOIT. Severity: NONE

* `Valid := ∃ o, ValidIn o` and `valid_of_torusOnly` (O2Controls) show every old witness is still a witness:
  nothing is excluded.
* Easier: yes, intentionally: the volume-first branch drops F4's burden of a continuum limit on every fixed torus,
  including tori small against Λ⁻¹. It does not drop: the full volume sequence and the full spacing sequence (the
  subsequence mutants in O2Controls fail as they should), two-loop running, `closed`, A, C. The inner limit (the
  infinite-volume Wilson state at β → ∞ along all periodic tori) is unproven and as hard as the torus-first outer
  limit; no cheaper route opens (strong-coupling infinite-volume results do not reach β → ∞).
* Possible divergence of the orders: if the two iterated limits differed for the Wilson lattice (expected not, for a
  gapped theory: finite-size effects e^{−mL} uniform in a), the prover could pick the one with a gap. Both would be
  continuum limits of Wilson lattice gauge theory for g, so this is not a non-YM witness; it is the "which is
  Yang–Mills" question JW leave open by fixing no order. UNCLEAR only in the sense that nobody has proved the orders
  agree; settled by a commutation theorem or by an expert's judgment that either is acceptable (Q1).
* Versus Jaffe–Witten: closer than v2. Remaining choices stronger than JW: iterated (not diagonal) limits, periodic
  boundary conditions only, the Wilson action. A construction with `L·a` tied (diagonal) or with free/Dirichlet
  boundaries still needs a universality argument. This should replace the stale S2 text (R1).

## Angle 6. Other. Verdicts: NO EXPLOIT

* `suitable` in volume-first: `∀ᶠ p, suitable p t` holds for every compactly supported `t` (period p+1 → ∞), as in
  torus-first; for small p the sum wraps around through `valMinAbs`, but only the limit p → ∞ is used. Fine.
* `smear` at small volumes: irrelevant in volume-first (inner limit); in torus-first only suitable p are used.
* n = 0: `smear` = t(pt), forcing `schwinger` at n = 0 to be the normalization 1, in both orders. Fine.
* `match` in `ConvergesIn`: `convergesIn_torusFirst` / `convergesIn_volumeFirst` in O2Controls give the two cases;
  `validIn_torusFirst_iff` ties `.torusFirst` verbatim to the old `Valid`. Fine.
* Copies: bridge/ copies byte-identical (check_copies: all copies identical).

## Findings and severities

| # | Finding | Kind | Severity | Fix |
|---|---|---|---|---|
| R1 | Known-gaps S2 bullet (decouple/IsYangMills.lean ~l.86–88, and bridge/ copy) still lists "infinite volume first" among routes needing universality; header `closed` sentence does not say "in the same order"; failure-table subsequence row names only the torus-first order | docstring inconsistent with v3 | MEDIUM (must fix before landing; public text) | text below |
| R2 | Polynomial converging only in the order not chosen escapes `closed` | structural, theoretical | LOW | document; expert Q1; strengthening not recommended |
| R3 | In volume-first, volume dependence of `coeff`/`c'` is inert; the stated reason for `c'` (undo sign conventions) is a torus-first reason | docstring precision | LOW | one sentence |
| R4 | Mixture rejection rests on W0 ⇒ clustering (standard, not formalized) together with `closed` | argument outside Lean | LOW | document; expert Q2 |
| R5 | Orders might differ; prover picks one | JW leave open | NONE as exploit | document (already in case note §4.2) |

## Proposed text (docstring only; NOT applied; needs the session/user per the Statement Gate)

R1, S2 bullet, replace
"... a construction by another route (another lattice action, gradient-flow fields, infinite volume first) would need
a universality theorem before it counts."
with
"... a construction by another route (another lattice action, gradient-flow fields, non-periodic boundary
conditions, a diagonal limit with spacing and volume tied) would need a universality theorem before it counts. Since
Target v3 (2026-11-27) either iterated order (torus first, or infinite volume first at each spacing) is accepted, one
order for all clauses."

R1, header: "And the field content is COMPLETE (`closed`): every Wilson-loop polynomial whose OWN correlations
converge (for some spacing-dependent coefficients) ..." → "... converge IN THE SAME ORDER (for some
spacing-dependent coefficients) ... A polynomial converging only in the other order is not covered (review
2026-11-27, R2; no such polynomial is known)."

R1, failure table row "limits along a chosen subsequence; several phases": "B: every volume and every spacing, in
either order (subsequence mutants in `O2Controls.lean`), a spacing sequence with bounded ratios ...; A: unique
vacuum, which rejects a mixture of phases because `closed` puts every converging phase-distinguishing polynomial
among the fields".

R3, `ValidIn` docstring: after "(possibly volume-dependent, to undo sign conventions of the realization)" add "(in
the volume-first order the volume dependence is inert: only the infinite-volume limit at each spacing counts)".

## New controls recommended (O2Controls.lean or a sibling)

1. `orders_differ'` (converse direction): coefficient `[N ≤ p]` converges volume-first to `1` and torus-first to
   `∏ 0`. With the existing `orders_differ` this shows neither order implies the other (today only one direction is
   shown).
2. `convergesVF_congr_finite` (and the torus-first analogue in N): changing the coefficients at finitely many
   spacings preserves `ConvergesIn o` and the limit. Formalizes the angle-1/2 argument that small-N pathologies
   (bulk transitions, arbitrary β before `twoLoop` sets in) can neither void `closed` nor block a prover.
3. `convergesVF_coeff_limit`: for constant insertions with coefficients `a N p → a∞ N` (in p), volume-first limits
   equal those with `a∞` (extends `constant_convergesVF`). Documents R3 (volume dependence inert).
4. Optional mutant: a structure `ValidMixed` (fields converge in one order, `closed` in the other), recorded with a
   comment that it is NOT what the Target says, to make the one-order rule explicit. Only if cheap; not required.

## Questions for outside experts

* Q1. For 4D Wilson lattice gauge theory with a compact simple group, are the two iterated limits (torus first;
  infinite volume first at each β) expected to agree for every renormalized local composite? Is accepting either,
  without a proof that they agree, acceptable as "Yang–Mills" in the sense of Jaffe–Witten?
* Q2. Is "unique vacuum (W0) + completeness of the field content" an adequate guard against a periodic-torus mixture
  of phases, or should the Target state Euclidean clustering explicitly?
* Q3. Is any compact simple group (in particular SO(3)/adjoint actions, G2, Sp(N), large SU(N)) known or suspected to
  have lattice phase structure at arbitrarily large β with the Wilson action, so that infinite-volume limits along
  all periodic tori could fail at infinitely many spacings?
* Q4. Is there a local composite whose continuum limit on a small periodic torus (side below Λ⁻¹) fails while it
  exists in infinite volume (the R2 mechanism)?

## Process notes

* Per CLAUDE.md, a Routes-table row for this review should be added the same day (not done here: this review was
  limited to writing this note).
* Nothing was built; no Lean file was edited; nothing committed or pushed.
