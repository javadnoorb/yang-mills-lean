# Order of limits in `IsYangMills` Part B / (L-UV): case for and against accepting "infinite volume first" (2026-11-27)

Written by the session at the user's request ("go ahead", 2026-11-27), as decision support. **No statement is changed
here.** A change to `IsYangMills` needs the user's approval with the diff shown, controls and an adversarial review
(CLAUDE.md, Statement Gate).

## 1. What the statement says today

`LatticeOrigin.Valid.converges` uses `WilsonFamily.Converges id` (`decouple/PublicWilson.lean:85`):

* for every suitable **fixed physical volume** (periodic torus of side `p + 1` in physical units), the **mesh limit**
  $a \to 0$ along the whole spacing sequence (bounded ratios, no subsequence);
* then the **infinite-volume limit** of those rows along **every** volume `p` (`volumeOrder = id`).

So the order is *continuum first on each torus, then volume*. `targets/LUVSpec.lean` (L-UV) uses the same
`Converges`. The 2026-11-13 adversarial review recorded this as S2 (a construction route); the 2026-11-24
pre-publication review as F4 (severity LOW–MEDIUM, a burden beyond Jaffe–Witten).

Jaffe–Witten ask for limits "as the lattice spacing tends to zero and as the volume tends to infinity", **in no
order**.

## 2. The options

| | Option | What it accepts |
|---|---|---|
| O1 | **Keep** torus-first; document it as part of the Wilson route | Bałaban-type constructions (UV stability on a fixed torus) |
| O2 | **Either order**: add a disjunct `ConvergesIVF` — at each spacing of the sequence, the limit over ALL volumes (no subsequence) of the torus expectations, then the mesh limit | O1, plus constructions that build the infinite-volume lattice state first (Alpöge–Sussman-style, probabilistic / compactness routes, strong-coupling-to-RG schemes) |
| O3 | **Joint double limit** $(a, L) \to (0, \infty)$ along any path | strictly stronger than both; implies O1 and O2 |

## 3. For accepting infinite volume first (O2)

1. **Faithfulness to Jaffe–Witten.** They fix no order. A Target meant as "the Millennium problem, stated" should not
   exclude a solution on a convention JW never chose.
2. **It removes a burden that has nothing to do with the gap.** Torus-first asks for a continuum limit on *every*
   fixed torus, including tori small against $\Lambda^{-1}$ (`p = 0`). There: torons, broken center symmetry,
   near-zero modes (F4). That is a theorem in its own right, expected but not part of JW's problem.
3. **It is where the gap naturally lives.** The mass gap is an infinite-volume statement (clustering, §3 of the
   infinite-volume lesson). Constructions that control the lattice theory in infinite volume first (cluster
   expansions, the O(3) certificate's criterion step, Alpöge–Sussman's construction) are the routes most likely to
   reach the gap.
4. **The other clauses still guard against fakes.** A unique vacuum (Part A, W0) rejects mixtures of phases; the
   two-loop running, `closed` and Part C's trace law are unchanged. Alpöge–Sussman would still fail Part B under O2
   (subsequences in spacing and volume, one-loop law only, one field: `notes/audit-as-statement-2026-11-26.md` §3.1),
   so O2 is not a loophole for that work.

## 4. Against (or: costs and risks of O2)

1. **Phase selection comes back.** At fixed spacing, the infinite-volume Wilson state need not be unique (no theorem
   for SU(N) at intermediate β). Requiring the full volume sequence on periodic tori fixes *a* state (the
   torus-symmetric one, possibly a mixture); W0 then has to do the rejecting. An adversarial pass must check that no
   mixture or non-Yang–Mills phase passes A–C together.
2. **The two iterated limits could differ.** If a construction meets O2 but the torus-first limit fails or differs,
   is the result "Yang–Mills"? Physics expects them to agree; nobody has proved it. O2 makes the Target accept either
   answer without proving they agree.
3. **Fit with Bałaban.** The strongest rigorous UV work (Bałaban 1983–89) is on a fixed torus: O1 matches it
   exactly. O2 keeps it (a disjunct), so nothing is lost, but the second branch has no comparable UV result behind it.
4. **Cost of the change.** New definitions (`ConvergesIVF`, also for `closed`'s `alone`/`aloneV`/`extendV`
   families), new controls (mutant: a subsequence or a fixed-volume-only limit must fail; sanity instance), the
   adversarial review, the Recheck on the Codespace, and a version bump of the public Target (v1 → v2) with a
   changelog. The Lean side is small (a disjunction in `Valid.converges` and `closed`); the review is the real work.

## 5. O3 (joint double limit)

Strongest and cleanest mathematically, but it adds a burden (uniformity along all paths) that neither known route
meets, and that JW do not ask. Not recommended as the Target; could be a remark.

## 6. Recommendation

**O2, through the Statement Gate**, with these conditions:

* the infinite-volume branch uses periodic tori and **every** volume (no subsequence), the same spacing sequence
  (bounded ratios, all spacings) and the same couplings (`TwoLoopRunning`, `betaVolume`);
* `closed` uses the same order as the fields (one order `o` for every clause; implemented this way on the branch,
  the safer reading, review 2026-11-27), so a prover cannot pick one order for the fields and the other for `closed`;
* Part A's unique vacuum stays as is (it is the guard against mixtures);
* an adversarial review focused on §4.1 (phases, mixtures, center-symmetry breaking in either order) before the
  change lands; controls as in §4.4.

If the user prefers no change: **O1** with the documentation already in the file (S2) is consistent and honest; it
should then also be said in the public Target's README that the order of limits is a choice stronger than JW's.

## 7. Decision needed from the user

* O1 (keep, document) or O2 (draft the disjunct, then controls + adversarial review + Recheck; the diff would be shown
  before anything lands). O3 not recommended.
