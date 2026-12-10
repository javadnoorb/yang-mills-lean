# Pre-publication review of `IsYangMills` / `MillenniumYangMills` (2026-11-24)

Reviewer: an agent, read-only. I edited no Lean file, committed nothing, and ran no build. This note is the only file
written. Strategy item A of the 2026-11-24 shift (notes/HANDOFF-orchestrator-2026-11-23b.md): make `IsYangMills`
trustworthy and public. **Nothing here changes a statement.** Every fix below is a proposal. A change to `IsYangMills`
needs the user's approval, with the diff shown.

Read: `decouple/IsYangMills.lean` (sha256 equal to `bridge/IsYangMills.lean`; `tools/check_copies.py`: all copies
identical, 2026-11-24), `IsYangMillsControls.lean`, `IsYangMillsPartial.lean`, `PublicTheory.lean`,
`PublicWilson.lean`, the parts of `ChallengeSpec.lean`, `StrongSpec.lean` and `StrongSpec2.lean` it uses (`orderedTube`,
`complexShift`, `timePair`, `LoopPolynomial`, `holonomy`, `WickPolynomial`, `wickMonomials`, `TwoLoopRunning`),
`Restate.lean`/`RestateEquiv.lean` (headers), `targets/GroupClassSpec.lean` (`MillenniumFor`,
`NonSimplyConnectedCase`); notes `isym-attack-2026-11-13.md` (S1–S3, M1–M12), `partB-relaxation-review-2026-11-14.md`,
`constants-check-2026-11-13.md`, `comparison-os-lgt-2026-11-13.md`, `gross-group-YM-audit-2026-11-14.md` (§3),
`review-LatticeRPScalingGap2-2026-11-22.md` (§0–2.1), `ROUTES-TRIED.md` §3, SESSION.md entries, git log of the
statement files. Jaffe–Witten: the official Clay PDF (claymath.org, `yangmills.pdf`), text extracted locally, §3–4 and
the footnote to §4. I treated it as data.

Tags: **[checked]** = verified here step by step; **[physics]** = standard physics expectation, not proved;
**[unchecked]** = my reasoning, to be second-checked.

---

## 0. Verdict in brief

* No cheap witness found: nothing that passes `IsYangMills g T` and is clearly not Yang–Mills for `g`. The structural
  reason from the 2026-11-13 review still holds. Part B fixes every Euclidean function as a Wilson-lattice limit,
  `spans` forbids labels that are not lattice fields, cyclicity forbids extra Hilbert space, and Part A then fixes the
  Wightman theory. `closed` (2026-11-15 form) still blocks the sub-sector and C-odd escapes.
* Genuine Yang–Mills is expected to pass for connected `G` [physics]. I re-derived the exact constant
  `A = 3 dim g / π⁴` independently and it is correct [checked, §3.2]. The `51/121` check is also confirmed.
* The statement is **stronger than Jaffe–Witten** in four places: a Wilson-lattice construction route, the group
  class, `NotWickOfFree`, and the order of limits. It is **weaker** in one: perturbative agreement is asked only at
  leading order, with no OPE. Each deviation is documented or arguable (§4). But the group class is wider than what
  the project's own reduction can reach (`NonSimplyConnectedCase` is OPEN), and that must be decided before
  publication.
* **Before publication**, five things are blocking (§2.3). (i) A full project recheck of the current text: the
  negative controls never had a `leanchecker` run. (ii) A docstring refresh: it is stale and overclaims "DRAFT" and
  "Compiles 2026-11-13". (iii) A user decision on the group class. (iv) A user decision on keeping `NotWickOfFree`.
  (v) The outside-expert questions (§5) asked and answered.

---

## 1. Status table, clause by clause

| Clause | In plain words | Known failure it blocks | Reviews that covered it | Open issues |
|---|---|---|---|---|
| **`Candidate`** | A Wightman theory (W0–W3 from `PublicTheory`, adapted from the audited challenge), plus pointwise Euclidean functions of its labels and their continuation in complex times. | — | isym-attack (Lean points 1–9), comparison-os-lgt §1 | none |
| **A `QFTAxioms`**: `wightman`, `faithful` | W0 (spectrum in the closed forward cone, spectral measure tied to translations, unique translation-invariant vector), W1 (dense common domain, cyclic vacuum, adjoint, strong continuity in the test), W2 (Poincaré covariance), W3 (bosonic locality). Every nonzero label acts nontrivially. | several phases (unique vacuum); a constant posing as a second unit (with `multilinear`) | isym-attack (M3, M8, M12); comparison-os-lgt §1 | W2 does not force `onLabels` to be trivial on translations (M3). **New: not exploitable for any IsYangMills witness** (§3.1 F0). W2 asks no finite-dimensional or continuous action on labels (spin structure): harmless, since only Θ is used and its scalarity is asked in C. |
| A: `multilinear`, `symmetric`, `smooth` | Euclidean functions are linear in each label, symmetric under joint permutation of points and labels, and smooth at distinct points. | `e = 2·1` (finding 3) | isym-attack | B fixes them only almost everywhere (distributional limits); the prover picks the smooth version. Fine. |
| A: `analytic`, `continuationContinuous`, `continuationBound`, `root`, `boundaryIntegrable`, `boundary` | The Euclidean functions are the analytic continuation (time-ordered tube, real spatial points) of THIS theory's Wightman functions. The continuation is jointly continuous, polynomially bounded on compact height sets, equal to `schwinger` at imaginary times, and its boundary values are the vacuum expectations. | Euclidean data of one theory paired with a different Wightman theory; the 2026-11-14 bridge finding (slice-wise analyticity) | isym-attack M2, M8; bridge (`isYangMillsBridge` PROVED 2026-11-14, rechecked) | none. The time-reflection convention is consistent (M8). |
| **B `LatticeOrigin`**: `denominator`, `denominatorStrict`, `ratio` | Spacings `1/D_N` along ONE strictly increasing integer sequence with bounded ratios, chosen by the prover. | sparse cherry-picked spacings | partB-relaxation §2 | Arithmetic or log-phase selection is allowed (2.1 there), and two sequences may give two theories (2.3). Documented in the docstring. Universality is not asked (nor by JW). |
| B: `beta`, **`betaVolume`** | Coupling `β N p` for spacing `N` and volume `p`; as `p → ∞` it converges uniformly in `N`. | per-volume tuning of the physical scale | partB-relaxation §3 | Redundant for genuine YM, but a cheap safeguard. Keep. |
| B: `haar`, `probability`, `invariantHaar` | Wilson law: the Haar prior on the gauge group `g.image` (in its given faithful representation), periodic torus of physical side `p+1`, θ = 0. | wrong group; θ ≠ 0 | isym-attack S2, M7, M11 | **Group class** (§3.2 F1): disconnected and non-simply-connected images and every faithful representation are included. |
| B: `Index`, `field`, `loops`, `coeff`; `Valid.spans` | Every label is a linear combination of fields, each realized by a fixed-stencil polynomial in traces of closed (non-winding) Wilson loops at a site. Coefficients are arbitrary in `(N, p)`. | gauge-blind site-dependent insertions; extra decoupled sectors (`spans` plus cyclicity) | isym-attack M6; partB-relaxation §1 | Volume dependence of the coefficients is arbitrary (`coeffVolume` was proved vacuous and removed). It changes observables only, never the state. |
| B: **`TwoLoopRunning`** | `β N p = s L + (51/121) s log L + O(1)` with `L = log D_N`, `s = 11 C_A / (24π²)`, the bound uniform in `p`. | strong-coupling (non-continuum) limits; free limits | constants-check (`51/121`, slope); isym-attack S3; reconfirmed here §3.2 | Exact constant with no slack. Correct [checked]. |
| B: **`converges`** | Every Euclidean function of every label word is the limit: mesh first at EVERY fixed physical torus, then volume along ALL volumes. | subsequences of volumes; phase selection | isym-attack M1; partB-relaxation §1.2, §5 | It requires continuum limits on every small torus (§3.2 F4). This is a burden, not a flaw. |
| B: **`closed`** (2026-11-15) | Every loop polynomial whose OWN correlations converge (for some spacing-dependent coefficients) is a field of the theory: for some coefficients `c'` with the same own correlations, the polynomial converges jointly with the realization's fields to correlations of some label `ℓ`. | S1: keeping only the stress-tensor sector, so that the gap is proved on part of `H`; the C-odd sign-alternation escape (partB-relaxation §4.2) | isym-attack S1; partB-relaxation §4; ROUTES-TRIED §3 (decision 7, in LUVSpec) | Satisfiability for genuine YM is expected but rests on a full composite-operator classification (§3.2 F5). This is expert question 3. |
| **C `StressAndInteraction`**: `Tij`, `σ`, symmetry, `WardTranslation` | A symmetric stress tensor whose Euclidean translation Ward identity holds with unit normalization (σ = ±1). | rescaling a field to fit an amplitude | isym-attack M4; constants-check | Only `Θ = Σ T_ii` is pinned; traceless improvements are free (harmless, M4). No rotation Ward identity (harmless). |
| C: **trace law** | `r⁸ log²(1/r) ⟨Θ(−r/2) Θ(r/2)⟩_c → 3 dim g / π⁴` as `r → 0⁺`. | trivial theory (`labels = ℂ·1`, `Tij = 0`), constant/blind insertions (Control 1), free limits | constants-check; S3; re-derived here §3.2 | Exact constant. A slip would make the problem unprovable; it is correct [checked]. The proof burden is a rigorous log-precise short-distance asymptotic in infinite volume. |
| C: **`NotWickOfFree`** | Θ's n-point functions (all n) are not those of a Wick polynomial in finitely many "generalized free fields" with ARBITRARY two-point kernels `W` (no positivity, no covariance). | generalized free fields mimicking the two-point law (Control 2) | isym-attack M5 | Redundant given B and the trace law, and possibly very hard to prove (§3.2 F2). Decision needed. |
| C: Hermitian and Lorentz-scalar trace | `Θ* = Θ`; `onLabels s Θ = Θ` for every Poincaré `s`. | — | comparison note 2026-11-13 | none |
| **`MassGap`** | `E({q ≠ 0, q² < m²}) = 0` for some `m > 0`. | massless particles (lightlike `q` is included) | isym-attack M12 | Equivalent to JW's energy gap given W2 (§4). JW's "m < ∞" follows from the nonzero trace law. |
| **`MillenniumYangMills`** | `∀ g, g.IsSimple → ∃ T, IsYangMills g T ∧ T.MassGap`. | — | — | `IsSimple` is a condition on the Lie algebra only (§3.2 F1). |

---

## 2. Known open items, compile status, blocking list

### 2.1 Decisions and their state (from SESSION.md; ROUTES-TRIED §3 is stale)

| Item | State | Effect on `IsYangMills` |
|---|---|---|
| Decision 15 (topological sectors; restrict the LATTICE targets to simply connected images) | APPROVED 2026-11-22 and landed (`targets/GroupClassSpec.lean`; glue proved, model-free recheck @0dcf681). ROUTES-TRIED §3 still says "pending user decision 15": **stale row**. | None directly: `MillenniumYangMills` is untouched. But `NonSimplyConnectedCase` is OPEN, so the project's own route reaches `MillenniumFor g` only for simply connected `g`. The published target still asks for every simple `g` (§3.2 F1). |
| Decision 14 / 14a / 14b (`WickProps`, Tier K) | 14a approved by the user; 14b decided by the session (Tier K); landed on main 2026-11-23 with L6. ROUTES-TRIED §3 says "14b pending": **stale row**. | None: `WickProps` is an internal layer (L5/L6), not part of the statement. |
| Decision 7 (`Closed` in LUVSpec in the 2026-11-15 form) | APPROVED and applied. | Brings LUVSpec in line with `IsYangMills.closed`. |
| S2 (construction route): rename to `IsWilsonYangMills`, or state "sufficient criterion" | Documented in the docstring; never decided. | §4. Expert question 2. |
| S3 option: add `∃ A > 0` next to the exact value | Not adopted. | §3.2 F3. |
| M3 (W2 translations on labels) | Unfixed in the public base, which mirrors the audited challenge. | Not exploitable (new, §3.1 F0). Can be closed in the docstring. |
| M7 (group class, per representation) | Noted in reviews; **not** in the docstring. | §3.2 F1. |

### 2.2 Does the file compile as stated? (last checks, from the records; I ran nothing)

* The statement text is unchanged since **c935826 (2026-11-15)**. Both copies are byte-identical today (`check_copies.py`).
* **Lean 4.32.0 / Mathlib 81a5d257 (`decouple/`)**: compiled 2026-11-15 in the Codespace (decouple `lake build`, 8673
  jobs, exit 0; negative controls' axioms the standard three; commit message of c935826). Compiled again implicitly
  as an import of `targets/GroupClassSpec.lean` and `EndToEndSpec.lean` in the model-free rechecks of 2026-11-22/23
  (verify/group-class @0dcf681, verify/end-to-end @8c6e612: BUILD_OK).
* **Lean 4.35.0-rc4 (`bridge/`, OSReconstruction pins cf0904e3)**: built 2026-11-15 with the current `IsYangMills`
  (commit 255aea9: "lake build of the bridge with the 2026-11-15 IsYangMills 3 min, 9915 jobs, exit 0, no sorry").
  The 4.35 port of the EndToEnd cone (job 20, 2026-11-23, `notes/port-4.35/cone-4.35.patch`, "all 21 spec files
  byte-identical") includes it as an import; recheck435 of `endToEndSC` ran on a combo branch, not on main.
* **Version split.** The statement itself needed no changes between 4.32 and 4.35. The project's proofs are split: the
  4.32 cone is on main, and the 4.35 port exists as a patch on cloud-lean. For publication, pick ONE toolchain for the
  public snapshot. 4.35 is the natural choice if the fork's L5 lands. Record the pins in the public README.
* **Controls.** `not_of_connected_zero` and `not_of_wick` were compiled with `#print axioms` = standard three
  (2026-11-13, 11-14, 11-15). **I found no record of `leanchecker` on `IsYangMillsControls`**: the partB review §6
  says "leanchecker was not run", and SESSION.md records `leanchecker` only for the partial positive control. By the
  project's rule they are therefore not yet "proved". `partialPositiveControl` (`derive/IsYMPartial.lean`) was fully
  rechecked on 2026-11-13, but against the text of that date. It does not mention Part B, so it should still go
  through; this is unverified.

### 2.3 Blocking before publication

1. **Full recheck of the current text** (project rule): source scan, fresh-copy compile of `IsYangMills`,
   `IsYangMillsControls`, `IsYangMillsPartial` + `derive/IsYMPartial`, `#print axioms`, and `leanchecker`, at the
   toolchain chosen for the snapshot. Cheap: the model-free recheck workflows exist.
2. **Docstring refresh** (text only, but in a reviewed file, so it needs the user's approval with the diff).
   * Drop "Status: DRAFT" and the 2026-11-13 compile line, or replace them with the recheck record.
   * State the scope: "every faithful representation, every closed matrix group with simple Lie algebra"; or record
     the group decision (item 3).
   * State the conventions S3 asked for: Euclidean action, canonical Θ fixed by Ward, `log(1/r)`.
   * Say explicitly that it is a sufficient, Wilson-route criterion (S2).
   * Add the resolution of M3 (§3.1 F0).
   * The "Known gaps" bullet "NotWickOfFree allows only finitely many GFFs … B would have to exclude it" is
     understated: B does exclude them (M5).
3. **Group class decision** (user): keep `∀ g, IsSimple` (stronger than JW, includes O(2n), {±1}×SU(3), SO(3),
   reducible representations), or restrict to connected images (§3.2 F1). Either is defensible. Silence is not:
   a reader will assume "compact simple" means connected.
4. **`NotWickOfFree`**: keep (as a second non-triviality guard, with its proof burden stated) or replace with a
   weaker clause (§3.2 F2). User decision.
5. **Outside expert** answers to at least Q1–Q4 of §5 before calling it a "trustworthy formal target".

Not blocking, but should go with the snapshot: the two stale ROUTES-TRIED §3 rows, and a one-page reader's guide that
maps each clause to JW's sentences (§4 table).

---

## 3. Fresh adversarial pass

### 3.1 (a) Cheap witnesses: something that passes and is not Yang–Mills

I tried each of these and found **no cheap witness**.

* **Free field, or a generalized free field (GFF).** These fail B. Labels must be Wilson-lattice limits for `g` with
  two-loop β, and a GFF is not one. They also fail the trace law, since a free YM has Θ = 0, and they fail
  `NotWickOfFree` (Control 2). Blocked three times over.
* **Decoupled extra sector (YM ⊗ massive free scalar).** Its labels must be in `span(range R.field)` (`spans`),
  so every label is a loop polynomial limit. The tensor factor's fields cannot be labels. Without them, the cyclic
  vacuum (W1) forces `H` to be generated by YM labels. Blocked.
* **YM only in a sector (stress-tensor sector; C-even sector).** Blocked by `closed` (2026-11-15 form), including the
  sign-alternation trick [checked against the definition]. The hypothesis now involves `P` alone. Its conclusion
  uses `P` itself with coefficients `c'`, so `ℓ` is the limit of the same loop monomials. A pure C-odd `P` (terms
  `tr W_γ`, `tr W_{γ⁻¹}`) whose self-correlations have vanishing odd moments cannot be matched by a C-even
  recombination of those two terms, because the C-even part would give nonzero odd moments. So the C-odd sector must
  enter the labels. The only remaining freedom is to replace `P` by its image under an internal symmetry, which gives
  the same theory.
* **Trivial gauge group tricks.** `IsSimple` demands a non-abelian simple Lie algebra, so U(1), finite groups and U(N)
  are out [checked: the first conjunct of `IsSimple`, and `generates` ties `lieAlgebra` to the group]. Disconnected
  images with a simple Lie algebra are in. They are not a cheap witness, though: the witness must still be the Wilson
  limit for that group, which is a genuine (if non-standard) gauge theory. See F1 for why they make the statement
  *stronger*.
* **Theta and other phases.** The Wilson law is at θ = 0. A full volume sequence plus a unique vacuum excludes picking
  a phase. Volume-dependent coefficients cannot select a state (partB §1.2).
* **Subsequence in spacing (M1, partB §2).** Allowed: one bounded-ratio sequence chosen by the prover. The result is
  still a Wilson-lattice limit with two-loop β, exact trace law and `closed`. This is a documented weakening that
  matters only if the Wilson continuum limit were non-unique, which nobody expects.

**F0 (new, positive; resolves M3).** The W2 hole "translations may act on labels by an internal symmetry `V(x)`"
cannot be used by any `IsYangMills` witness [checked, argument]:

* B makes the Euclidean functions invariant under lattice translations by multiples of `1/D_N`, a dense set. `smooth`
  extends this to all Euclidean translations.
* The identity theorem carries this to the continuation, including real-time shifts.
* `boundary` makes the Wightman functions translation invariant.
* `fieldCovariance` and `vacuumInvariant` give `W(V(x)a, f) = W(a, f)` for all words. Hence `(V(x)a − a)(f)` maps the
  cyclic domain to vectors orthogonal to the whole domain, so it is the zero operator, and `faithful` gives
  `V(x)a = a`.

So `MassGap` reads the true energy–momentum spectrum. Proposed: state this in the docstring as a remark. Optionally
prove it as a lemma; it would be a good extra control.

### 3.2 (b) Reasons real Yang–Mills might FAIL a clause (too strong), and burdens

**F1. Group class wider than JW's and wider than the project can reach. Severity: HIGH for publication (scope), LOW
for truth.** `MillenniumYangMills` quantifies over every `GaugeGroup` whose Lie algebra is simple. That includes:

* disconnected images, e.g. `O(2n)` (gauged charge conjugation), `{±1}×SU(3)`, and `μ_k·SU(2) ⊂ U(2)`;
* non-simply-connected images: `SO(3)`, `SU(N)/Z_k` in the adjoint and other representations;
* every faithful, also reducible, representation as a separate obligation. The Wilson action changes with the
  representation (fundamental ⊕ adjoint gives a mixed action with bulk transitions).

For each case the expectation is that the Wilson limit is a legitimate theory with a unique vacuum on ℝ⁴ and a gap
[physics]. But it is not standard physics in every case. Illustration [unchecked]:

* For `μ_k·SU(2)` with large `k`, the Wilson action couples a `Z_k` gauge field. A minimal `Z_k` link defect costs
  `6β(1 − cos 2π/k) ≈ 12π²β/k²`.
* With `β ≈ s log(1/a)` and `s ≈ 0.37` (SU(2), fundamental), the lattice density of thin defects is
  `≈ a^{44/k²}` per link. In physical units that is `≈ a^{−4+44/k²}`, which diverges for `k ≥ 4`.
* For `k ≥ 5` the `Z_k` sector also passes through a Coulomb (massless) window at intermediate β, and only leaves it
  as `β → ∞`.

I expect it to decouple in the limit (relative effect per plaquette → 0), but nobody has proved this, and the
convergence is very slow. Meanwhile the project's own reduction covers only simply connected `g`:
`NonSimplyConnectedCase` is OPEN (GroupClassSpec), and ROUTES-TRIED §3 records that the lattice targets are FALSE
for images with topological sectors.

JW write "compact simple gauge group G", which in context means a connected compact Lie group with simple Lie algebra.

**Fix (pick one, user decision):**
* (a) keep the statement and say in the docstring and README that it asks for every closed matrix image and every
  faithful representation, which is stronger than JW;
* (b) restrict `MillenniumYangMills` to connected images (add `IsConnected (g.image : Set _)`), which is closest
  to JW;
* (c) (b) plus irreducible representations.

The simply connected restriction would be weaker than JW, since it drops SO(3). Use it only as a labelled companion
(`MillenniumSC`), never as the main statement.

**F2. `NotWickOfFree` is redundant against every known witness and may be unprovable in practice. Severity: MEDIUM
(too strong as a burden).** Its kernels `W` are arbitrary complex functions, with no positivity, covariance or
symmetry, so the excluded class is "finite pair-graph expansions of all n-point functions" (M5). For non-triviality
it adds nothing:

* the free and trivial theories already fail the trace law (`A > 0`);
* GFFs already fail B;
* JW's "non-trivial" is met by `A ≠ 0`, which is a genuine interaction effect: the anomaly coefficient is `∝ β(g)`.

Proving it for real YM needs a structural argument about all n-point functions of Θ. For example: the truncated
functions of a Wick polynomial of degree `d` are sums over connected graphs of vertex degree `≤ d`, and one would
have to show YM's are not. No route to that is known to me, and no construction program delivers it.

**Fix:** either drop it (non-triviality = the trace law), or replace it with the cheaper `TraceInteracting`
(nonzero connected four-point function of Θ, rung 4 of StrongSpec). Keep the controls: Control 2 then becomes "a
Gaussian Θ fails", provable from the four-point clause. If kept, state the burden in the docstring.

**F3. Exact constants with zero slack. Severity: LOW (fragility; values correct).** I re-derived `A` independently
[checked]:
* `Θ = (β(g)/2g) F^aF^a`, which at one loop is `−(b₀g²/2) F^aF^a`, with `b₀ = 11C_A/(48π²)`.
* Free contraction: `⟨F^a_{μν}(x)F^b_{ρσ}(0)⟩ = δ^{ab}(I_{μρ}I_{νσ} − I_{μσ}I_{νρ})/(π²x⁴)`, with
  `I = δ − 2x̂x̂`. The sum over indices of the square is `24/(π⁴x⁸)` (using `I` orthogonal: `16 + 16 − 2·4`).
  So `⟨F²F²⟩_c = 48 dim g/(π⁴x⁸)`.
* `g²(1/r) ≈ 1/(2b₀ log(1/r))` gives `⟨ΘΘ⟩_c ≈ (b₀²/4)(1/(4b₀² log²))·48 dim g/(π⁴r⁸) = 3 dim g/(π⁴ r⁸ log²(1/r))`.
* The result is independent of the group normalization and of σ.
* Also `1/g² = 2b₀L + (b₁/b₀) log L` gives a log-coefficient ratio of `b₁/(2b₀²) = 51/121` [checked].

The corrections are `O(log log(1/r)/log(1/r))` relative, so the limit exists but is approached slowly.

**Fix:** none needed. Optionally state `∃ A > 0` as a separately named non-triviality clause, so that a later
convention dispute cannot void non-triviality (S3).

**F4. Order of limits: a continuum limit on EVERY fixed periodic torus, then all volumes. Severity: LOW–MEDIUM
(burden).** The torus may be small in physical units (`p = 0`: side 1 in units of `Λ⁻¹` fixed by the O(1) offset of
β). Small tori bring torons, broken center symmetry, and near-zero modes. The finite-volume continuum limit is
expected [physics; Bałaban's UV stability is the closest result], but it is a theorem in its own right, beyond JW.
A construction that takes infinite volume first does not fit directly (S2). JW say only "limits … as the lattice
spacing tends to zero and as the volume tends to infinity", in no order.

**Fix:** either keep it and document it as part of the Wilson route, or accept either order (an infinite-volume-first
`Converges` variant as a disjunct). The second is a real statement change and needs its own adversarial pass:
phase selection comes back in infinite volume first.

**F5. `closed` asks for a complete classification of renormalized lattice composites. Severity: MEDIUM (burden;
truth expected).** For every fixed-stencil loop polynomial and every coefficient sequence with convergent
self-correlations, there must be a field that converges jointly. A fixed stencil with enough terms isolates operators
of any dimension, with mixing and subtractions, so this is the non-perturbative composite-operator renormalization of
YM to all dimensions. It is believed true, and it is the precise form of JW's "operators in correspondence with the
gauge-invariant local polynomials" (their footnote: dimension ≤ d spaces correspond). Two residual worries
[unchecked]:

* (i) A sequence whose self-correlations converge only because it rotates among fields with identical
  self-correlations that are NOT related by a symmetry. `closed` still needs a matching jointly convergent `c'`. A
  constant choice of one member works if such a member exists, but a genuinely rotating limit with no constant
  representative is not excluded by any argument I have.
* (ii) Groups with non-abelian outer automorphisms (Spin(8) triality) give more symmetric images. These are handled
  by the `c'` freedom.

This is expert question 3.

**F6. Uniqueness of the vacuum with topological sectors and θ. Severity: LOW.** At θ = 0, connected `G`: a unique
vacuum is expected (no CP breaking, Vafa–Witten) [physics]. For non-simply-connected images (SO(3)), the Wilson
lattice sums over all 't Hooft flux sectors with equal weight. In infinite volume, magnetic flux sectors are locally
indistinguishable in the confined phase (`Z(m)/Z(0) → 1`), so local correlations converge to one state [physics;
unchecked for every image]. For gauged discrete groups (O(2n), {±1}×SU(3)), the discrete gauge field freezes: a
topological sector, invisible to local operators, which still gives a unique vacuum in the local-field Hilbert space.
The lattice-target falsity (ROUTES-TRIED §3) concerns torus transfer operators and spatially winding observables,
which `IsYangMills` does not use (loops have zero displacement). It does not transfer to `IsYangMills` [checked
against `LoopPolynomial.closed`].

**F7. Regularity requirements. Severity: NONE found.** `smooth` (real analyticity at non-coincident Euclidean points
holds), `continuationBound` (polynomial in real parts for heights in a compact set inside the tube: standard forward
tube bounds), `continuationContinuous`, `boundaryIntegrable`, and W1's strong continuity in tests are all true for a
Wightman theory with tempered fields. The bridge (`isYangMillsBridge`, proved) shows that Part A gives Xi Yin's full
Wightman record, so Part A is not inconsistent.

**F8. Two-loop form. Severity: NONE.** `β_N = τ_N + O(1)` with `τ_N` the two-loop trajectory: higher-loop terms are
`O(1/L)`, a vanishing scale shift, so a genuine schedule exists for any target scale. The bounded `O(1)` uniform in
`p` together with `betaVolume` fixes the scale per volume. Correct.

**F9. Stencil completeness (one-sided).** Polyakov and winding loops are excluded by zero displacement, which is right
for local fields. Every local gauge-invariant polynomial in `F` and `D` is expected to arise as a limit of
fixed-stencil loop polynomials (clover constructions plus characters of other representations through multiply
traversed loops: `tr(U^k)` is a closed path, and Newton identities give all characters) [physics]. No unproved step found.

### 3.3 Summary of severities

| # | Finding | Direction | Severity | Proposed fix |
|---|---|---|---|---|
| F0 | M3 is not exploitable by any IsYangMills witness | resolves M3 | positive | docstring remark; optional lemma/control |
| F1 | group class: disconnected / non-simply-connected images, every representation | too strong vs JW; beyond the project's reach | HIGH (scope) | user decision: document, or restrict to connected images |
| F2 | `NotWickOfFree` redundant, very hard | too strong (burden) | MEDIUM | drop, or replace with `TraceInteracting`; or document |
| F3 | exact `A`, `51/121` | fragility | LOW | values re-derived correct; optional `∃ A > 0` clause |
| F4 | mesh limit on every torus first | too strong vs JW (route) | LOW–MEDIUM | document as Wilson route; optional either-order variant (needs review) |
| F5 | `closed` = full composite classification | burden; truth expected | MEDIUM | expert Q3; document |
| F6 | vacuum uniqueness with sectors / θ | none for connected G | LOW | expert Q4/Q9 |
| F7–F9 | regularity, two-loop form, stencil | none | — | — |

---

## 4. Comparison with Jaffe–Witten (official text, §3–4)

JW §4: "one should define a quantum field theory (in the above sense) with local quantum field operators in
correspondence with the gauge-invariant local polynomials in the curvature F and its covariant derivatives …
Correlation functions … should agree at short distances with the predictions of asymptotic freedom and perturbative
renormalization theory … include … the existence of a stress tensor and an operator product expansion, having
prescribed local singularities predicted by asymptotic freedom." Mass gap: "H has no spectrum in the interval
(0, Δ) …; we require m < ∞." Problem: "for any compact simple gauge group G, a non-trivial quantum Yang–Mills theory
exists on R⁴ and has a mass gap Δ > 0. Existence includes establishing axiomatic properties at least as strong as
those cited in [45, 35]" (Streater–Wightman; Osterwalder–Schrader). §3 asks for a vacuum "unique up to a phase". §6
names the Wilson lattice route: limits "as the lattice spacing tends to zero and as the volume tends to infinity".

| JW requirement | Ours | Relation | Justified? |
|---|---|---|---|
| Wightman (or OS) axioms, unique vacuum | Part A: W0–W3 plus Euclidean functions as the continuation | **equivalent or stronger** (adds the Euclidean link; W2 lacks the finite-dimensional spin action, which is harmless) | yes |
| Gauge group "compact simple" | every closed matrix image with simple Lie algebra, every faithful representation | **stronger** (F1) | arguable; must be documented or restricted |
| "Yang–Mills" (what the theory is) | Part B: the Wilson-lattice limit for `g` at θ = 0, two-loop β, fixed-stencil loop fields, torus-first order | **stronger** (a construction route, S2, F4) and also a definition. JW leave the identification informal | yes as a sufficient criterion. It must be labelled so (docstring/README), since another construction route would need universality to count |
| Local operators ↔ local polynomials in F, D | `closed` + `spans`: the labels are exactly the limits of loop polynomials | **equivalent in spirit**: via the lattice, not via classical polynomials (JW's footnote concedes the correspondence is only dimension-by-dimension) | yes (expert Q3) |
| Short-distance agreement with asymptotic freedom / perturbative renormalization; stress tensor; OPE | a Ward-normalized stress tensor; leading trace law with the exact `A`; two-loop β of the lattice coupling | **weaker**: no OPE, no other correlators, no all-orders agreement | partly. B pins the theory, so this weakening admits no extra witness (isym-attack M9). It is a faithfulness gap: JW name the OPE explicitly. Document it; expert Q8 |
| "Non-trivial" | trace law with `A ≠ 0` and `NotWickOfFree` | **stronger** (F2) | the trace law suffices; `NotWickOfFree` is optional |
| Mass gap: no spectrum of H in (0, Δ); m < ∞ | `E({q ≠ 0, q² < m²}) = 0` | **equivalent** given Lorentz covariance of the spectral measure (proved in-repo for the OS route: LorentzSpectrum). m < ∞ follows from `A ≠ 0` | yes |
| Universality, uniqueness of the theory | not asked: one spacing sequence, existential over the realization | equal (JW do not ask either) | yes; documented |
| θ | θ = 0 (Wilson) | JW silent | yes |

Net: **not equivalent.** Ours is stronger in route, group class, order of limits and non-triviality, and weaker in
perturbative agreement (no OPE). No deviation admits a non-YM witness. Each "stronger" deviation risks only making
the target harder than Clay's. The Wilson route is the deviation an outside reader must accept, and the README should
say so in its first paragraph.

---

## 5. Questions for an outside expert (ordered by importance)

1. **The exact trace constant.** For pure Yang–Mills with compact simple `G`, the trace `Θ = T_μμ` is normalized by
   the translation Ward identity. Is
   $$\lim_{r\to0^+} r^8\log^2(1/r)\,\langle\Theta(x)\Theta(0)\rangle_c = \frac{3\dim G}{\pi^4}\qquad (|x|=r)$$
   exactly right? We derive it from $\Theta=(\beta(g)/2g)F^aF^a$, the free contraction
   $48\dim G/(\pi^4 r^8)$ and $g^2(1/r)\sim 1/(2b_0\log(1/r))$. Is there any scheme, contact-term or improvement
   subtlety that changes the leading coefficient, and is a limit (rather than a bound) the honest prediction?
2. **Is the Wilson-lattice route acceptable as the definition of "is Yang–Mills"?** Would you accept a theory that is
   the continuum limit of the Wilson action, with the two-loop bare coupling, fixed-stencil loop observables, and
   mesh-first-on-every-torus limits, as "quantum Yang–Mills" in JW's sense? Conversely, would a construction by
   another route (another lattice action, infinite volume first, stochastic quantization, gradient-flow composites)
   need a universality theorem to meet this definition, and is such a theorem a reasonable additional burden?
3. **Completeness of the operator content (`closed`).** In the continuum Wilson-lattice limit, is every sequence of
   fixed-stencil gauge-invariant loop polynomials (any renormalization coefficients) whose OWN correlations converge
   also convergent JOINTLY with all other local fields, after at most an internal symmetry? Do these limits exhaust
   JW's "local polynomials in F and its covariant derivatives" dimension by dimension?
4. **Group class.** Should "compact simple gauge group" include disconnected groups (O(2n), {±1}×SU(3)),
   non-simply-connected ones (SO(3), SU(N)/Z_k) and every faithful (also reducible) representation of the Wilson
   action? For these, do you expect the Wilson continuum limit to exist and to have a unique vacuum and a gap on ℝ⁴
   for local observables? Is there any case (for example a `Z_k` extension with large `k`, or a mixed
   fundamental–adjoint action) where you expect the continuum limit to differ from pure YM of the identity component?
5. **Order of limits.** Is it expected (or known) that the Wilson continuum limit exists at every FIXED physical
   torus, including tori small compared with `Λ⁻¹`, before the volume limit, with the volume limit along all integer
   sides? Is there any known obstruction (torons, center-symmetry breaking at small volume)?
6. **Non-triviality clause.** Is "Θ is not a Wick polynomial of finitely many generalized free fields, with arbitrary
   (not necessarily positive) two-point kernels, for all n-point functions" true for YM, and is it provable by any
   known method? Would you regard the nonzero trace-law amplitude (or a nonzero connected four-point function of Θ)
   as enough to certify "non-trivial"?
7. **Two-loop running.** Is
   $\beta_N = s\log(1/a_N) + \tfrac{51}{121}s\log\log(1/a_N) + O(1)$ (uniform in volume), with
   $s = 11C_A/(24\pi^2)$ in our trace normalization, the right and sufficient condition on the bare Wilson coupling?
   Or should the `O(1)` be allowed to drift (`o(\log\log)`), for example for improved or tadpole-resummed schedules?
8. **Perturbative agreement beyond the trace.** JW name the OPE. Which single additional short-distance clause would
   you add, if any, to make "agrees with asymptotic freedom" faithful without making the target unprovable? For
   example the leading `⟨F²F²⟩` or `⟨q q⟩` (topological density) law, or the leading OPE coefficient of `T × T`.
9. **Vacuum and θ.** At θ = 0, is uniqueness of the vacuum (for the local-operator Hilbert space) expected for every
   compact simple `G`, including those with discrete θ-parameters (SO(3)±)? Does the Wilson lattice for SO(3) pick a
   definite discrete-θ theory?
10. **Gauge-invariant sector only.** Is it acceptable that the theory is defined through local gauge-invariant
    observables only, with no line operators (Wilson / 't Hooft loops) and no gauge-field Hilbert space? Does anything
    in JW's "mass gap" depend on non-local sectors?
11. **Mass gap form.** Is "the joint energy–momentum spectrum has no point with $0 < p^2 < m^2$ other than p = 0
    (lightlike included)" an acceptable replacement for JW's energy gap, given Lorentz covariance?
12. **Stress tensor.** In pure YM, is Θ uniquely fixed by symmetry plus the translation Ward identity, given that no
    gauge-invariant scalar of dimension < 4 exists to improve it? Is omitting the rotation (Lorentz) Ward identity
    harmless for a target that uses only Θ?
13. **Uniqueness and universality.** Should a formal target ask that the theory be independent of the spacing
    sequence (and of the lattice action) for it to be called "the" Yang–Mills theory, or is existence along one
    sequence the correct reading of the Clay problem?

## User decisions (2026-11-24, in chat)
* Item 2 (header refresh): APPROVED. Item 3 (group class): RESTRICT to connected images — diff shown and approved
  ("Yes, approve the diff and keep 4"); applied on branch `isym-connected` (93a987b), lands on main after the recheck.
* Item 4 (`NotWickOfFree`): KEEP as is; ask the outside expert (session recommendation: the statement's job is to be
  unarguably right; proof burden is secondary).
