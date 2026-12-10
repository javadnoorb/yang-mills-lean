# Transparency: how this statement was made and checked

This file says, without softening, how the Target (`MillenniumYangMills` / `IsYangMills` in
`YangMillsTarget/Statement.lean`) was made, who and what checked it, what went wrong along the way, and what is not
claimed. The review notes it cites are published unedited in `notes/` (except the redactions in §8), so every
statement below can be checked against them.

## 1. How it was made

* **A personal learning project.** The maintainer started it in November 2026 to learn the physics and the
  mathematics behind the Yang–Mills problem, beginning with an audit of the OpenAI Yang–Mills Lean submission
  (§4). The maintainer is not a specialist in quantum field theory, constructive field theory or Lean.
* **Written by AI agents, under the maintainer's direction.** The statement text, the Lean code, the controls, the
  reviews and these documents were drafted by AI agents: Claude Code (Anthropic's agentic coding tool) running
  Anthropic's Claude models. A coordinating agent session wrote or reviewed each statement; separate agent
  instances wrote proofs of the controls, did the adversarial reviews and the constants check, and ran the
  rechecks. The maintainer chose the questions, made the decisions recorded below, and approved each change of the
  statement.
* **Working rules** (from the project's instructions): statements are written before proofs, and an agent that
  proves something may not change a statement silently (it must report a counterexample instead); every statement
  gets controls (a mutant that must be false, a sanity instance), and central definitions an adversarial review; a
  change to the Target needs the maintainer's approval with the diff shown; "proved" means rechecked (source scan,
  fresh build, `#print axioms` with only `propext`, `Classical.choice`, `Quot.sound`, and `leanchecker`).
* **Tools.** Lean 4 (v4.32.0) and Mathlib; `leanchecker`; SymPy and NumPy for the constants check
  (`notes/scripts/`); builds and rechecks on GitHub Codespaces and GitHub Actions.
* **Where it lives.** The work happens in a private working repository, which holds much more than this release
  (lattice proofs, other targets, a bridge to Xi Yin's OSReconstruction, reading notes, numerics). This repository
  is a generated snapshot of the Target only; the Lean files are byte-identical to their sources except the first
  comment line (README, "Layout"). The reviews were done on the same declarations under older internal names;
  the renaming is checked at the level of kernel terms (`verify-logs/q27-clean-names-2026-11-27.md`;
  later renames: `verify-logs/q39-release-polish-2026-11-28.md`).

## 2. Review history of the Target

Every review below was done by an AI agent. Severity words are the reviewers' own.

| Date | Review (file) | What it found | What changed |
|---|---|---|---|
| 2026-11-13 | first draft, uncompiled | — | `IsYangMills` and `MillenniumYangMills` drafted "for human review" |
| 2026-11-13 | adversarial review (`notes/isym-attack-2026-11-13.md`) | no fatal problem; no cheap witness. **S1 (serious):** the prover could choose a sub-sector of fields (e.g. the stress-tensor sector) and prove the gap only there; **S2:** Part B is a construction route, narrower than Jaffe–Witten; **S3:** exact constants with no slack; 12 minor (M1 docstring overclaim "no subsequence" for spacings; M2 no integrability of the boundary integrand; M3 the public W2 lets translations act on labels; M4 only the trace of the stress tensor is pinned; M5 `NotWickOfFree` stronger than it reads; M6 a wrong row of the failure table; M7 the group class includes disconnected images and every representation; M8–M12 conventions, redundancy, θ, the mass-gap clause correct) | S1 fixed by the completeness clause `closed`; every lattice spacing required (M1); M2 integrability added; M6 table corrected; S2, S3 documented in the header; M7 later led to Target v2; M3 left (shown not exploitable on 2026-11-24, F0) |
| 2026-11-13 | constants check (`notes/constants-check-2026-11-13.md`, scripts `notes/scripts/ff.py`, `cas.py`) | the three constants `3 dim g / π⁴` (trace law), `11 C_A/(24π²)` (one-loop slope), `51/121` (two-loop ratio) are **correct**; one unsure point (improvement terms of the stress tensor) argued harmless | none needed |
| 2026-11-13 | comparison with Xi Yin's OSReconstruction and M. R. Douglas's `lgt` (working repository; not in this release) | the trace should be Hermitian and a Lorentz scalar | clause added |
| 2026-11-13 | first compile (Lean 4.32.0) and negative controls | compiled as written; `not_of_connected_zero`, `not_of_wick` proved | — |
| 2026-11-14 | bridge to OSReconstruction (working repository; not in this release) | slice-wise analyticity of the continuation was not enough for the bridge | Part A strengthened: joint continuity and polynomial bounds of the continuation |
| 2026-11-14 | audit of the Yang–Mills group's assessment of the OpenAI construction (working repository; not in this release) | a valid block-RG construction (geometric spacings, volume-tuned couplings) would fail Part B for reasons that are not physics | Part B relaxed (approved by the maintainer): spacings along one sequence with bounded ratios; couplings and coefficients may depend on the volume (`betaVolume`, `coeffVolume`) |
| 2026-11-14 | adversarial review of the relaxed Part B (`notes/partB-relaxation-review-2026-11-14.md`) | **`coeffVolume` was vacuous** (proved in a Lean scratch file); bounded ratios still allow arithmetic or log-phase selection of spacings (documented weakening); **`closed` could be voided by a sign-alternating C-odd field**, dropping the C-odd sector (serious for SU(n), n ≥ 3; the flaw was already in the 2026-11-13 form) | Target v1 (2026-11-15, approved): `closed` asks about each loop polynomial alone; `coeffVolume` removed; the one-sequence choice documented |
| 2026-11-24 | pre-publication review (`notes/review-IsYangMills-prepublication-2026-11-24.md`) | no cheap witness; `A = 3 dim g/π⁴` and `51/121` re-derived independently; M3 not exploitable (F0); **F1 (HIGH for publication):** the group class was wider than Jaffe–Witten (disconnected images such as O(2n)); F2 `NotWickOfFree` redundant and possibly unprovable in practice; F4 the torus-first order is a burden beyond Jaffe–Witten; F5 `closed` asks for a full classification of composites; **the controls had never been run through `leanchecker`**; the header was stale ("DRAFT", an old compile line) | Target v2 (2026-11-24, approved diff): connected groups only (`ConnectedSpace g.image`); header refreshed (approved); `NotWickOfFree` kept by the maintainer's decision, to be put to an outside expert; formal Recheck run (`verify-logs/isym-connected.log`) |
| 2026-11-24 | controls for v2 (`Controls/ConnectedGroups*.lean`) | SU(2) connected; non-vacuous; the restriction excludes `{det = ±1} ⊂ U(2)` | proved and rechecked (`verify-logs/v2-controls.log`) |
| 2026-11-27 | Target v3 draft: either order of limits (answers F4) | — | `ConvergesVolumeFirst`, `LimitOrder`, `ConvergesIn` added to the lattice file; `ValidIn o`, `Valid := ∃ o` |
| 2026-11-27 | controls for v3, part 1 (`Controls/OrderOfLimits.lean`) | sanity, subsequence mutants, the orders differ, gauge-blind insertions excluded in both orders | proved, built (`verify-logs/q25-o2-build-2026-11-27.md`) |
| 2026-11-27 | adversarial review of v3 (`notes/review-o2-adversarial-2026-11-27.md`) | **no fatal problem**; R1 (MEDIUM): the header still said infinite volume first needs a universality theorem, and other docstring inconsistencies; R2 (LOW): a polynomial converging only in the order not chosen escapes `closed` (no such polynomial known); R3 (LOW): a docstring reason applies only to torus first; R4, R5 documentation | R1, R3 fixed (docstrings only); R2 stated in the header; four recommended controls added |
| 2026-11-27 | review controls 1–4 and the formal Recheck (`verify-logs/q25-o2-recheck-2026-11-27.md`) | **one claim of the review was false:** "changing the coefficients at finitely many spacings preserves convergence" holds torus first but fails volume first (counterexample `convergesVF_congr_needs_limit`) | the true statement (with a proviso) and the counterexample are both controls; Recheck PASS; Target v3 merged with the maintainer's OK |
| 2026-11-27 | study of OPE clauses (Q28; `notes/study-ope-clauses-2026-11-27.md`) | which short-distance laws of Yang–Mills can be stated exactly and exclude fake theories; the stress-tensor two-point law and the next-to-leading trace law qualified; a general OPE clause did not (§5) | the two laws proposed for Part C |
| 2026-11-27 | adversarial review of the two laws (Q29; `notes/review-ope-laws-adversarial-2026-11-27.md`) | **no fatal problem**; constants `4 dim g/π⁴`, `I_{ij,kl}(e_t)`, `102/121` recomputed; five points P1–P5, of which P2 and P3 were results already proved in the working repository that the v4 diff broke, and were repaired | Target v4 (2026-11-27, the maintainer's OK, merge 71d4bd1; log `verify-logs/q29-ope-laws-2026-11-27.md`) |
| 2026-11-27 | renaming to names that read without the working repository (Q27, Q30; merge 6851cea) | the statement is unchanged | kernel terms of every declaration compared with the old names (lean4export dumps; `verify-logs/q27-clean-names-2026-11-27.md`); v4 repeated under the new names and rechecked |
| 2026-11-28 | release polish (Q39) | the statement is unchanged; renames `Candidate` → `QFTCandidate`, `LatticeOrigin` → `WilsonLatticeOrigin`, `Candidate.S` → `QFTCandidate.euclidean`, `alone`/`aloneV`/`extendV` → `single`/`singleVol`/`extendedVol`; the drafted third short-distance law (not part of the Target) and the controls on the upstream OpenAI statement removed from the release | kernel terms compared with the previous names (lean4export dumps; `verify-logs/q39-release-polish-2026-11-28.md`); fresh-clone Recheck |
| 2026-11-28 | readability (Q42) | the statement is unchanged; renames `QFTCandidate.euclidean` → `schwingerAt`, `TraceNLOLawWith` → `TraceLawNextOrder`, `inversionTime`/`kron` → `inversionAlongTime`/`kronecker`; modules renamed (`Theory` → `Wightman`, `Lattice` → `WilsonLattice`, `Controls/Negative` → `Controls/TrivialAndFreeFail`, `ConnectedGroupsSpec` merged into `ConnectedGroups`); the ten definitions used from the upstream `ChallengeSpec.lean` copied into `Continuation.lean`, and that file dropped from the release | kernel terms compared with the previous names (lean4export dumps; `verify-logs/q42-readability-2026-11-28.md`); mutants of the comparison detected; fresh-clone Recheck |
| 2026-11-27 | Recheck of this snapshot of v4 (Q31; `verify-logs/q31-target-snapshot-v4-2026-11-27.md`) | round 1: build, axiom audit and `leanchecker` passed, but the strict source scan **failed** on the English word "admit" in a docstring (not the tactic) | docstring reworded; round 2 (commit 887601f): PASS |
| 2026-11-27 | reference check of the drafts and notes (Q33; `notes/check-references-2026-11-27.md`) | bibliographic data of every citation checked against Crossref, INSPIRE, arXiv or the publisher; five corrections (e.g. Jamin's journal reference); equation attributions checked against text extractions for Jamin, Zoller–Chetyrkin and Laine et al. | citations corrected |
| 2026-11-27 | pre-publication adversarial review of Target v4 as a whole (Q32; `notes/review-target-v4-prepublication-2026-11-27.md`) | no fatal problem; the README (Part C) and this file were not yet at v4; no positive control in the release; reducible representations (G1); six small docstring inaccuracies in the Lean header (H1–H6, not yet fixed: the header is a reviewed statement) | drafts brought to v4 (Q32b); the header fixes go through the Statement Gate |
| 2026-11-28 | header pass (H1–H6 of the Q32 review) | docstrings of the Lean header only | corrected; the maintainer saw and approved the text |
| 2026-11-29 | one connected two-point function (Q36 S4; `verify-logs/q36-s4-2026-11-29.md`) | `connectedTwo` duplicated `connectedPair Θ Θ` | `connectedTwo` removed; equivalence proved against verbatim copies of the old definitions (`Controls/BeforeQ42.lean`), with a mutant that must not build; the maintainer approved |
| 2026-12-05 | adversarial recheck of a study of the composite fields (working repository) | **the clause `closed` is false in the free U(1) lattice model**: the clover `F₀₁ + F₂₃` with coefficients `a⁻³` has convergent own correlations (an `O(a²)` artifact amplified by `a⁻⁶`) that no field reproduces; for Yang–Mills the clause therefore carried an unproved dynamical claim besides completeness | Statement Gate option O-F drafted: `closed` also asks the reflection pairing to converge |
| 2026-12-05 | adversarial review of O-F (blind to the drafter's reasoning) | **ADOPT WITH CHANGES**; a genuine weakening; no loophole found (sub-sectors, phase mixtures, sign and phase alternation, θ-vacua, parity); R1: one proved result of the working repository broke (one-token fix); R2, R3: two docstring rows of the Target inaccurate; R4: a control docstring overclaimed | R1–R4 fixed; **Target v5** (2026-12-05, the maintainer's approval with the diff shown); controls `Controls/ClosedOF.lean`; Recheck of the adopted commit PASS (fresh build, standard axioms, `leanchecker`) |
| 2026-12-10 | release preparation | two control files cited by the statement's docstrings and the changelog (`Controls.ClosedOF`, `Controls.BeforeQ42`) were missing from the snapshot map; the changelog and this file lacked v5; a control header still said "DRAFT, NOT adopted" | added and corrected before release; fresh-clone Recheck of this snapshot |

## 3. What humans have checked, and what not

* **The maintainer** decided the scope questions and approved every change of the statement, each time with the
  diff shown: the Part B relaxation (2026-11-14), `closed` and the removal of `coeffVolume` (2026-11-15), the
  restriction to connected groups and the header refresh, and keeping `NotWickOfFree` (2026-11-24), and the order
  of limits (2026-11-27), the two short-distance laws of Target v4 (2026-11-27), and the renaming (2026-11-27;
  the statement unchanged, kernel comparison shown); the header text (2026-11-28), one connected two-point function
  (2026-11-29) and the reflection pairing in `closed` (Target v5, 2026-12-05). Approving a change is not the same as checking the whole text.
* **A full human line-by-line review of the statement is pending.** It has not been done.
* **No outside expert has reviewed any part of it.** The questions prepared for experts are in §5.
* Every review in §2 was done by an AI agent. They are not independent of each other in the way human referees
  would be: they used models of the same family and read each other's notes.
* What the machine checks: the controls compile and depend only on the three standard axioms; `leanchecker`
  replays them. It does not check that `IsYangMills` captures Yang–Mills.

## 4. Sources, and how deeply each was read

Full references are in [CREDITS.md](CREDITS.md).

| Source | How it was used | How deeply it was read |
|---|---|---|
| A. Jaffe, E. Witten, *Quantum Yang–Mills theory* (Clay Mathematics Institute problem description) | the problem being stated | the official PDF, §3–4 and the footnote to §4, read (text extraction) by the 2026-11-24 reviewer and quoted in its §4; the 2026-11-13 review quotes it too. Not compared line by line with the rest of the text |
| OpenAI Yang–Mills Lean submission, `yang-mills-group/OpenAI-YM-20261028` at `3456e5e` | `Wightman.lean` is its `PublicTheory.lean` unchanged; `WilsonLattice.lean` is its `PublicWilson.lean` with additions; `Continuation.lean` copies ten definitions of its `ChallengeSpec.lean` (bodies unchanged, names changed); the Target grew out of an audit of its public statement `JointExistence` | its statement files read in full during the audit, and its verification rerun (working repository); its proof was not reviewed for this release |
| the Yang–Mills group's assessment of that submission (`yang-mills-group/YM`, assessment 1, 10 Nov 2026) | it prompted the Part B relaxation | the repository's sources and the 35-page assessment PDF read (text extraction) by an agent on 2026-11-14 |
| M. Jamin, JHEP 04 (2012) 099 | normalization of the leading-order ⟨ΘΘ⟩ correlator and of the trace anomaly | read (eqs. 2.2, 2.6–2.8) |
| trace anomaly (Collins–Duncan–Joglekar 1977; Nielsen 1977), two-loop β function (Caswell 1974; Jones 1974), the scalar gluonium sum rule (Novikov–Shifman–Vainshtein–Zakharov 1981), lattice textbooks (Montvay–Münster; Rothe), Kataev–Krasnikov–Pivovarov 1982, Chetyrkin–Kniehl–Steinhauser 1998 | the constants | **quoted from memory or through Jamin, not re-read**; equation numbers unverified. The constants were derived independently with SymPy (`notes/scripts/`) and re-derived on paper on 2026-11-24 |
| H. Osborn, A. Petkou, Ann. Phys. 231 (1994) 311 | the free-field stress-tensor two-point function and `C_T`, behind the amplitude `4 dim g/π⁴` and the tensor `I_{ij,kl}` | the bibliographic record was checked (Q33); the paper itself was not read for this release (the agents used its result from general knowledge). The constant was recomputed independently by Wick contraction (`notes/scripts/`) |
| M. F. Zoller, K. G. Chetyrkin, JHEP 12 (2012) 119 | a published perturbative result matched in Q28 for the stress-tensor correlator (eqs. (1.1), (3.4), (4.1)) | text extraction: eqs. (1.1), (3.4) and (4.1), including its numerical coefficient, checked in Q33; its eqs. (2.4), (3.5), (4.2)–(4.6) exist and have the described kind of content, not checked formula by formula |
| Wightman axioms (Streater–Wightman), Osterwalder–Schrader axioms | Part A | the Wightman definitions come from the OpenAI files; they were compared with Xi Yin's OSReconstruction definitions, and Part A was proved to give that library's Wightman record (working repository, Lean 4.35; not in this release). The books were not compared line by line |
| Xi Yin's OSReconstruction; M. R. Douglas's `lgt`; Mathlib | compared with (OSReconstruction, `lgt`) or built on (Mathlib) | see CREDITS.md |
| L. Alpöge and E. Sussman's YM4 Lean statement | compared with the Target in the working repository (read only) | cited only: it has no license, and none of its code is in this release |
| other physics cited in the reviews (Bałaban's ultraviolet stability, Vafa–Witten, cluster expansions, torons) | arguments about why genuine Yang–Mills should pass | from the reviewers' general knowledge, marked "[physics]" or "[unchecked]" in the notes |

## 5. Known gaps, choices stronger or weaker than Jaffe–Witten, open questions

The definition is **not equivalent** to Jaffe–Witten's problem. No review found a theory that passes `IsYangMills`
and is clearly not Yang–Mills, but each choice below may make the target harder than (or, for the OPE, weaker than)
Clay's.

**Stronger than Jaffe–Witten:**
* **The Wilson route (S2).** "Yang–Mills" means: reached as the continuum limit of the Wilson lattice action for
  `g` at θ = 0, with the two-loop bare coupling, periodic tori, fixed-stencil Wilson-loop fields, along iterated
  limits. Another construction (another action, gradient-flow fields, other boundary conditions, a diagonal limit)
  would need a universality theorem first.
* **Group class.** Connected compact groups with simple Lie algebra, in **every** faithful unitary representation
  with closed image (also reducible ones, each a separate obligation), including non-simply-connected groups such as
  SO(3). Jaffe–Witten say "compact simple gauge group".
* **`NotWickOfFree`** (non-triviality): Θ is not a Wick polynomial of finitely many generalized free fields with
  arbitrary two-point kernels, for all n-point functions. Redundant against every known witness and possibly very
  hard to prove (F2); kept by the maintainer's decision pending an expert. The header's remark that a Wick
  polynomial of infinitely many fields "B would have to exclude" understates what B does (it does exclude them; M5).
* **Completeness `closed`** asks for a full classification of renormalized lattice composites (F5). Since v5 only
  for polynomials whose reflection pairing converges as well as their own correlations; for a polynomial of definite
  reflection parity this is automatic.
* **Order of limits.** Either iterated order (torus first, or infinite volume first at each spacing), one order for
  every clause; not a diagonal limit, periodic boundary conditions only. A polynomial that converges only in the
  order not chosen is not covered (R2; no such polynomial is known).
* **Exact constants**, with no slack (S3): a convention error would make the problem unprovable rather than weaker.
  They are `3 dim g/π⁴` (trace law), `4 dim g/π⁴` times the tensor `I_{ij,kl}(e_t)` (stress-tensor law; Euclidean
  components, with the `(t,k),(t,k)` components negative), `102/121` (next-to-leading trace law, `b₁/b₀²`), `51/121`
  (Part B, `b₁/(2b₀²)`) and the one-loop slope `11 C_A/(24π²)`, where the adjoint Casimir `C_A` is computed in the
  trace form `−Re tr(XY)/(n+1)` (`2N²` for SU(N) in the defining representation; a wrong slope makes the bare
  coupling drift and no continuum limit exists). The first, fifth and `51/121` were checked twice (§2); `4 dim g/π⁴`,
  `I_{ij,kl}` and `102/121` were recomputed independently by Q28, Q29 and the Q32 reviewer (all AI).

**Weaker than Jaffe–Witten:**
* **No general operator product expansion.** Jaffe–Witten name the OPE explicitly. Since v4 the Target states
  two short-distance laws: the trace law to next-to-leading order, and the leading stress-tensor two-point law
  (the `T × T → 1` term of the OPE), plus the two-loop running of the bare coupling. A general OPE clause was
  studied and not added: the only forms found were either satisfied by fake theories too, or needed renormalized
  perturbation theory as a formal object (study of 2026-11-27, in the working repository).
* **Only the translation Ward identity is asked.** There is no rotation (Lorentz) Ward identity, so `T` is not
  required to generate Lorentz transformations, and the spins of the fields are not stated.
* **Part C alone does not identify Yang–Mills.** Free Maxwell fields (`dim g` of them) satisfy Part A, the Ward
  identity and the stress-tensor law exactly, and Part C sees the group only through `dim g` (two groups of equal
  dimension, such as Spin(7) and Sp(3), are indistinguishable to it). What makes the theory Yang–Mills is Part B (the
  state is the Wilson measure for `g`); Part C is the "agrees with asymptotic freedom" clause. The clauses that
  exclude free fields are the trace law and `NotWickOfFree`.

**Comparison with Jaffe–Witten, refreshed for v4** (JW's requirements from the official Clay text, as quoted in the
reviews; "relation" is the reviewers' judgment):

| JW requirement | Target v4 | Relation |
|---|---|---|
| Wightman (or OS) axioms, unique vacuum | Part A: W0–W3, Euclidean functions as the analytic continuation, unique vacuum | equivalent or stronger |
| compact simple gauge group | connected, simple Lie algebra, every faithful representation a separate obligation | stronger (v2: connected only) |
| quantum Yang–Mills (identification) | Part B: Wilson action for `g`, θ = 0, two-loop trajectory, fixed-stencil loop polynomials, periodic tori, one spacing sequence, either iterated order | stronger: a construction route (v3: either order) |
| local operators = gauge-invariant polynomials in F and covariant derivatives | `spans` and `closed`, same order | equivalent in spirit; cross-order gap R2 |
| a stress tensor | symmetric, translation Ward identity, Hermitian scalar trace, law 1 on every component | weaker (no Lorentz Ward identity); otherwise equal |
| short-distance agreement with asymptotic freedom; OPE | two-loop running; `⟨ΘΘ⟩_c` to next-to-leading order; `⟨TT⟩_c` leading; nothing else | weaker (no OPE beyond `T × T → 1`) |
| non-trivial | `A ≠ 0` and `NotWickOfFree` | stronger |
| mass gap Δ > 0 | `∃ m > 0`, no spectrum with `0 < q² < m²`, `q ≠ 0` | equivalent given Lorentz covariance |
| limits as spacing → 0, volume → ∞ (no order named) | either iterated order, periodic boundary conditions, no diagonal limit | stronger in boundary conditions and iterated form |
| uniqueness / universality | not asked | equal |

Net: not equivalent to Jaffe–Witten; stronger in route, representations, non-triviality and boundary conditions,
weaker in short-distance agreement and in the Lorentz Ward identity of the stress tensor. No reviewer found a
non-Yang–Mills theory admitted by a deviation. (The older table in the 2026-11-24 review is out of date: torus
first only, disconnected groups, no stress-tensor law.)

**Other choices:** θ = 0; only gauge-invariant local fields (no line operators); one spacing sequence chosen by the
prover, no universality or uniqueness asked (Jaffe–Witten ask neither); the mass gap stated on the joint
energy–momentum spectrum; the public W2 does not force translations to act trivially on labels (shown not
exploitable by an argument, F0, not formalized); vacuum uniqueness rejects mixtures of phases only together with
`closed` and the standard cluster theorem (R4, not formalized).

**Open questions for outside experts** (from the publication plan, 2026-11-27; longer list in the 2026-11-24
review §5 and the v3 review):
1. Is $\lim_{r\to0^+} r^8\log^2(1/r)\,\langle\Theta(x)\Theta(0)\rangle_c=3\dim G/\pi^4$ exactly the leading-order
   prediction, with no scheme, contact-term or improvement effect, and is an exact limit the honest statement?
2. Is the Wilson route, in either iterated order, acceptable as "quantum Yang–Mills" in Jaffe–Witten's sense? Any
   known obstruction in either order (torons and center symmetry on small tori; bulk transitions at fixed spacing)?
3. Does every fixed-stencil loop polynomial with convergent own correlations converge jointly with all local fields,
   and do these limits exhaust the local polynomials in F and its covariant derivatives?
4. Group class: unique vacuum for non-simply-connected groups at θ = 0; every faithful (also reducible)
   representation as a separate obligation.
5. Non-triviality: is `NotWickOfFree` true and provable for Yang–Mills, or is a nonzero trace amplitude (or a
   nonzero connected four-point function of Θ) enough? Since the two-point function can never exclude a Wick
   representation with arbitrary kernels, the clause is a statement about connected functions with n ≥ 3 of Θ: is
   there any known method to show that the connected three-point function of Θ in Yang–Mills is not a finite sum of
   products of pair functions?
6. (v4) Conventions of the stress-tensor law: the Euclidean `T_tk = i T^{0k}`, `T_tt = −T^{00}`, `Θ_E = −T^μ_μ`, and
   the sign of the `(t,k),(t,k)` component of `I_{ij,kl}(e_t)`; is the free-gluon value `4 dim g/π⁴` exactly right
   with no contact-term or scheme effect?
7. (v4) The next-to-leading trace law assumes `r⁸ L² ⟨ΘΘ⟩_c = A (1 + c log L/L + o(log L/L))`, i.e. a
   non-perturbative expansion in `1/L`: is this premise harder than the leading law?
8. Reducible representations: for a connected group in a reducible representation whose Wilson action is
   adjoint-dominated (e.g. SU(2), fundamental ⊕ adjoint), centre-flipped links are metastable, with density `a^{0.89}`
   per link along the two-loop trajectory (computed, Q32). Is the continuum limit of local observables pure
   Yang–Mills of the same group? Should a formal target ask for irreducible (or defining) representations only?

## 6. Errors made and corrected

* **The first draft allowed the mass gap on a sub-sector** (S1, 2026-11-13): fixed by `closed`.
* **The first form of `closed` could be voided** by a sign-alternating C-odd field (found 2026-11-14): fixed in v1.
* **A clause added on 2026-11-14 (`coeffVolume`) constrained nothing** (proved vacuous): removed in v1.
* **The original Part B excluded a valid construction** for non-physical reasons (2026-11-14): relaxed.
* **Part A asked too little regularity** of the analytic continuation for the bridge to an OS library (2026-11-14):
  strengthened.
* **The group class was wider than Jaffe–Witten**, which the documentation did not say (until 2026-11-24): v2.
* **Docstring errors**: "no subsequence" claimed for spacings (M1); a wrong failure-table row (M6); a stale status
  line ("DRAFT", old compile record); after v3, a known-gaps bullet that contradicted the new statement (R1). All
  corrected; the docstrings are part of the reviewed text.
* **A process gap:** the negative controls were called proved before any `leanchecker` run (until 2026-11-24).
* **A reviewer's claim was false** (2026-11-27): see the last rows of §2.
* **The v4 diff broke two proved results** of the working repository before it landed (P2, P3 of the Q29 review);
  they were repaired and rechecked before the merge.
* **The first snapshot recheck of v4 failed** (Q31, round 1): the strict source scan flagged the English word
  "admit" in a docstring. It was not the tactic and the build, axiom audit and `leanchecker` passed; the docstring
  was reworded and round 2 passed.
* **The Lean header had six small inaccuracies** (review Q32, H1–H6: e.g. it said the trivial theory passes all of
  Part B, which it does not if `closed` has a non-constant loop polynomial; the constants list omitted the slope
  `11 C_A/(24π²)`; a stale remark that the amplitude should be rechecked). Corrected on 2026-11-28 with the
  maintainer's OK on the text.
* **The clause `closed` of Targets v1–v4 was false in the free U(1) lattice model** (found 2026-12-05): a clover
  polynomial with `a⁻³` coefficients has convergent own correlations that no field reproduces, so for Yang–Mills
  the clause also asserted an unproved dynamical fact. Fixed in v5 by the reflection-pairing hypothesis, a
  weakening (§2).
* **The release map omitted two cited control files, and the changelog lacked v5** (found 2026-12-10, before
  release): corrected (§2).
* Smaller slips are in the logs, e.g. a wrong namespace in a first `#print axioms` run (`q25-o2-build`).

## 7. What is NOT claimed

* **No proof of the mass gap**, and no progress towards one. `MillenniumYangMills` is a definition (a `Prop`);
  nothing here proves it or any part of it.
* **Not a certified faithful formalization** of the Clay problem: the definition is stronger in several places and
  weaker in one (§5), and no expert has checked it.
* **Nothing computer-assisted** (interval arithmetic, numerical certificates) is in this release, and no result
  here depends on one.
* The controls are consistency checks on the definition, not results about Yang–Mills theory. **This release
  contains only negative controls, mutants and consistency checks between clauses, and no positive control:
  nothing in it shows that Parts A, B and C can be satisfied together** (a theory passing all of them would not be
  a proof of existence either, but its absence leaves open that the conjunction is inconsistent). In the working
  repository a partial positive control shows OpenAI's construction satisfying Part A, the Ward identity, the
  leading trace law and a Hermitian trace (for the text before v4; it fails Part B); nothing covers Part B,
  `NotWickOfFree`, the scalar clause or the v4 laws.
* No human has reviewed the statement line by line and no expert has reviewed it; every review was by AI agents.
* Claims attributed to other works are as stated by their authors or as read by AI agents (§4).

## 8. Redactions in this snapshot

The notes and logs are published unedited except for these redactions (the tool that generates the snapshot applies
exactly these and fails if any does not match):

| File | Redacted | Why |
|---|---|---|
| `notes/review-o2-adversarial-2026-11-27.md` | the local path of the worktree the reviewer read | a personal home-directory path and the private repository's name |
| `notes/partB-relaxation-review-2026-11-14.md` | the name of the build machine (a GitHub Codespace) | internal machine name |
| `verify-logs/q25-o2-build-2026-11-27.md` | the same | internal machine name |
| `verify-logs/q25-o2-recheck-2026-11-27.md` | the same; the build machine's hostname; the word for the maintainer's own computer | internal machine names |
| `notes/review-ope-laws-adversarial-2026-11-27.md` | the local worktree path; the word for the maintainer's own computer | personal path, personal machine |
| `notes/study-ope-clauses-2026-11-27.md` | the word for the maintainer's own computer; the wording of an account error message (the free compute quota was used up) | personal machine, account detail |
| `tools/kernel-compare/run_compare.sh` | a local path of the private publishing tool | personal path |
| `verify-logs/q27-clean-names-2026-11-27.md` | local paths of the private publishing tools and the snapshot repository; the build machine's name; the word for the maintainer's own computer | personal paths, internal machine names |
| `notes/check-references-2026-11-27.md`, `notes/review-target-v4-prepublication-2026-11-27.md` | local paths of the publication drafts and of a scratch script | personal paths |

**Included since 2026-11-28:** `notes/comparison-os-lgt-2026-11-13.md` (the comparison with OSReconstruction and
lgt; local paths redacted) and `notes/case-order-of-limits-2026-11-27.md` (the design note for v3).

**Referenced but not included** (decide before any public release): the notes the Lean header and the reviews
cite from the working repository, e.g. `notes/gross-group-YM-audit-2026-11-14.md` (an audit of another group's
work), the expert-question draft, the bridge files, the partial positive control `IsYangMillsPartial` (it needs a
full build of the OpenAI library) and the plan and session log.
