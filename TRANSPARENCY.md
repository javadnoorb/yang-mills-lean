# Transparency: how this statement was made and checked

This file says, without softening, how the Target (`MillenniumYangMills` / `IsYangMills` in
`YangMillsTarget/Statement.lean`) was made, who and what checked it, how it differs from the Clay problem, what
went wrong along the way, and what is not claimed. The full review history, version by version, is in
[CHANGELOG.md](CHANGELOG.md); the review notes themselves are in `notes/` (see `notes/README.md`), unedited except
the redactions in §7.

## 1. How it was made

* **An independent project**, started in November 2026 with an audit of the OpenAI Yang–Mills Lean submission (§6).
* **Drafted by AI agents under the maintainer's direction.** The statement, the Lean code, the controls, the reviews
  and these documents were drafted by AI agents: Claude Code (Anthropic's agentic coding tool) running Anthropic's
  Claude models. A coordinating agent wrote or reviewed each statement; separate agent instances proved the
  controls, did the adversarial reviews and the constants checks, and ran the rechecks. The maintainer chose the
  questions, made the decisions recorded in the changelog, and approved each change of the statement.
* **Working rules.** Statements are written before proofs; an agent that proves something may not change a
  statement silently (it must report a counterexample instead); every statement gets controls (a mutant that must
  be false, a sanity instance), and central definitions an adversarial review; a change to the Target needs the
  maintainer's approval with the diff shown.
* **Tools.** Lean 4 (v4.32.0), Mathlib and `leanchecker`; SymPy and NumPy for the constants checks
  (`notes/scripts/`); builds and rechecks on a cloud build machine and on GitHub Actions.
* **Where it lives.** The work happens in a private development repository, which holds much more than this release
  (other lattice proofs, other targets, a bridge to Xi Yin's OSReconstruction, reading notes, numerics). This
  repository is a generated snapshot of the Target and, since 2026-12-10, of the strong-coupling lattice package
  (§8) and, since 2026-12-12, of the proofs of two controls (§9); the Lean files are byte-identical to their sources except the first
  comment line (README, "Layout"). Most reviews were done on the same declarations under older internal names; the
  renamings are checked at the level of kernel terms (CHANGELOG, "Names", "Release polish", "Readability").

## 2. What is checked, and by whom

* **The machine** checks that the controls compile and depend only on the three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with `leanchecker` replaying them: a fresh-clone recheck (source scan for
  `sorry` and similar, build, axiom audit, `leanchecker`) passed for Target v5 in the development repository on
  2026-12-05, and for Target v6 on a fresh GitHub Actions runner on 2026-12-10 (before the files were moved into
  place: `Statement.lean` byte-identical, the control files differing only in comments); this repository's GitHub
  Actions workflow repeats the build, the axiom audit and `leanchecker` on every push. **It does not check that `IsYangMills` captures Yang–Mills.**
* **AI agents** did every review (adversarial reviews, constants checks, reference check; listed in the CHANGELOG).
  They are not independent of each other in the way human referees would be: they used models of the same family
  and read each other's notes. Severity words in the notes are the reviewers' own.
* **The maintainer** decided the scope questions and approved every change of the statement, each time with the
  diff shown: the Part B relaxation (2026-11-14), `closed` and the removal of `coeffVolume` (2026-11-15), the
  restriction to connected groups, the header refresh and keeping `NotWickOfFree` (2026-11-24), the order of limits
  and the two short-distance laws of Target v4 (2026-11-27), the renaming (2026-11-27; the statement unchanged,
  kernel comparison shown), the header text (2026-11-28), one connected two-point function (2026-11-29), the
  reflection pairing in `closed` (Target v5, 2026-12-05) and the three changes of Target v6 (2026-12-10: the
  non-triviality clause about the whole theory, the rotation Ward identity, the choice of representation).
  Approving a change is not the same as checking the whole text.
* **A full human line-by-line review of the statement has not been done.**
* **No outside expert has reviewed any part of it.** The questions prepared for experts are at the end of §3.

**Partial positive control (development repository, not in this release).** It needs the OpenAI library. It shows
that OpenAI's construction satisfies Part A, the Ward identity, the leading trace law and a Hermitian trace, for the
statement as it stood before v4. It does not cover Part B (OpenAI's construction fails it), the non-triviality
clause, the scalar clause, the v4 laws or the v6 rotation Ward identity.

**Earlier names of the declarations.** The development repository also keeps the statement under older internal
names (namespaces `YangMills.Clean`, `YangMills.Audit`, `YangMills.O2`, ...), which its other proofs import. A
comparison of the exported kernel terms shows that the two are the same declarations up to the renaming:
`verify-logs/q27-clean-names-2026-11-27.md`, and for the later renames listed in [CHANGELOG.md](CHANGELOG.md),
`verify-logs/q39-release-polish-2026-11-28.md` and `verify-logs/q42-readability-2026-11-28.md`.

## 3. Known gaps, and choices stronger or weaker than Jaffe–Witten

The definition is **not equivalent** to Jaffe–Witten's problem. No review found a theory that passes `IsYangMills`
and is clearly not Yang–Mills, but each choice below may make the target harder than (or, where weaker, easier than)
Clay's. Labels such as S2 or F5 point to findings in the review notes.

**Stronger than Jaffe–Witten:**
* **The Wilson route (S2).** "Yang–Mills" means: reached as the continuum limit of the Wilson lattice action for
  `g` (in a representation chosen by the construction, next item) at θ = 0, with the two-loop bare coupling, periodic tori, fixed-stencil Wilson-loop fields, along iterated
  limits. Another construction (another action, gradient-flow fields, other boundary conditions, a diagonal limit)
  would need a universality theorem first.
* **The representation of Part B.** The group class is that of Jaffe–Witten ("compact simple gauge group"):
  connected compact groups with simple Lie algebra, including non-simply-connected groups such as SO(3), one
  obligation per group (since v6; v5 asked for **every** faithful unitary representation, each a separate
  obligation). The construction chooses one faithful unitary representation (a presentation isomorphic to the group
  as a topological group) for its Wilson action, and that representation must **see every automorphism**: every
  trace-preserving continuous automorphism of it is inner. Without this, SU(3) in `3 ⊕ 3̄` (the same Wilson
  measure as the defining representation) has loop traces blind to charge conjugation, so `closed` would never force
  the C-odd sector into the theory, and the gap could be proved on the C-even sector alone. Such a representation
  exists for every compact connected simple group (SU(N): the defining one; Spin(4k+2): a half-spin; Spin(4k):
  `S₊ ⊕ V`; Spin(8): `S₊ ⊕ 2V`; E₆: `27`; groups without outer automorphisms: any) [argued, not formalized]. The
  one-loop slope is computed in the trace form of the chosen representation, so the two-loop trajectory is the same
  bare coupling for every choice. Residual (as in v5): the algebra generated by the traces in one representation
  need not be all gauge-invariant functions (junction-type invariants); without a symmetry behind it this is not
  expected to split off a sector.
* **Completeness `closed`** asks for a full classification of renormalized lattice composites (F5). Since v5 only
  for polynomials whose reflection pairing converges as well as their own correlations; for a polynomial of definite
  reflection parity this is automatic.
* **Order of limits.** Either iterated order (torus first, or infinite volume first at each spacing), one order for
  every clause; not a diagonal limit, periodic boundary conditions only. A polynomial that converges only in the
  order not chosen is not covered (R2; no such polynomial is known).
* **Exact constants**, with no slack (S3): a convention error would make the problem unprovable rather than weaker.
  They are `3 dim g/π⁴` (trace law), `4 dim g/π⁴` times the tensor `I_{ij,kl}(e_t)` (stress-tensor law; Euclidean
  components, the `(t,k),(t,k)` components negative), `102/121` (next-to-leading trace law, `b₁/b₀²`), `51/121`
  (Part B, `b₁/(2b₀²)`) and the one-loop slope `11 C_A/(24π²)`, with the adjoint Casimir `C_A` computed in the trace
  form `−Re tr(XY)/(n+1)` of the chosen representation (`2N²` for SU(N) in the defining representation; a wrong slope makes the bare coupling
  drift and no continuum limit exists). `3 dim g/π⁴`, `11 C_A/(24π²)` and `51/121` were checked twice
  (2026-11-13 and 2026-11-24); `4 dim g/π⁴`, `I_{ij,kl}` and `102/121` were recomputed independently by the
  2026-11-27 study of short-distance laws, its adversarial review and the v4 pre-publication review (all AI).

**Weaker than Jaffe–Witten:**
* **No general operator product expansion.** Jaffe–Witten name the OPE explicitly. Since v4 the Target states two
  short-distance laws, the trace law to next-to-leading order and the leading stress-tensor two-point law (the
  `T × T → 1` term of the OPE), plus the two-loop running of the bare coupling. A general OPE clause was studied and
  not added: the only forms found were either satisfied by fake theories too, or needed renormalized perturbation
  theory as a formal object (`notes/study-ope-clauses-2026-11-27.md`).
* **The stress tensor need not transform as a tensor.** Since v6 the translation and the rotation (Lorentz) Ward
  identities are both asked, so `T` generates the Lorentz transformations of every field (the spin part through the
  Lorentz action on field labels of Part A; for boosts a factor `i`, with `−i` also admitted). Still not asked: that
  `T_ij` itself transforms as a tensor (only its trace is required to be a scalar; argued harmless given the laws);
  the spins of the fields are that Lorentz action, not listed field by field. The rotation identity also requires
  the Lorentz action on a label to be differentiable in the rapidity, a regularity demand v5 did not make; it holds
  when every field lies in a finite-dimensional Lorentz multiplet, as all local fields of bounded dimension do.
* **Part C alone does not identify Yang–Mills.** Free Maxwell fields (`dim g` of them) satisfy Part A, the Ward
  identities and the stress-tensor law exactly, and Part C sees the group only through `dim g` (Spin(7) and Sp(3),
  of equal dimension, are indistinguishable to it). What makes the theory Yang–Mills is Part B (the state is the
  Wilson measure for `g`); Part C is the "agrees with asymptotic freedom" clause. The clauses that exclude free
  fields are the trace law (with its `log²` it excludes every theory whose `⟨ΘΘ⟩_c` is a power at short distance:
  free, massive free and scale-invariant theories) and `NotWickTheory` (every Wick theory of finitely many
  generalized free fields). Since v6 the non-triviality clause is about the theory as a whole (Jaffe–Witten's
  "non-trivial": the measure is not Gaussian); v1–v5 asked that the trace alone not be a Wick polynomial
  (`NotWickOfFree`), which is stronger. A theory whose trace alone is a Wick polynomial, next to a non-Wick sector,
  passes Part C (the trace laws hold for a generalized free field with a log-dressed spectral weight); none with a
  Ward stress tensor is known, and Part B excludes it (the state is the Wilson measure), as it excludes Wick
  polynomials of infinitely many generalized free fields.

**Comparison with Jaffe–Witten, for Target v6** (JW's requirements from the official Clay text, as quoted in the
reviews; "relation" is the reviewers' judgment; the v6 changes are in the rows on the gauge group, the stress tensor
and non-triviality; the v5 change was in `closed`, the local-operators row):

| JW requirement | Target v6 | Relation |
|---|---|---|
| Wightman (or OS) axioms, unique vacuum | Part A: W0–W3, Euclidean functions as the analytic continuation, unique vacuum | equivalent or stronger |
| compact simple gauge group | connected, simple Lie algebra, one obligation per group (Part B chooses a faithful representation that sees every automorphism) | equal in substance (v2: connected only; v6: one obligation per group; the representation condition belongs to the Wilson route) |
| quantum Yang–Mills (identification) | Part B: Wilson action for `g` in a chosen faithful representation that sees every automorphism, θ = 0, two-loop trajectory, fixed-stencil loop polynomials, periodic tori, one spacing sequence, either iterated order | stronger: a construction route (v3: either order) |
| local operators = gauge-invariant polynomials in F and covariant derivatives | `spans` and `closed`, same order; since v5 `closed` covers only loop polynomials whose reflection pairing converges as well as their own correlations (automatic for a polynomial of definite reflection parity) | equivalent in spirit; cross-order gap R2; since v5 a field direction with vanishing own correlations but nonzero norm, reached by amplifying lattice artifacts, is not certified complete (own-moment completeness replaced by norm completeness) |
| a stress tensor | symmetric, translation and rotation Ward identities (it generates translations and Lorentz transformations), Hermitian scalar trace, the stress-tensor law on every component | equal, except that `T_ij` is not required to transform as a tensor (only its trace as a scalar); v5 lacked the rotation Ward identity |
| short-distance agreement with asymptotic freedom; OPE | two-loop running; `⟨ΘΘ⟩_c` to next-to-leading order; `⟨TT⟩_c` leading; nothing else | weaker (no OPE beyond `T × T → 1`) |
| non-trivial | `A ≠ 0` and `NotWickTheory`: the theory is not a Wick theory of finitely many generalized free fields | equal in substance (JW: a non-Gaussian measure); v1–v5's `NotWickOfFree` (the trace alone) was stronger |
| mass gap Δ > 0 | `∃ m > 0`, no spectrum with `0 < q² < m²`, `q ≠ 0` | equivalent given Lorentz covariance |
| limits as spacing → 0, volume → ∞ (no order named) | either iterated order, periodic boundary conditions, no diagonal limit | stronger in boundary conditions and iterated form |
| uniqueness / universality | not asked | equal |

Net: not equivalent to Jaffe–Witten; stronger in route (including the choice of representation) and boundary
conditions, weaker in short-distance agreement and in the tensor covariance of the stress tensor. No reviewer found a
non-Yang–Mills theory admitted by a deviation. v6 is neither stronger nor weaker than v5 as a formula: its
non-triviality clause and its choice of representation weaken v5, its rotation Ward identity strengthens it. (The
older table in the 2026-11-24 review is out of date: torus first only, disconnected groups, no stress-tensor law,
the completeness clause before v5.)

**Other choices:** θ = 0; only gauge-invariant local fields (no line operators); one spacing sequence chosen by the
prover, no universality or uniqueness asked (Jaffe–Witten ask neither); the mass gap stated on the joint
energy–momentum spectrum; the public W2 does not force translations to act trivially on labels (shown not
exploitable by an argument, F0, not formalized); vacuum uniqueness rejects mixtures of phases only together with
`closed` and the standard cluster theorem (R4, not formalized).

**Open questions for outside experts** (from the publication plan, 2026-11-27; longer lists in §5 of the 2026-11-24
review and in the v3 review):
1. Is $\lim_{r\to0^+} r^8\log^2(1/r)\,\langle\Theta(x)\Theta(0)\rangle_c=3\dim G/\pi^4$ exactly the leading-order
   prediction, with no scheme, contact-term or improvement effect, and is an exact limit the honest statement?
2. Is the Wilson route, in either iterated order, acceptable as "quantum Yang–Mills" in Jaffe–Witten's sense? Any
   known obstruction in either order (torons and center symmetry on small tori; bulk transitions at fixed spacing)?
3. Does every fixed-stencil loop polynomial with convergent own correlations converge jointly with all local fields,
   and do these limits exhaust the local polynomials in F and its covariant derivatives?
4. Group class: unique vacuum for non-simply-connected groups at θ = 0. (Changed in v6: one representation per
   group, chosen by the construction among those that see every automorphism, instead of every faithful
   representation as a separate obligation. Remaining question: is that condition the right one, and is the
   argument that such a representation exists for every compact connected simple group complete?)
5. Non-triviality (changed in v6): is `NotWickTheory` (the theory is not a Wick theory of finitely many generalized
   free fields) the right reading of Jaffe–Witten's "non-trivial", and is it provable for Yang–Mills? A route under
   study: a conserved stress tensor obeying the Ward identities may force equations of motion on any finite Wick
   theory that only free fields satisfy, which the trace law excludes; is such a lemma known? (The v5 question, whether
   the trace ALONE is not a Wick polynomial, no longer bears on the Target.)
6. Conventions of the stress-tensor law (v4): the Euclidean `T_tk = −i T^{0k}` (equivalently `T_tk = i T_{0k}` with
   lower indices; earlier versions of this file had the sign wrong), `T_tt = −T^{00}`, `Θ_E = −T^μ_μ`, and
   the sign of the `(t,k),(t,k)` component of `I_{ij,kl}(e_t)`; is the free-gluon value `4 dim g/π⁴` exactly right
   with no contact-term or scheme effect?
7. The next-to-leading trace law (v4) assumes `r⁸ L² ⟨ΘΘ⟩_c = A (1 + c log L/L + o(log L/L))`, a non-perturbative
   expansion in `1/L`: is this premise harder than the leading law?
8. Reducible representations (resolved in v6 as a question about the Target): since v6 the construction chooses
   the representation, so no representation with metastable lattice defects (e.g. SU(2) in fundamental ⊕ adjoint,
   with centre-flipped links of density `a^{0.89}` per link along the two-loop trajectory, computed in the v4
   pre-publication review) has to be handled; the defining representations of SU(N) and Sp(N) are the standard
   choice. Whether the continuum limit in such a representation is pure Yang–Mills of the same group remains a
   physics question, no longer an obligation.
9. The rotation Ward identity (v6): are its conventions right (spatial factor `+1`, boost factor `i` for the
   continuation `t = iτ` used here; checked numerically for free fields), and is it the right way to ask that the
   stress tensor generate the Lorentz group?

## 4. Errors found and corrected

Each entry gives the date found; details and the reviews are in [CHANGELOG.md](CHANGELOG.md).

* **The mass gap could be proved on a sub-sector of fields** (S1, 2026-11-13): fixed by the completeness clause `closed`.
* **The first `closed` could be voided** by a sign-alternating C-odd field, and **a clause added for the relaxed Part B (`coeffVolume`) constrained nothing** (both 2026-11-14): fixed in v1.
* **Part B excluded a valid construction** for non-physical reasons, and **Part A asked too little regularity** of the continuation for the bridge to an OS library (2026-11-14): relaxed and strengthened.
* **The group class was wider than Jaffe–Witten** (disconnected images such as O(2n)), undocumented (2026-11-24): fixed in v2.
* **Process slips:** the negative controls were called proved before any `leanchecker` run (until 2026-11-24); a reviewer's claim about finite-spacing changes was false in the volume-first order (2026-11-27; the true statement and the counterexample are now controls); the v4 diff broke two proved results of the development repository before it landed (repaired and rechecked before the merge); the first snapshot recheck of v4 failed its strict source scan on the English word "admit" in a docstring (not the tactic; reworded, round 2 passed); the release map omitted two cited control files and the changelog lacked v5 (2026-12-10, fixed before release); open question 6 of this file stated the Euclidean `T_tk = i T^{0k}` with the wrong sign (found by the v6 review, 2026-12-10; harmless for the statement, which uses only products of two such components, and now corrected).
* **Docstring slips** (part of the reviewed text, all corrected): "no subsequence" claimed for spacings (M1); a wrong failure-table row (M6); a stale status line; after v3 a known-gaps bullet contradicting the statement (R1); six small inaccuracies of the Lean header (H1–H6, e.g. that the trivial theory passes all of Part B, which it does not if `closed` has a non-constant loop polynomial; the slope `11 C_A/(24π²)` missing from the constants list; corrected 2026-11-28 with the maintainer's OK on the text). Smaller slips are in the logs, e.g. a wrong namespace in a first `#print axioms` run (`verify-logs/q25-o2-build-2026-11-27.md`).
* **The clause `closed` of Targets v1–v4 was false in the free U(1) lattice model** (2026-12-05): a clover polynomial with `a⁻³` coefficients has convergent own correlations that no field reproduces, so for Yang–Mills the clause also asserted an unproved dynamical fact. Fixed in v5 by the reflection-pairing hypothesis, a weakening.
* **The first draft of the v6 representation choice reopened the sub-sector failure** (2026-12-10, found by the adversarial review of the v6 changes before adoption): letting the construction choose any faithful representation admitted SU(3) in `3 ⊕ 3̄`, whose loop traces cannot see the C-odd sector, so the gap could have been proved on the C-even sector alone. Fixed before adoption by the condition that the chosen representation see every automorphism.

## 5. What is NOT claimed

* **No proof of the mass gap**, and no progress towards one. `MillenniumYangMills` is a definition (a `Prop`);
  nothing here proves it or any part of it.
* **Not a certified faithful formalization** of the Clay problem: the definition is stronger in several places and
  weaker in two (§3: no general operator product expansion; the stress tensor need not transform as a tensor), and
  no expert has checked it.
* **The lattice results are not a step towards the Target.** The strong-coupling theorems of `Lattice/` (§8) hold
  at a fixed lattice spacing and small β only; the continuum limit needs β → ∞. They are not used by the Target.
* **Nothing computer-assisted** (interval arithmetic, numerical certificates) is in this release, and no result
  here depends on one.
* The controls are consistency checks on the definition, not results about Yang–Mills theory. **This release
  contains only negative controls, mutants and consistency checks between clauses, and no positive control:
  nothing in it shows that Parts A, B and C can be satisfied together** (a theory passing all of them would not be
  a proof of existence either, but its absence leaves open that the conjunction is inconsistent). In the
  development repository a partial positive control shows OpenAI's construction satisfying Part A, the Ward
  identity, the leading trace law and a Hermitian trace (for the text before v4; it fails Part B); nothing covers
  Part B, the non-triviality clause, the scalar clause, the v4 laws or the v6 rotation Ward identity.
* No human has reviewed the statement line by line and no expert has reviewed it; every review was by AI agents.
* Claims attributed to other works are as stated by their authors or as read by AI agents (§6).

## 6. Sources, and how deeply each was read

Full references are in [CREDITS.md](CREDITS.md).

| Source | Used for | How deeply read |
|---|---|---|
| Jaffe–Witten, *Quantum Yang–Mills theory* (Clay problem description) | the problem being stated | official PDF §3–4 and the footnote to §4, read (text extraction) and quoted by the 2026-11-24 reviewer; quoted in the 2026-11-13 review too; the rest not compared line by line |
| OpenAI Yang–Mills Lean submission (`yang-mills-group/OpenAI-YM-20261028` at `3456e5e`) | `Wightman.lean` (its `PublicTheory.lean`, unchanged), `WilsonLattice.lean` (its `PublicWilson.lean`, with additions), ten definitions of its `ChallengeSpec.lean` in `Continuation.lean`; the Target grew out of an audit of its statement `JointExistence` | statement files read in full and its verification rerun during the audit (development repository); its proof not reviewed for this release |
| the Yang–Mills group's assessment of that submission (`yang-mills-group/YM`, assessment 1, 10 Nov 2026) | prompted the Part B relaxation | sources and the 35-page PDF read (text extraction) by an agent, 2026-11-14 |
| M. Jamin, JHEP 04 (2012) 099 | normalization of the leading ⟨ΘΘ⟩ correlator and of the trace anomaly | read (eqs. 2.2, 2.6–2.8) |
| M. F. Zoller, K. G. Chetyrkin, JHEP 12 (2012) 119 | a published perturbative result for the stress-tensor correlator, matched in the 2026-11-27 study | eqs. (1.1), (3.4), (4.1) and its numerical coefficient checked in a text extraction (reference check of 2026-11-27); eqs. (2.4), (3.5), (4.2)–(4.6) exist with the described kind of content, not checked formula by formula |
| H. Osborn, A. Petkou, Ann. Phys. 231 (1994) 311 | free stress-tensor two-point function, `C_T` (amplitude `4 dim g/π⁴`, tensor `I_{ij,kl}`) | bibliographic record checked; the paper not read (result used from general knowledge); the constant recomputed by Wick contraction (`notes/scripts/`) |
| trace anomaly (Collins–Duncan–Joglekar; Nielsen), two-loop β (Caswell; Jones), the gluonium sum rule (Novikov–Shifman–Vainshtein–Zakharov), Kataev–Krasnikov–Pivovarov, Chetyrkin–Kniehl–Steinhauser, lattice textbooks (Montvay–Münster; Rothe) | the constants | **quoted from memory or through Jamin, not re-read**; equation numbers unverified; the constants derived independently with SymPy (`notes/scripts/`) and re-derived on paper on 2026-11-24 |
| Wightman (Streater–Wightman) and Osterwalder–Schrader axioms | Part A | definitions from the OpenAI files, compared with Xi Yin's OSReconstruction (Part A proved to give that library's Wightman record in the development repository, Lean 4.35; not published); the books not compared line by line |
| OSReconstruction; M. R. Douglas's `lgt`; Mathlib | compared with (OSReconstruction, `lgt`), built on (Mathlib) | see CREDITS.md |
| L. Alpöge and E. Sussman's YM4 Lean statement | compared with the Target in the development repository (read only) | cited only: no license; none of its code is here |
| other physics in the reviews (Bałaban's ultraviolet stability, Vafa–Witten, cluster expansions, torons) | arguments for why genuine Yang–Mills should pass | reviewers' general knowledge, marked "[physics]" or "[unchecked]" in the notes |

## 7. Redactions in this snapshot

The notes, logs and tools are published unedited except for these redactions (the tool that generates the snapshot
applies exactly these and fails if any does not match):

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
| `notes/comparison-os-lgt-2026-11-13.md` | local paths | personal paths |

**Referenced but not included:** files of the development repository that the Lean header, the reviews and the
changelog cite, e.g. `notes/gross-group-YM-audit-2026-11-14.md` (an audit of another group's work), the
expert-question draft, the bridge files, the partial positive control `IsYangMillsPartial` (it needs a full build of
the OpenAI library), the log of the 2026-11-29 edit (`verify-logs/q36-s4-2026-11-29.md`), the notes of the v5
and v6 changes (three studies and the adversarial review of 2026-12-10), and the plan and session log.

## 8. The strong-coupling lattice package (`Lattice/`, added 2026-12-10)

What the theorems say, and what they do not, is in the README ("Proved: strong-coupling lattice gauge theory").
This section says how the package was made and checked.

* **Known results.** The theorems are classical (Osterwalder–Seiler 1978; Seiler, LNP 159, 1982). Nothing in the
  package is new mathematics. The two references were written out from general knowledge for this release; their
  bibliographic data were not re-checked against a database, and the books and papers were not re-read for it.
* **The proofs are not transcriptions.** They follow a route sketched by an AI agent in the development
  repository's plan: for `β ≥ 0` all polymer activities are nonnegative, so partial sums are bounded by full sums
  and no convergent cluster expansion is needed for the upper bounds; the infinite-volume limit compares two
  copies of the system on one torus. The machine checks the proofs; the route itself was not compared with the
  literature by a human.
* **Drafted by AI agents**, under the same working rules as the Target (§1): the statements were written before
  the proofs (for the positivity and plaquette-correlation statements, by the coordinating agent, as the file
  headers say), and separate agent instances wrote the proofs. One statement was corrected before it was proved:
  the first version of `PositiveSpec.lean` assumed only that the single-link measure is invariant under inversion,
  and the proving agent found a counterexample (recorded in that file's header); left invariance was added.
* **Machine checks.** In the development repository a full fresh-clone check passed on 2026-11-29 (cloud build
  machine): build, source scan, the axioms of every constant (in two import groups, because AreaLaw and Clustering
  declare the same auxiliary names), and `leanchecker` on every module. Since then the files changed only in
  comments (2026-11-30: `Transfer.lean`, `YMGapSpec.lean`; checked comment-only by a comment-stripping comparison
  and by comparing the exported kernel terms, no difference). On 2026-12-10, after Target v6 was adopted, all 19
  modules were rebuilt on a fresh GitHub Actions runner as the import closure of `LatticeAreaLaw` and of
  `Positive`/`YMStrongGap`, with `leanchecker` on those top modules and on `AreaLaw`, and with the axioms of the two
  area-law theorems printed (standard only). This repository's workflow checks every module and every constant on
  every push.
* **Reviews.** Every statement file has an "Attack on the statements" (or equivalent) section written by the
  drafting agent: why each hypothesis is needed and why the statement is not vacuous. An AI review (2026-11-30) of
  the two unproved hypotheses in `Transfer.lean` (`StrongCouplingTransferOperator`, `LinkReflectionPositivity`)
  found them faithful to Osterwalder–Seiler. Before this release an AI agent did a short adversarial read of the
  three headline statements (area law, clustering, spectral gap): they are not vacuous (each holds at `β = 0` with a
  nontrivial bound, and for `β < 1/c` gives genuine exponential decay), the gap holds for every transfer matrix that
  reproduces the lattice limits (not only for a convenient one), and the README describes them as stated. **No
  dedicated independent adversarial review of these statements was done, no human has reviewed them line by line,
  and no expert has reviewed them.** No mutant (a false variant shown false in Lean) exists for them yet; the
  counterexamples that motivate the hypotheses (a loop wrapping the torus, a group with trivial centre) are argued
  in the file headers, not proved in Lean.
* **Third-party file.** `Lattice/ChallengeSpec.lean` is the OpenAI submission's `ChallengeSpec.lean` (Apache-2.0),
  unchanged except its import line (and the header line of this snapshot); see NOTICE. Ten of its definitions also
  appear, renamed, in `YangMillsTarget/Continuation.lean`; the two copies are independent declarations.

## 9. Proofs of the controls C3 and C4 (`ControlProofs/`, added 2026-12-12)

* **What.** `ControlProofs/Pasym.lean` proves two controls that `YangMillsTarget/Controls/NotWickTheory.lean` states
  without proof: C3 `TraceLawExcludesPowerLaws` and C4 `NotOfPowerLaw` (README, "Controls"). The statements are the
  Target's own; the audit file `tools/AxAuditControls.lean.in` checks with `example`s that the proofs have exactly
  those types. The lemma they use, P_asym (`PasymStatement`), was stated before its proof
  and reviewed by an AI agent together with its mutant (log powers `ℓ ≥ −2` allowed: false, since `r⁻⁸ log⁻²(1/r)`
  has the limit 1; that refutation is in the development repository, not in this release).
* **How it was made.** Drafted by AI agents under the rules of §1. The file was split out of a larger file of the
  development repository (which also holds statements that are not part of this release) by moving the declarations
  unchanged; two docstrings lost internal labels. Both the original and the split were rechecked on fresh GitHub
  Actions runners on 2026-12-12 (build, statement match, axioms standard only, `leanchecker`).
* **Not claimed.** C3 and C4 are consistency checks on the definition (they show that scale-invariant theories
  fail Part C), not results about Yang–Mills theory. No human has reviewed the proofs line by line; the Lean kernel
  checked them.
