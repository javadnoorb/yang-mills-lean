# Changelog of the Target

All dates are in 2026 (written in full in the headings). Newest first. Commit hashes refer to the private development
repository (not published); they also appear in the Lean header and the logs. Each change of the statement was
approved by the maintainer with the diff shown. Every review was done by AI agents; each entry names its review
notes (`notes/`, see `notes/README.md`) and recheck logs (`verify-logs/`). A "recheck" below means a fresh-clone
recheck: source scan, build, `#print axioms` showing only the three standard axioms, and `leanchecker`.

## Added 2026-12-12: proofs of the controls C3 and C4 (the Target unchanged)

The Target (`Statement.lean`) and its control files are unchanged.

* **Two stated-only controls are now proved.** `Controls/NotWickTheory.lean` states C3
  `TraceLawExcludesPowerLaws` (the trace law excludes every two-point function that is, near `0`, a finite sum of
  powers) and C4 `NotOfPowerLaw` (a candidate all of whose fields have power-law connected two-point functions
  fails `IsYangMills` for every group with simple Lie algebra) with their intended verdict TRUE, without proof. Both
  are now proved, in a new Lake library `ControlProofs` (folder `ControlProofs/`, module `Pasym`):
  `traceLawExcludesPowerLaws_proof` and `notOfPowerLaw_proof`, from Lemma P_asym (`pasym : PasymStatement`; a finite
  expansion in `rⁿ log^ℓ(1/r)`, `ℓ ≥ 0`, plus a remainder `O(r^N log^L(1/r))`, `N > −8`, never has the trace-law
  limit `A ≠ 0`). So every scale-invariant theory (free massless gluons, any CFT, a generalized free field of definite
  dimension) is proved to fail Part C. The header of `NotWickTheory.lean` still lists C3 and C4 as stated only: the
  Target's files are kept as approved, and the proofs live outside its library. The file is published byte-identical
  to its source in the development repository except the first line; its namespace (`YangMills.Targets.LemmaG`) is
  the one it was written in there.
* **Checks.** Fresh-clone recheck in the development repository (build, statement match, `#print axioms` standard
  only, `leanchecker`) on GitHub Actions on 2026-12-12. The public workflow now also builds `ControlProofs`, scans
  it, audits the axioms of each of its constants (`tools/AxAuditControls.lean.in`, with `example`s checking that the
  proofs have exactly the Target's statements of C3 and C4) and runs `leanchecker` on it.

## Added 2026-12-10: the strong-coupling lattice package (the Target unchanged)

Released with the maintainer's approval (2026-12-10). The Target (`Statement.lean`) and its controls are unchanged.

* **New Lake library `Lattice`** (folder `Lattice/`, 19 modules): machine-checked proofs of the classical
  strong-coupling results of Wilson lattice gauge theory at fixed lattice spacing and small β (Osterwalder–Seiler
  1978; Seiler, LNP 159): the area law, exponential clustering, decay in time, site and link reflection positivity,
  the infinite-volume limit, and a positive infinite-volume transfer matrix with a spectral gap `≥ −log(cβ)` in
  lattice units; plaquette correlations decay exponentially. README, "Proved: strong-coupling lattice gauge theory",
  says what each theorem states and what it does not (nothing about the continuum limit or the problem the Target
  states). The files were written in the development repository in November 2026 (comments last edited on
  2026-11-30) and are published byte-identical except the first line. Four statement files come with them because
  the lattice files import them (`ChallengeSpec.lean` from the OpenAI submission, unchanged except its import;
  `StrongSpec.lean`, `StrongSpec2.lean`, `YMGapSpec.lean`); their open `Prop`s are not claimed.
* **Checks.** The public workflow now also builds `Lattice`, scans its sources (four comment lines that say "no
  `sorry`" are listed in `tools/scan_allow.txt`), audits the axioms of every constant in two import groups
  (`tools/AxAuditLatticeA.lean.in`, `tools/AxAuditLatticeB.lean.in`) and runs `leanchecker` on every module.
* **Fix to the axiom audit of the Target.** `tools/AxAudit.lean.in` still named a v5 control removed in v6
  (`ShortDistance.IsYangMills.toBase`), so its `#print axioms` list stopped with an error (the per-constant audit
  before it ran and was clean); it is replaced by the v6 list (the v5 comparison `isYangMillsV5_toBase` and the v6
  controls), and the workflow now fails if an audit file does not compile.

## Target v6, 2026-12-10 (approved by the maintainer, 2026-12-10; current)

Three changes of `IsYangMills`, approved together with the diff shown. `MillenniumYangMills` itself reads as before.

* **Non-triviality is about the whole theory.** Part C's clause `NotWickOfFree Θ` (the trace `Θ` alone is not a Wick
  polynomial of finitely many generalized free fields) becomes `NotWickTheory`: no finite family of generalized free
  fields and no assignment of Wick polynomials to the fields reproduces all the Euclidean functions of the theory.
  This is Jaffe–Witten's "non-trivial" (the measure is not Gaussian) and a weakening: the old clause implies the new
  one (`QFTCandidate.notWickTheory_of_notWickOfFree`); every Wick theory still fails (`Controls.not_of_wick`). The old
  clause is kept in `Controls/TrivialAndFreeFail.lean` under its old name.
* **The rotation Ward identity.** Part C gains `WardRotation` as its last conjunct: the stress tensor generates the
  Lorentz transformations of every field (the orbital part follows from the translation identity; the spin part is
  the Lorentz action on field labels of Part A; for boosts a factor `i` from the continuation `t = iτ`, with `−i`
  also admitted). A strengthening: dropping it gives back the rest of Part C (`Controls.WardRotationV6.toNoRotation`).
* **One representation per group.** Part B may build the Wilson lattice in any faithful unitary representation of
  the group (a presentation `g'` isomorphic to `g` as a topological group) whose trace sees every automorphism
  (`GaugeGroup.TraceSeesAutomorphisms`: every trace-preserving continuous automorphism is inner); v5 asked for every
  faithful representation, each a separate obligation. `IsYangMills` now depends on the group only up to isomorphism
  (`Controls.Representations.isYangMillsCongr`), and the group cannot be traded for a disconnected one with the same
  Lie algebra (`notSwapSU2Pm`).
* **Effect.** The first and third changes weaken the statement, the second strengthens it: neither version implies
  the other. `Controls/V5.lean` holds a verbatim copy of the v5 definitions that changed and the exact comparisons
  (v5 with the rotation clause added implies v6, group by group, for a representation that sees every automorphism;
  at the level of the problem, given that every group has such a representation, which is argued but not
  formalized). The other controls were rebased on that copy where they compared with v5 (`ShortDistance`,
  `BeforeQ42`) or carry the new Part B (`ClosedOF`, `OrderOfLimits`).
* **Review.** Three AI studies, one per change, and an adversarial AI review of the three together, blind to the
  studies' verdicts (development repository, not published). The review confirmed the first two changes with minor
  corrections and rederived the conventions of the rotation identity independently (spatial factor `+1`, boost
  factor `i`; checked numerically on a free scalar field). It found one fatal problem in the first draft of the
  third: a representation chosen freely could be SU(3) in `3 ⊕ 3̄`, whose loop traces are blind to charge
  conjugation, so `closed` would never see the C-odd sector and the gap could be proved on the C-even sector alone.
  Fixed before adoption by the automorphism condition. Minor findings fixed: a stale name in the Lean header, a row
  of the failure table, the regularity the rotation identity asks of the label action (now in "Known gaps"), and the
  sign of the Euclidean `T_tk = −i T^{0k}` in TRANSPARENCY (open question 6; it was `+i`).
* **Build.** The v6 package passed the source scan, the build of all 16 modules, the axiom audit (only the three
  standard axioms) and `leanchecker` on a fresh GitHub Actions runner on 2026-12-10, before the files were moved into
  place (`Statement.lean` byte-identical; the control files differ only in comments).
* Four new control files: `Controls/V5.lean`, `Controls/NotWickTheory.lean`, `Controls/WardRotation.lean`,
  `Controls/Representations.lean` (README, "Controls"). Some controls of the new files are stated with their intended
  verdict and not yet proved; they are marked as such.

## First public release: 2026-12-10 (Target v5)

The Lean package `YangMillsTarget` (Lean v4.32.0, Mathlib pinned): the statement (`Statement.lean`) and the modules
it builds on (`Wightman`, `WilsonLattice`, `Ingredients`, `Continuation`), the controls (`Controls/`), the review
notes (`notes/`, with the scripts of the constants checks in `notes/scripts/`), the recheck logs (`verify-logs/`),
the kernel-term comparison tool and the recheck script (`tools/`), these documents, and a GitHub Actions workflow
that repeats the build, the axiom audit and `leanchecker` on every push. It is generated from the development
repository (README, "Layout"); a much wider snapshot of that repository made on 2026-11-15 was never made public.

* Review: a release check before publication found that two control files cited by the statement's docstrings and
  by this changelog (`Controls.ClosedOF`, `Controls.BeforeQ42`) were missing from the snapshot map, that this file
  and TRANSPARENCY lacked v5, and that a control header still said "DRAFT, NOT adopted"; all fixed before release,
  then a recheck of this snapshot.

## Target v5: the reflection pairing in `closed`, 2026-12-05 (approved by the maintainer, 2026-12-05; superseded by v6)

The completeness clause `closed` of Part B gains one hypothesis. Before, every loop polynomial `P` (with
spacing-dependent coefficients `c`) whose own correlations converge had to be a field of the theory. Now its
**reflection pairing** must converge too: the two-point function of the lattice Osterwalder–Seiler conjugate
`(P.osConj, c̄)` with `(P, c)`, in the same order of limits (`WilsonFamily.ConvergesWordIn`).

* **Why.** An adversarial AI recheck of a study of the composite fields (development repository, not published)
  found that the old clause is false in the free U(1) lattice model. The clover `F₀₁ + F₂₃` with coefficients
  `a⁻³` has convergent own correlations: the continuum two-point function vanishes, and only a lattice artifact
  (`O(a²)`) amplified by `a⁻⁶` survives. But no field of a Hilbert-space theory reproduces them. For Yang–Mills the
  old clause therefore carried an unproved dynamical claim (no field direction with vanishing own correlations) in
  addition to completeness.
* **Weakening only.** The change only weakens `closed`; every other clause is unchanged. The old Target implies
  the new one: `Controls.ClosedOF.millennium_of_current`, against a verbatim copy of the old clause. The price: a
  field direction with vanishing own correlations but nonzero norm is no longer certified complete.
* **Sub-sectors are still excluded.** For a polynomial of definite reflection parity the pairing hypothesis follows
  from the own one (`Controls.ClosedOF.pairing_of_parity`). This covers `Re tr U_□`, the C-odd `Im tr U_□` of a
  spatial plaquette, and the clover `F F̃`.
* **Controls.** `Controls/ClosedOF.lean` holds the parity guards, a mutant (`not_osConjNoBar`: the conjugate
  without conjugated coefficients is not the OS conjugate), and the phase invariance of the pairing.
* Review: an adversarial AI review, blind to the drafter's reasoning (development repository, not published):
  ADOPT WITH CHANGES; a genuine weakening, no loophole found (sub-sectors, phase mixtures, sign and phase
  alternation, θ-vacua, parity); R1–R4 fixed (one downstream proof in the development repository repaired, two
  docstring rows of the Target and one control docstring corrected). recheck of the adopted commit: PASS.

## One connected two-point function, 2026-11-29 (approved by the maintainer, 2026-11-29)

`QFTCandidate.connectedTwo Θ r` removed; the two trace clauses of Part C now use `connectedPair Θ Θ r`, the
two-field connected function already used by the stress-tensor law. The two are equal for every `Θ` and `r`
(`Controls.ShortDistance.connectedPair_self`, against the old definition kept as `connectedTwoBase`), so the set
of witnesses is the same (`Controls.BeforeQ42.millennium_iff_beforeQ42`, against verbatim copies of the old
definitions; the module name `BeforeQ42` refers to an internal step of the development, and the module holds the
statement as it stood before this edit). The kernel terms of `TraceLawNextOrder` and `StressAndInteraction` change;
`IsYangMills` and `MillenniumYangMills` refer to them by name, so their own terms do not.

* Review: equivalence proved, with a mutant that must not build; the log is `verify-logs/q36-s4-2026-11-29.md` in
  the development repository (not published).

## Header pass: 2026-11-28 (docstrings only; the statement is unchanged)

The six small inaccuracies H1–H6 in the Lean header found by the v4 pre-publication review (below, under v4) were
corrected, with the maintainer's OK on the text (TRANSPARENCY §4).

## Readability: 2026-11-28 (the statement is unchanged)

Names and modules renamed for readers; the kernel terms of every declaration are identical to the previous ones up
to the renaming.

| before | now |
|---|---|
| `QFTCandidate.euclidean` (the Euclidean functions at arbitrary points) | `QFTCandidate.schwingerAt` |
| `QFTCandidate.TraceNLOLawWith` | `QFTCandidate.TraceLawNextOrder` |
| `ShortDistance.inversionTime`, `ShortDistance.kron` | `ShortDistance.inversionAlongTime`, `ShortDistance.kronecker` |
| `Hierarchy.timePair` (upstream `ChallengeSpec.lean`) | `YangMills.timeAxisPair` |
| `Hierarchy.OPEPoint`, `OPEPoints`, `OPEComplexTimes`, `OPESpacePoints` | `Continuation.EuclideanPoint`, `EuclideanPoints`, `ComplexTimes`, `SpacePoints` |
| `Hierarchy.orderedTube`, `complexShift`, `imaginaryTimes`, `spatialPoints`, `tensorTest` | `Continuation.orderedTube`, … (same short names) |

| module before | module now |
|---|---|
| `Theory` | `Wightman` |
| `Lattice` | `WilsonLattice` |
| `Challenge` | removed; the ten definitions used are in the new `Continuation` (bodies unchanged) |
| `Controls/Negative` | `Controls/TrivialAndFreeFail` |
| `Controls/ConnectedGroupsSpec` + `Controls/ConnectedGroups` | `Controls/ConnectedGroups` (statements first, then proofs) |

* `Ingredients` now imports only `WilsonLattice`.
* README: a "Conventions" paragraph (`GaugeGroup.n`, `GaugeGroup.image`, the numbering W0–W3).
* Review: `verify-logs/q42-readability-2026-11-28.md`: kernel terms compared (lean4export dumps); mutants of the
  comparison detected; recheck PASS.

## Release polish: 2026-11-28 (the statement is unchanged)

Names in `Statement.lean` and the controls renamed for readers, and two things that were not part of the Target
removed from the release. The kernel terms of every declaration kept are identical to the previous ones up to the
renaming.

| before | now |
|---|---|
| `YangMills.Candidate` (the witness structure) | `YangMills.QFTCandidate` |
| `Candidate.S` (its Euclidean functions) | `QFTCandidate.euclidean` |
| `YangMills.LatticeOrigin` | `YangMills.WilsonLatticeOrigin` |
| `LatticeOrigin.alone`, `aloneV`, `extendV` | `WilsonLatticeOrigin.single`, `singleVol`, `extendedVol` |

* Removed from `Controls/ShortDistance.lean`: the drafted third short-distance law (the collinear three-point
  function of the stress-tensor trace) and its mutant, which were in a section marked as not part of the Target.
* Removed: the modules `Controls/Support/NoConstant` and `Controls/Support/NoBlindTrace` (controls on the upstream
  OpenAI statement: `Hierarchy.TraceVariance`, `constant_blocked`, `factorized_blocked`, `no_blind_trace` and their
  lemmas). The three declarations the order-of-limits controls use (`all_sep`, `timePair_separated`, `bumpTest`)
  moved, unchanged, to `Controls/Support/ConstantLimit`, with the three lemmas about `bumpTest`.
* `Theory.lean`, `Lattice.lean`, `Challenge.lean` (OpenAI's files) are not edited.
* Review: `verify-logs/q39-release-polish-2026-11-28.md`: kernel terms compared (lean4export dumps); recheck PASS.

## Names: 2026-11-27 (the statement is unchanged)

Namespaces, modules and a few declarations renamed so that they read without the development repository's history;
docstrings rewritten for readers outside the project (every caveat kept). The kernel terms of every declaration
of the package are identical to the previous ones up to the renaming. Merged as 6851cea.

| before | now |
|---|---|
| `YangMills.Clean.{Candidate, LatticeOrigin, IsYangMills, MillenniumYangMills}` | `YangMills.{…}` (`Candidate`, `LatticeOrigin` renamed again in the release polish, above) |
| `YangMills.Clean.{not_of_connected_zero, not_of_wick, finrank_pos_of_isSimple}` | `YangMills.Controls.{…}` |
| `YangMills.Audit.*` (support lemmas) | `YangMills.Controls.*` |
| `YangMills.O2.*` | `YangMills.Controls.OrderOfLimits.*` |
| `YangMills.O2.orders_differ'` | `YangMills.Controls.OrderOfLimits.orders_differ_converse` |
| `YangMills.Targets.TargetV2Controls.*` | `YangMills.Controls.ConnectedGroups.*` |
| `V2NonVacuous`, `v2NonVacuous` | `HypothesesSatisfiable`, `hypothesesSatisfiable` |
| `V2Restricts`, `v2Restricts` | `ConnectednessRestricts`, `connectednessRestricts` |
| `YangMills.PMix.IsSU` | `YangMills.Controls.ConnectedGroups.IsSU` (same definition, now beside the controls that use it) |
| modules `Rungs1to4`, `Rungs4to11` | `Ingredients` (only the definitions the statement uses); `Hierarchy.TraceVariance` moved to `Controls/Support/NoConstant` (removed in the release polish, above) |
| modules `OtherTargets/*` | removed (they were included only for `IsSU`) |

* Review: `verify-logs/q27-clean-names-2026-11-27.md`: kernel terms of every declaration compared with the old names
  (lean4export dumps; the tool is in `tools/`); v4 repeated under the new names and rechecked.

## Target v4: 2026-11-27 (approved by the maintainer; merged as 71d4bd1)

* Part C gains two short-distance laws of the same Ward-normalized stress tensor:
  * the stress-tensor two-point law: `r⁸ ⟨T_ij T_kl⟩_c → (4 dim g/π⁴) I_{ij,kl}(e_t)` as `r → 0` (the value of
    `dim g` free gluons; no logarithm, since the stress tensor is not renormalized);
  * the next-to-leading trace law: `(L / log L)(r⁸ L² ⟨ΘΘ⟩_c − A) → −(102/121) A`, `L = log(1/r)`,
    `A = 3 dim g/π⁴`, `102/121 = b₁/b₀²`.
* The general operator product expansion is still not stated (no form found that is both true for Yang–Mills and
  excludes fake theories); see TRANSPARENCY §3.
* Effect: only new conjuncts, so v4 implies v3 (proved in the controls); no theory is newly admitted.
* Checks: constants derived independently by two AI agents (symbolic Wick contractions, mode sums, a published
  perturbative result, a numerical RG flow); controls (wrong amplitudes and coefficients are incompatible; a theory
  with vanishing two-point functions fails); recheck.
* Study: `notes/study-ope-clauses-2026-11-27.md`: which short-distance laws can be stated exactly and exclude fake
  theories; the two laws qualified, a general OPE clause did not.
* Review: `notes/review-ope-laws-adversarial-2026-11-27.md`: no fatal problem; constants `4 dim g/π⁴`,
  `I_{ij,kl}(e_t)`, `102/121` recomputed; five points P1–P5, of which P2 and P3 were proved results of the development
  repository that the v4 diff broke, repaired before the merge. Log: `verify-logs/q29-ope-laws-2026-11-27.md`.
* Snapshot recheck: `verify-logs/q31-target-snapshot-v4-2026-11-27.md` (after the renaming, "Names" above): round 1
  passed the build, the axiom audit and `leanchecker` but failed the strict source scan on the English word "admit"
  in a docstring (not the tactic); docstring reworded; round 2 (commit 887601f) PASS.
* Reference check: `notes/check-references-2026-11-27.md`: the bibliographic data of every citation checked against
  Crossref, INSPIRE, arXiv or the publisher; five corrections (e.g. Jamin's journal reference); equation
  attributions checked against text extractions for Jamin, Zoller–Chetyrkin and Laine et al.
* Pre-publication review of v4 as a whole: `notes/review-target-v4-prepublication-2026-11-27.md`: no fatal problem;
  the README (Part C) and TRANSPARENCY were not yet at v4 (brought to v4); no positive control in the release (now
  stated); reducible representations (G1, an open question in TRANSPARENCY §3); six small docstring inaccuracies of
  the Lean header (H1–H6, fixed in the header pass of 2026-11-28).

## Target v3: 2026-11-27 (approved by the maintainer; merged as 128757e)

**Part B accepts either order of limits**, one order for every clause.

* `YangMillsTarget/Lattice.lean` (now `WilsonLattice.lean`): new `WilsonFamily.ConvergesVolumeFirst` (at each
  spacing, the limit over every volume; then the mesh limit along every spacing), `LimitOrder` (`torusFirst`,
  `volumeFirst`) and `WilsonFamily.ConvergesIn o`. These are additions to the OpenAI file; nothing in it was changed.
* `YangMillsTarget/Statement.lean`: `LatticeOrigin.ValidIn o` (now `WilsonLatticeOrigin.ValidIn`) (the old `Valid`,
  with `ConvergesIn o` in `converges` and in all three convergences of `closed`), `Valid := ∃ o, ValidIn o`. Header
  and docstrings updated (review items R1 and R3: docstrings only).
* Why: Jaffe–Witten fix no order; the old torus-first order demanded a continuum limit on every fixed torus,
  including tori small in physical units (2026-11-24 review, F4). Design note:
  `notes/case-order-of-limits-2026-11-27.md`.
* Effect: a disjunction, so no theory that passed v2 fails v3 (`valid_of_torusOnly`, `millennium_of_torusOnly`).
* Controls: `Controls/OrderOfLimits.lean` (50 theorems; build log `verify-logs/q25-o2-build-2026-11-27.md`).
* Review: `notes/review-o2-adversarial-2026-11-27.md`: no fatal problem; R1 (MEDIUM, docstring inconsistencies) and
  R3 (LOW) fixed in the docstrings; R2 (LOW: a polynomial converging only in the order not chosen escapes `closed`;
  none known) stated in the header; four recommended controls added. Proving them showed that one claim of the
  review was false ("changing the coefficients at finitely many spacings preserves convergence" holds torus first
  but fails volume first, counterexample `convergesVF_congr_needs_limit`); the true statement with a proviso and
  the counterexample are both controls. recheck PASS: `verify-logs/q25-o2-recheck-2026-11-27.md`; snapshot recheck
  of v3: `verify-logs/q26-target-snapshot-2026-11-27.md`.

## Target v2: 2026-11-24 (approved by the maintainer)

**Connected groups only.**

* `MillenniumYangMills` gains the hypothesis `ConnectedSpace g.image` (connected compact groups with simple Lie
  algebra, as in Jaffe–Witten's "compact simple gauge group").
* Header refreshed: scope (the Wilson route as a sufficient definition), group class, history, compile record.
* `NotWickOfFree` kept by the maintainer's decision, to be put to an outside expert.
* Controls: `Controls/ConnectedGroups.lean` (SU(2) connected; non-vacuous; `{det = ±1} ⊂ U(2)` excluded).
  Landed as 6589817, controls 2f288a2.
* Review: `notes/review-IsYangMills-prepublication-2026-11-24.md`: no cheap witness; `A = 3 dim g/π⁴` and `51/121`
  re-derived; M3 not exploitable (F0); **F1 (HIGH for publication):** the group class was wider than Jaffe–Witten
  (disconnected images such as O(2n)), fixed by this version; F2 `NotWickOfFree` redundant and possibly unprovable
  in practice (kept); F4 the torus-first order a burden beyond Jaffe–Witten (answered by v3); F5 `closed` asks for a
  full classification of composites (documented); **the controls had never been run through `leanchecker`**
  (recheck then run: `verify-logs/isym-connected.log`, controls `verify-logs/v2-controls.log`); stale header
  (refreshed).

## Target v1: 2026-11-15 (approved by the maintainer)

The first version given a version name (c935826).

* `closed` asks about each loop polynomial alone (its own correlations), so a sign-alternating C-odd field can no
  longer void it; `coeffVolume` removed (it was proved vacuous); the prover's choice of one spacing sequence
  documented.
* Review: `notes/partB-relaxation-review-2026-11-14.md` (of the relaxed Part B): **`coeffVolume` was vacuous**
  (proved in a Lean scratch file); **`closed` could be voided by a sign-alternating C-odd field**, dropping the C-odd
  sector (serious for SU(n), n ≥ 3; the flaw was already in the 2026-11-13 form); bounded ratios still allow
  arithmetic or log-phase selection of spacings (documented weakening).

### Before v1 (2026-11-13 to 2026-11-14)

* 2026-11-13: first draft (a7a5203), uncompiled, "for human review".
  Review: `notes/isym-attack-2026-11-13.md`: no fatal problem, no cheap witness; **S1 (serious):** the prover could
  choose a sub-sector of fields and prove the gap only there (fixed by the completeness clause `closed`); S2 (Part B
  is a construction route) and S3 (exact constants, no slack) documented in the header; twelve minor points M1–M12
  (M1 every lattice spacing now required; M2 integrability of the boundary integrand added; M6 a wrong failure-table
  row corrected; M7 led to v2; M3 left, shown not exploitable on 2026-11-24).
* 2026-11-13: constants check `notes/constants-check-2026-11-13.md` (scripts `notes/scripts/ff.py`, `cas.py`): the
  constants `3 dim g/π⁴`, `11 C_A/(24π²)`, `51/121` correct; one unsure point (improvement terms of the stress
  tensor) argued harmless.
* 2026-11-13: comparison with Xi Yin's OSReconstruction and M. R. Douglas's `lgt`
  (`notes/comparison-os-lgt-2026-11-13.md`): the trace should be Hermitian and a Lorentz scalar (clause added).
* 2026-11-13: first compile on Lean 4.32.0 and the negative controls `not_of_connected_zero`, `not_of_wick`
  (`Controls/Negative.lean`, now `Controls/TrivialAndFreeFail.lean`).
* 2026-11-14: Part A strengthened (joint continuity and polynomial bounds of the continuation), because the bridge
  to OSReconstruction (development repository, not published) needed more than slice-wise analyticity.
* 2026-11-14: Part B relaxed (approved by the maintainer): spacings along one sequence with bounded ratios,
  volume-dependent couplings and coefficients (`betaVolume`, `coeffVolume`), after an audit (not published) of the
  Yang–Mills group's assessment of the OpenAI construction found that a valid block-RG construction would fail Part B
  for reasons that are not physics.
