# Changelog of the Target

Dates are 2026. Commit hashes refer to the working repository (not published); they also appear in the Lean header
and the logs. Each change of the statement was approved by the maintainer with the diff shown; the reviews are
summarized in [TRANSPARENCY.md](TRANSPARENCY.md) §2.

## Target v5: the reflection pairing in `closed`, 2026-12-05 (approved by the maintainer, 2026-12-05; current)

The completeness clause `closed` of Part B gains one hypothesis. Before, every loop polynomial `P` (with
spacing-dependent coefficients `c`) whose own correlations converge had to be a field of the theory. Now its
**reflection pairing** must converge too: the two-point function of the lattice Osterwalder–Seiler conjugate
`(P.osConj, c̄)` with `(P, c)`, in the same order of limits (`WilsonFamily.ConvergesWordIn`).

* **Why.** An AI review found that the old clause is false in the free U(1) lattice model. The clover `F₀₁ + F₂₃`
  with coefficients `a⁻³` has convergent own correlations: the continuum two-point function vanishes, and only a
  lattice artifact amplified by `a⁻⁶` survives. But no field of a Hilbert-space theory reproduces them. For
  Yang–Mills the old clause therefore carried an unproved dynamical claim (no field direction with vanishing own
  correlations) in addition to completeness.
* **Weakening only.** The change only weakens `closed`; every other clause is unchanged. The old Target implies
  the new one: `Controls.ClosedOF.millennium_of_current`, against a verbatim copy of the old clause.
* **Sub-sectors are still excluded.** For a polynomial of definite reflection parity the pairing hypothesis follows
  from the own one (`Controls.ClosedOF.pairing_of_parity`). This covers `Re tr U_□`, the C-odd `Im tr U_□` of a
  spatial plaquette, and the clover `F F̃`.
* **Controls.** `Controls/ClosedOF.lean` holds the parity guards, a mutant (`not_osConjNoBar`: the conjugate
  without conjugated coefficients is not the OS conjugate), and the phase invariance of the pairing.
* **Review and Recheck.** An adversarial AI review answered ADOPT WITH CHANGES (R1–R4: one downstream proof in the
  working repository repaired, three docstrings corrected). The Recheck of the adopted commit passed: fresh build,
  standard axioms, `leanchecker`.

## Header pass: 2026-11-28 (docstrings only; the statement is unchanged)

The six small inaccuracies H1–H6 in the Lean header found by the pre-publication review (TRANSPARENCY §6) were
corrected, with the maintainer's OK on the text.

## one connected two-point function, 2026-11-29 (approved by the maintainer, 2026-11-29)

`QFTCandidate.connectedTwo Θ r` removed; the two trace clauses of Part C now use `connectedPair Θ Θ r`, the
two-field connected function already used by the stress-tensor law. The two are equal for every `Θ` and `r`
(`Controls.ShortDistance.connectedPair_self`, against the old definition kept as `connectedTwoBase`), so the set
of witnesses is the same (`Controls.BeforeQ42.millennium_iff_beforeQ42`, against verbatim copies of the old
definitions). The kernel terms of `TraceLawNextOrder` and `StressAndInteraction` change; `IsYangMills` and
`MillenniumYangMills` refer to them by name, so their own terms do not (comparison in
`verify-logs/q36-s4-2026-11-29.md`).

## readability, 2026-11-28 (the statement is unchanged)

Names and modules renamed for readers; the kernel terms of every declaration are identical to the previous ones up
to the renaming (lean4export dumps compared, `verify-logs/q42-readability-2026-11-28.md`).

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

## Release polish: 2026-11-28 (the statement is unchanged)

Names in `Statement.lean` and the controls renamed for readers, and two things that were not part of the Target
removed from the release. The kernel terms of every declaration kept are identical to the previous ones up to the
renaming (lean4export dumps compared, `verify-logs/q39-release-polish-2026-11-28.md`).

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

## Target v4: 2026-11-27

* Part C gains two short-distance laws of the same Ward-normalized stress tensor:
  * the stress-tensor two-point law: `r⁸ ⟨T_ij T_kl⟩_c → (4 dim g/π⁴) I_{ij,kl}(e_t)` as `r → 0` (the value of
    `dim g` free gluons; no logarithm, since the stress tensor is not renormalized);
  * the next-to-leading trace law: `(L / log L)(r⁸ L² ⟨ΘΘ⟩_c − A) → −(102/121) A`, `L = log(1/r)`,
    `A = 3 dim g/π⁴`, `102/121 = b₁/b₀²`.
* The general operator product expansion is still not stated (no form found that is both true for Yang–Mills and
  excludes fake theories); see TRANSPARENCY.
* Merged as 71d4bd1 (the maintainer's OK, 2026-11-27); the study is `notes/study-ope-clauses-2026-11-27.md`, the
  adversarial review `notes/review-ope-laws-adversarial-2026-11-27.md`, the log `verify-logs/q29-ope-laws-2026-11-27.md`.
  The package was then renamed (merge 6851cea; see "Names" below) and the snapshot rechecked
  (`verify-logs/q31-target-snapshot-v4-2026-11-27.md`: round 1 failed the strict source scan on a word in a
  docstring, round 2 passed).
* Effect: only new conjuncts, so v4 implies v3 (proved in the controls); no theory is newly admitted.
* Checks: constants derived independently by two AI agents (symbolic Wick contractions, mode sums, a published
  perturbative result, a numerical RG flow); adversarial review (AI) found no fatal problem; controls (wrong
  amplitudes and coefficients are incompatible; a theory with vanishing two-point functions fails); Recheck.

## Target v3: 2026-11-27

**Part B accepts either order of limits**, one order for every clause.

* `YangMillsTarget/Lattice.lean`: new `WilsonFamily.ConvergesVolumeFirst` (at each spacing, the limit over every
  volume; then the mesh limit along every spacing), `LimitOrder` (`torusFirst`, `volumeFirst`) and
  `WilsonFamily.ConvergesIn o`. These are additions to the OpenAI file; nothing in it was changed.
* `YangMillsTarget/Statement.lean`: `LatticeOrigin.ValidIn o` (now `WilsonLatticeOrigin.ValidIn`) (the old `Valid`, with `ConvergesIn o` in `converges`
  and in all three convergences of `closed`), `Valid := ∃ o, ValidIn o`. Header and docstrings updated (review
  items R1 and R3: docstrings only).
* Why: Jaffe–Witten fix no order; the old torus-first order demanded a continuum limit on every fixed torus,
  including tori small in physical units (2026-11-24 review, F4).
* Effect: a disjunction, so no theory that passed v2 fails v3 (`valid_of_torusOnly`, `millennium_of_torusOnly`).
* Controls: `Controls/OrderOfLimits.lean` (50 theorems). Adversarial review: no fatal problem
  (`notes/review-o2-adversarial-2026-11-27.md`). Recheck PASS (`verify-logs/q25-o2-recheck-2026-11-27.md`).
  Merged as 128757e.

## Target v2: 2026-11-24

**Connected groups only.**

* `MillenniumYangMills` gains the hypothesis `ConnectedSpace g.image` (connected compact groups with simple Lie
  algebra, as in Jaffe–Witten's "compact simple gauge group").
* Header refreshed: scope (the Wilson route as a sufficient definition), group class, history, compile record.
* `NotWickOfFree` kept, to be put to an outside expert.
* Why: the 2026-11-24 pre-publication review (F1) found that v1 included disconnected images such as O(2n), which
  is wider than Jaffe–Witten and was not documented.
* Controls: `Controls/ConnectedGroups.lean` (SU(2) connected; non-vacuous; `{det = ±1} ⊂ U(2)` excluded).
  Recheck passed (`verify-logs/isym-connected.log`, `verify-logs/v2-controls.log`). Landed as 6589817, controls
  2f288a2.

## Target v1: 2026-11-15

The first version given a version name (c935826).

* `closed` asks about each loop polynomial alone (its own correlations), so a sign-alternating C-odd field can no
  longer void it; `coeffVolume` removed (it was proved vacuous); the prover's choice of one spacing sequence
  documented.
* Why: the adversarial review of the relaxed Part B (`notes/partB-relaxation-review-2026-11-14.md`).

### Before v1 (2026-11-13 to 2026-11-14)

* 2026-11-13: first draft (a7a5203); after the adversarial review (`notes/isym-attack-2026-11-13.md`) the
  completeness clause `closed` (fixes S1) and every lattice spacing; Hermitian, Lorentz-scalar trace and an
  integrable boundary integrand; first compile on Lean 4.32.0 and the negative controls
  (`Controls/Negative.lean`). Constants checked (`notes/constants-check-2026-11-13.md`).
* 2026-11-14: Part A strengthened (joint continuity and polynomial bounds of the continuation); Part B relaxed
  (spacings along one sequence with bounded ratios, volume-dependent couplings and coefficients).

## Names (2026-11-27; the statement is unchanged)

Namespaces, modules and a few declarations renamed so that they read without the working repository's history;
docstrings rewritten for readers outside the project (every caveat kept). The kernel terms of every declaration
of the package are identical to the previous ones up to the renaming (lean4export dumps compared,
`verify-logs/q27-clean-names-2026-11-27.md`).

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

## This snapshot: 2026-11-27

Repackaged as the Lake package `YangMillsTarget` (modules renamed, text unchanged; README "Layout"), with the
review notes, recheck logs, TRANSPARENCY, CREDITS and this changelog. It replaces an earlier, much wider snapshot of
the working repository (2026-11-15), which was never made public.
