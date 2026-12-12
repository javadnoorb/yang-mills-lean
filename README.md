# YangMillsTarget: a Lean statement of the Yang–Mills existence and mass gap problem

[![check](https://github.com/javadnoorb/yang-mills-lean/actions/workflows/check.yml/badge.svg)](https://github.com/javadnoorb/yang-mills-lean/actions/workflows/check.yml)
(build, no `sorry`, standard axioms only, `leanchecker`, on every push)

> **Status (read this first).**
>
> * **Nothing here is a proof of the mass gap, or progress towards one.** This repository contains a *statement*
>   of the problem, not a solution.
> * **Drafted by AI.** The statement and all Lean code were drafted by AI agents (Claude Code, running Anthropic's
>   Claude models) under the maintainer's direction. This is an independent project.
> * **Reviewed only by AI.** The statement went through several adversarial reviews, **all of them by AI agents**.
>   Every review, including the ones that found errors, is published here (`notes/`, summarized in
>   [TRANSPARENCY.md](TRANSPARENCY.md)).
> * **No full human review, no outside expert.** The maintainer approved each change to the statement with the diff
>   shown, but **a full human line-by-line review has not been done**, and **no outside expert has reviewed it**.
> * **What the machine checks.** The Lean kernel checks the proofs of the controls (sanity theorems about the
>   statement). It cannot check that the statement means what its documentation says.
> * **Also here: proofs of classical lattice results** (the `Lattice/` folder, added 2026-12-10). They are
>   machine-checked proofs of known strong-coupling theorems about Wilson lattice gauge theory at a *fixed* lattice
>   spacing and *small* β (Osterwalder–Seiler 1978). They say nothing about the continuum limit, so they are not a
>   proof, or a part of a proof, of the problem stated here. See
>   [Proved: strong-coupling lattice gauge theory](#proved-strong-coupling-lattice-gauge-theory).

## What this is

The Clay Mathematics Institute's Yang–Mills problem, posed by Jaffe and Witten, asks for a proof that for every
compact simple gauge group, quantum Yang–Mills theory exists on four-dimensional space-time (in the sense of
rigorous quantum field theory) and has a mass gap: its lightest particle has strictly positive mass. This repository
is an attempt to write that question down precisely as a single Lean 4 definition, together with machine-checked
sanity controls that test whether parts of the definition mean what they should. It contains no proof of the
problem, nor any part of one. Separately, it contains machine-checked proofs of classical results on lattice gauge
theory at strong coupling (below); those are results about the lattice model, not about the problem.

The whole problem, as one Lean definition
([`Statement.lean`](YangMillsTarget/Statement.lean#L595); the predicate
[`IsYangMills`](YangMillsTarget/Statement.lean#L585) is where the content is):

```lean
def MillenniumYangMills : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMills g T ∧ T.MassGap
```

Technically: one Lean 4 definition, `YangMills.MillenniumYangMills` (in `YangMillsTarget/Statement.lean`, called
"the Target" in these documents), states that for every compact simple gauge group a quantum Yang–Mills theory
exists on ℝ⁴ and has a mass gap. The hard part is saying what "is Yang–Mills" means; that is the predicate
`IsYangMills g T`, in three parts:

* **A.** `T` is a Wightman quantum field theory, read through its Euclidean (Schwinger) functions and their
  analytic continuation, with a unique vacuum.
* **B.** Its Euclidean functions are the continuum limit of Wilson lattice gauge theory for the group `g`
  (two-loop running coupling, fields realized by fixed-stencil Wilson-loop polynomials, the field content complete),
  in one of two iterated orders of limits (torus first, or infinite volume first), the same order for every clause.
  The lattice is built in a faithful unitary representation of the group chosen by the construction, one whose
  trace sees every automorphism of the group.
* **C.** A symmetric stress tensor that generates translations and Lorentz transformations of the fields (the
  translation and rotation Ward identities, which also fix its normalization); its trace is Hermitian, a Lorentz
  scalar, and obeys the asymptotic-freedom law to next-to-leading order; the full stress-tensor two-point function
  has the free-gluon short-distance law; and the theory is not a Wick theory of finitely many generalized free
  fields.

Part B, not Part C, is what identifies Yang–Mills: free Maxwell fields meet the stress-tensor law, and Part C sees
the gauge group only through `dim g`.


The definition is **not equivalent** to Jaffe–Witten's text. It is a *sufficient*, Wilson-lattice route: a
construction by another route (another lattice action, other boundary conditions, a diagonal limit) would need a
universality theorem before it counts. It is stronger than Jaffe–Witten in some places (above all, the Wilson route) and weaker in two: no general
operator product expansion is required (only two short-distance laws, for the stress tensor's two-point function and
for its trace to next-to-leading order, plus the two-loop running of the bare coupling), and the stress tensor
itself is not required to transform as a tensor (only its trace is required to be a scalar; it must still generate
the translations and Lorentz transformations of the fields). The full list, and a requirement-by-requirement comparison table with
Jaffe–Witten for the current version (Target v6), are in [TRANSPARENCY.md](TRANSPARENCY.md) §3.

This is **Target v6** (2026-12-10): three changes to Target v5. The non-triviality clause is about the whole theory
(no finite family of generalized free fields reproduces all its Euclidean functions through Wick polynomials) instead
of the stress-tensor trace alone; Part C adds the rotation Ward identity; and Part B may build the lattice in any
faithful representation of the group whose trace sees every automorphism (one obligation per group, as in
Jaffe–Witten), instead of in every faithful representation. The first and third weaken the statement, the second
strengthens it, so neither version implies the other. Version history: [CHANGELOG.md](CHANGELOG.md).

## Controls (what is proved)

The controls are machine-checked theorems *about* the statement, showing that some clauses mean what they say.
They are consistency checks, not deep results.

**All controls are negative or mutant controls, or consistency checks between clauses. This release contains no
positive control: nothing in it shows that Parts A, B and C can be satisfied together.**

In brief, the controls show:

* the trivial theory and Wick theories of finitely many free fields fail `IsYangMills` (`TrivialAndFreeFail`);
* every theory whose connected two-point functions are, near `0`, finite sums of powers (free massless gluons, any
  conformal field theory, a generalized free field of definite dimension) fails `IsYangMills`: the trace law's
  `r⁸ log²(1/r)` cannot be matched by powers alone (C3 and C4 of `NotWickTheory`, proved in `ControlProofs/Pasym.lean`,
  added 2026-12-12);
* the two orders of limits are genuinely different, subsequence mutants fail, and gauge-blind insertions fail Part B
  (`OrderOfLimits`);
* wrong constants in the short-distance laws are rejected (`ShortDistance`);
* the restriction to connected groups is satisfiable and excludes something (`ConnectedGroups`);
* each change of the statement relates to the previous text as claimed: against a frozen copy of v5 (`V5`), the
  new non-triviality clause is weaker than the old one, the rotation Ward identity is the only new requirement, and
  v5 with the rotation identity added implies v6, group by group, given a representation that sees every
  automorphism (`V5`, `NotWickTheory`, `WardRotation`); the representation choice cannot trade the group for a
  disconnected one with the same Lie algebra, a trace blind to an outer automorphism violates the new condition, and
  `IsYangMills` depends on the group only up to isomorphism (`Representations`); the `closed` of v4 implies the
  current one (`ClosedOF`), v5 implies the text before v4 (`ShortDistance`), the torus-first-only text implies the
  current Part B (`OrderOfLimits`), and a 2026-11-29 simplification changed nothing (`BeforeQ42`).

The details, module by module (all modules are under `YangMillsTarget/Controls/`, except the proofs in `ControlProofs/` below):

| Module (namespace) | Content |
|---|---|
| `TrivialAndFreeFail.lean` (`YangMills.Controls`) | `not_of_connected_zero`: a theory with vanishing connected two-point functions (the trivial theory, gauge-blind constant insertions) fails `IsYangMills`; `not_of_wick`: a Wick theory of finitely many generalized free fields fails it; the v5 clause `NotWickOfFree` (the trace alone) is kept here, with `notWickTheory_of_notWickOfFree` (the v5 clause implies the v6 clause) |
| `OrderOfLimits.lean` (`YangMills.Controls.OrderOfLimits`) | Target v3: the old (torus-first only) statement implies the new one; subsequence mutants fail; the two orders of limits really differ (`orders_differ`, `orders_differ_converse`); gauge-blind insertions fail Part B in both orders; finite-spacing changes and the volume-first proviso (with a counterexample showing it is needed) |
| `ShortDistance.lean` (`YangMills.Controls.ShortDistance`) | Target v4: values of the stress-tensor structure `I_{ij,kl}(e_t)` and its zero trace; wrong amplitudes (`2 dim g/π⁴`, the `2⁸` slip) and wrong next-to-leading coefficients (`+102/121`, `−51/121`, `0`) are incompatible with the laws; a theory with vanishing connected two-point functions fails; v4 (here as the frozen v5) implies the previous version (`isYangMillsV5_toBase`) |
| `ConnectedGroups.lean` (`YangMills.Controls.ConnectedGroups`; statements first, then proofs) | Target v2: SU(2) is connected (`su2Connected`); some simple group satisfies both hypotheses (`hypothesesSatisfiable`: non-vacuity); `{u ∈ U(2) : det u = ±1}` is simple and not connected, so the connectedness hypothesis excludes something (`connectednessRestricts`) |
| `ClosedOF.lean` (`YangMills.Controls.ClosedOF`) | Target v5: the v4 `closed` implies the current one (`millennium_of_current`, against a verbatim copy of the old `closed`, everything else as now); `osConj` is the lattice Osterwalder–Seiler conjugate (`eval_osConj`); for a polynomial of definite reflection parity the new hypothesis follows from the old one (`pairing_of_parity`; spatial plaquettes `Re tr U_□`, `Im tr U_□`: `pairing_spatialPlaq`); the pairing ignores unimodular phases of the coefficients (`pairing_phase_invariant`); mutant `not_osConjNoBar` |
| `BeforeQ42.lean` (`YangMills.Controls.BeforeQ42`) | the 2026-11-29 edit (one connected two-point function) left the statement's meaning unchanged: `millennium_iff_beforeQ42`, the frozen v5 against verbatim copies of the old definitions. (The module name refers to an internal step of the development; the module holds the statement as it stood before the 2026-11-29 edit.) |
| `V5.lean` (`YangMills.Controls.V5`) | Target v6: a verbatim copy of the v5 definitions that changed, and the exact comparisons: v5 Part C implies Part C with the v6 non-triviality clause and without the rotation clause (`stressAndInteractionNoRotation_of_v5`); v6 Part C implies the same (`stressAndInteraction_toNoRotation`: the rotation clause is the only new requirement); v5 with the rotation clause implies v6 for a representation that sees every automorphism (`isYangMills_of_v5Rot`) and, at the level of the problem, given that every group has such a representation (stated, not proved), `millennium_of_v5Rot`; Part C depends on the group only through `dim g` (`stressAndInteraction_congr`) |
| `NotWickTheory.lean` (`YangMills.Controls.NotWickV6`) | Target v6, non-triviality: the v5 clause implies the v6 one; every Wick theory still fails (`notOfWickV6`); without the `log²` the trace law would admit the power `r⁻⁸` (`not_mutantNoLog`); further controls stated with their intended verdicts: C3 `TraceLawExcludesPowerLaws` and C4 `NotOfPowerLaw` (power laws are excluded) are proved in `ControlProofs/Pasym.lean` (below; this file's header still says "stated only", since the Target's files are kept as approved); not proved: constants are excluded, the joint clause is strictly weaker, the trace laws alone do not exclude a Wick trace |
| `WardRotation.lean` (`YangMills.Controls.WardRotationV6`) | Target v6, rotation Ward identity: dropping it weakens Part C (`toNoRotation`); stated, not proved: the mutant without the spin term, the sign symmetry, and non-vacuity of the quantifier over Lorentz motions |
| `Representations.lean` (`YangMills.Controls.Representations`) | Target v6, choice of representation: a trace-preserving automorphism that is not inner violates the condition (`notTraceSees_of_outer`); SU(2) is not isomorphic to the disconnected `{u ∈ U(2) : det u = ±1}`, which has the same Lie algebra (`notSwapSU2Pm`); `IsYangMills` depends on the group only up to isomorphism (`isYangMillsCongr`); stated, not proved: SU(2) satisfies the condition, and the freedom of choice is real |
| `Support/ConstantLimit.lean` | lemmas used by the order-of-limits controls: constant insertions, separated configurations (`all_sep`, `timePair_separated`) and a bump test function (`bumpTest`) |

Proofs of controls that the Target's files state without proof are in the Lake library `ControlProofs` (folder
`ControlProofs/`, outside the Target's library, so that the Target's files stay as approved):

| Module (namespace) | Content |
|---|---|
| `ControlProofs/Pasym.lean` (`YangMills.Targets.LemmaG`) | `traceLawExcludesPowerLaws_proof : TraceLawExcludesPowerLaws` (C3) and `notOfPowerLaw_proof : NotOfPowerLaw` (C4), both from Lemma P_asym (`pasym : PasymStatement`): a finite expansion `Σ cᵢ rⁿⁱ logˡⁱ(1/r)` (real `nᵢ`, `ℓᵢ ≥ 0`) plus a remainder `O(r^N log^L(1/r))` with `N > −8` never has `r⁸ log²(1/r) f(r) → A ≠ 0` as `r → 0⁺`. (The namespace is that of the development repository's file the proofs were first written in.) |

"Proved" here means: compiled from a fresh clone with no `sorry`, `#print axioms` showing only `propext`,
`Classical.choice`, `Quot.sound`, and replayed by `leanchecker`. For this release (Target v6) the Lean files passed
that check on a fresh GitHub Actions runner on 2026-12-10, before they were moved into place (`Statement.lean`
byte-identical; the control files differ only in comments), and this repository's GitHub Actions workflow repeats
the build, the axiom audit and `leanchecker` on every push (see the Actions tab); earlier rechecks are in
`verify-logs/`.

## Proved: strong-coupling lattice gauge theory

The `Lattice/` folder (Lake library `Lattice`) holds machine-checked proofs of the classical strong-coupling
theorems of Wilson's lattice gauge theory (K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann.
Phys. 110 (1978) 440; E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical
Mechanics*, Lecture Notes in Physics 159, Springer, 1982). These are known results, proved in the late 1970s; what is new here is only that a computer has checked a proof of them, line by line, from the axioms of Lean and
Mathlib.

**The setting.** Space-time is replaced by a four-dimensional periodic grid of side `l` (the torus `(ℤ/l)⁴`, at a
fixed lattice spacing). A gauge field puts a matrix of the gauge group on every link of the grid; the gauge group is
any closed subgroup of the unitary group `U(N)` (SU(2), SU(3), U(1), ...). The Wilson action adds
`1 − Re tr(U_p)/N` over all plaquettes `p` (the unit squares; `U_p` is the product of the four link matrices around
`p`), and the probability law of the field is `exp(−β · action)` times the product of the Haar measure over the links,
normalized. `β` is the inverse coupling: **small β is strong coupling**. The Wilson law and the lattice are those of
`YangMillsTarget/WilsonLattice.lean`, the same definitions the Target uses in Part B.

**What is proved.** In every statement the constants are explicit (if crude) numbers that do not depend on the
lattice size `l`; most do not depend on the gauge group either.

| Result (file: theorem) | What it says |
|---|---|
| **Area law** (`LatticeAreaLaw.lean`: `strongCouplingAreaLaw`, `uniformAreaLaw`) | For a gauge group whose centre acts nontrivially (it contains a scalar matrix `ω·1`, `ω ≠ 1`, as SU(N) and U(N) do), there are `β₀, c, K > 0` such that for `0 ≤ β ≤ β₀`, every lattice size and every `R × S` rectangular Wilson loop with `2R, 2S ≤ l`: \|⟨tr W(R × S)⟩\| ≤ `K (cβ)^(R·S)`. For `cβ < 1` this is decay exponential in the **area** `R·S` of the loop (confinement, in Wilson's sense, at strong coupling). The uniform version takes `β₀, c, K` independent of the group (bound `N·K (cβ)^(R·S)`). |
| **Exponential clustering** (`LatticeGap.lean`: `strongCouplingClustering`) | There are universal `β₀, c, K > 0` such that for every gauge group, every probability measure on it as single-link measure, every lattice size and `0 ≤ β ≤ β₀`: if `A` and `B` are bounded measurable functions of the links in finite sets `S_A`, `S_B` that are at distance at least `d`, then \|⟨AB⟩ − ⟨A⟩⟨B⟩\| ≤ `K·|S_A|·‖A‖·‖B‖·(cβ)^d`. Correlations decay exponentially with distance. |
| **Decay in time; a lower bound on the mass** (`Transfer.lean`: `timeClustering`, `mass_lower_bound`) | The same in the time separation alone: connected correlations decay at least like `exp(−m·t)` with `m = −log(cβ) > 0`, uniformly in the lattice size. |
| **Reflection positivity** (`Transfer.lean`: `reflection_positivity`; `Positive.lean`: `link_rp_finite`) | The two Osterwalder–Seiler positivity properties of the Wilson action on the lattice of side `2m`: for the reflection through a plane of sites (every real β), and for the reflection through a plane that cuts the time links (β ≥ 0, Haar measure). They are what makes a lattice theory a quantum theory with a Hilbert space and a positive transfer matrix. |
| **Infinite-volume limit** (`Volume.lean`: `infinite_volume_limit`, `expectation_cauchy`) | For `0 ≤ β ≤ β₀`, the expectation of every local observable converges as the lattice size `l → ∞`, at an explicit exponential rate; so do the reflection-positivity forms that define the transfer matrix. |
| **Spectral gap of the transfer matrix** (`LatticeSpectralGap.lean`: `strongCouplingSpectralGap`; `Positive.lean`: `transferPositive`, `strongCouplingPositiveGap`; `Transfer.lean`: `transfer_gap_of_limit`) | For `0 ≤ β ≤ β₀` (universal `β₀ > 0`, `cβ₀ < 1`) and every gauge group: the infinite-volume theory has a Hilbert space with a vacuum vector `Ω` and a transfer matrix `T` (one lattice time step; built from the limits above by the GNS construction), with `T` self-adjoint, `0 ≤ T`, `‖T‖ ≤ 1`, `TΩ = Ω`, and `‖Tw‖ ≤ cβ‖w‖` for every `w ⊥ Ω`. So the spectrum of `T` away from the vacuum lies in `[0, cβ]`: the lattice Hamiltonian `−log T` has a gap of at least `−log(cβ) > 0` above the vacuum, **in lattice units**. Every transfer matrix that reproduces the limits has this gap, not only the one constructed. |
| **Plaquette correlations** (`YMStrongGap.lean`: `ymStrongCouplingGap`) | For every gauge group and small β, the connected correlation of two plaquette traces decays exponentially in their distance, uniformly in the lattice size (the statement `YMStrongCouplingGap` of `YMGapSpec.lean`). |

**What it does NOT say.**

* **Nothing about the continuum.** Everything is at a fixed lattice spacing. The continuum limit of Yang–Mills
  theory needs β → ∞ (weak coupling, asymptotic freedom), where the gap in lattice units must shrink to zero; these
  results hold only for β below a small β₀ and degenerate at `β = 1/c`. Nothing controls the theory between β₀ and
  ∞; for SU(2) and SU(3) in four dimensions no proof excludes a phase transition there. These theorems are therefore
  **not** a proof of the mass gap problem stated in this repository, nor a step of one; they are not used by the
  Target and say nothing about `IsYangMills` or `MillenniumYangMills`.
* **Only upper bounds.** The area law bounds the Wilson loop from above (it gives a positive string tension); the
  gap is a lower bound on the mass. No lower bound on correlations is proved, so nothing excludes an infinite mass
  (at β = 0 the mass is infinite).
* **The setting is restricted:** a cubic periodic lattice in four dimensions, the Wilson action, the defining
  representation (the area law needs the centre condition; for groups such as SO(3) it is expected to fail for large
  loops at β > 0, where a perimeter law is expected), `β ≥ 0`, and the crude constants of the proof (the β₀ obtained is far below the values used in
  simulations).

**How it was proved.** The proofs do not transcribe Osterwalder–Seiler. They use that for `β ≥ 0` every term of the
high-temperature (polymer) expansion is nonnegative, so a partial sum is at most the full sum; this replaces the
convergent cluster expansion in all the upper bounds (area law, clustering, and the infinite-volume limit, where two
copies of the system are compared on one torus). The lattice-animal count (connected sets of plaquettes) is proved
for any graph of bounded degree. The infinite-volume transfer matrix is built by the GNS construction from the
limits of the reflection-positivity forms; its positivity comes from link reflection positivity, proved without
gauge fixing by writing each crossing link as `h k⁻¹` with independent Haar variables. Each file's header explains
its proof and, under "Attack on the statements", the choices in the statements and why they are not vacuous.

**Sanity controls.** At β = 0 the statements are checked not to be vacuous: the uniform area law holds there with
`K = 1` (the expectation is exactly zero for `R·S ≥ 1`, and the bound is the trace `N` for the degenerate loop;
`uniformAreaLaw_at_beta_zero`), clustering holds with bound 0 (`clustering_at_beta_zero`), and an infinite-volume
transfer matrix exists at β = 0 (`transferLimit_zero`, proved independently of the strong-coupling limit). The
headers explain why the hypotheses are needed (`2R, 2S ≤ l`: a loop that wraps the torus does not obey the bound; the
centre condition; left invariance of the single-link measure for positivity: a counterexample without it is
recorded in `PositiveSpec.lean`). There are no Lean-proved mutants (false variants shown false) for these
statements yet.

**Statements stated but not proved in this form.** `Transfer.lean` also states two hypotheses,
`StrongCouplingTransferOperator` and `LinkReflectionPositivity`, as `def … : Prop` with the comment "not proved
here". Their content was proved later in other files in a slightly different form (`strongCouplingPositiveGap`,
`link_rp_finite`, which also assume the single-link measure is invariant under inversion, as the Haar measure of a
compact group is); the two `Prop`s themselves are not proved.

**Files that come with it.** The lattice files import four statement files of the development repository, included
unchanged because Lean needs them: `ChallengeSpec.lean` (the public statement `JointExistence` of the OpenAI
submission, unchanged except its import line; see [NOTICE](NOTICE)), `StrongSpec.lean` and `StrongSpec2.lean` (stronger variants of that
statement written during the audit of the OpenAI submission; the lattice files use only `rectangle` and
`GaugeGroup.CentreActs` from them), and `YMGapSpec.lean` (statements about the lattice gap at *every* coupling).
**Every `def … : Prop` in these four files other than `YMStrongCouplingGap` is an open statement: nothing here proves
it**, and some (the scaling gap `YMScalingGap`, `LatticeScalingGap`) are open research problems.

**How it was checked.** The same check as the controls: compiled from a fresh copy with no `sorry`, every constant
audited (`#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`), and every module replayed by
`leanchecker`. In the development repository the full check of every constant and module passed on 2026-11-29; the
files have changed since only in comments, and they were rebuilt and partly rechecked against Target v6 on
2026-12-10. This repository's workflow repeats the build, the axiom audit (`tools/AxAuditLatticeA.lean.in`,
`tools/AxAuditLatticeB.lean.in`; AreaLaw and Clustering declare the same auxiliary names, so they are audited in two
groups) and `leanchecker` on every push. The statements were reviewed only by AI agents (see
[TRANSPARENCY.md](TRANSPARENCY.md) §8).

## Layout

**Where this comes from.** The statement is developed in a private development repository, which holds much more
than this release. This repository is a generated snapshot of the Target, of the strong-coupling lattice
package and of the control proofs (`ControlProofs/`). Some notes, logs and Lean comments here refer to files and names of the development repository that are
not published (the plan, the session log, other notes, the bridge to Xi Yin's OSReconstruction, older names of the
declarations; in `Lattice/`, its `PLAN.md`, review notes and other Lean files such as `Decouple.lean`); those
references are left in place, unedited.

| Module | What it is |
|---|---|
| `YangMillsTarget/Wightman.lean` | gauge groups, Wightman theories (W0–W3); **copied unchanged** from OpenAI's Yang–Mills Lean files (their `PublicTheory.lean`) |
| `YangMillsTarget/WilsonLattice.lean` | the 4D periodic Wilson lattice and its continuum limits; the OpenAI file (its `PublicWilson.lean`) **with additions** (Target v3: `ConvergesVolumeFirst`, `LimitOrder`, `ConvergesIn`) |
| `YangMillsTarget/Ingredients.lean` | the trace form and adjoint Casimir, two-loop running, Wick polynomials, Wilson-loop polynomials |
| `YangMillsTarget/Continuation.lean` | `timeAxisPair` (two points on the time axis) and `Continuation.*` (the ordered tube of complex times and the maps into it, used by the analyticity fields): ten definitions of the OpenAI `ChallengeSpec.lean` with their bodies unchanged and new names |
| `YangMillsTarget/Statement.lean` | **the Target**: `QFTCandidate`, `WilsonLatticeOrigin`, `IsYangMills`, `MassGap`, `MillenniumYangMills` (namespace `YangMills`) |
| `YangMillsTarget/Controls/…` | the controls above |
| `Lattice/StrongCoupling.lean`, `Counting.lean`, `Animals.lean` | the strong-coupling statements, the high-temperature expansion, the centre selection rules; the lattice-animal count |
| `Lattice/AreaLaw.lean`, `LatticeAreaLaw.lean` | the area law |
| `Lattice/Clustering.lean`, `LatticeGap.lean` | exponential clustering |
| `Lattice/Transfer.lean`, `Volume.lean`, `Gns.lean`, `LatticeSpectralGap.lean` | reflection positivity, decay in time, the infinite-volume limit, the transfer matrix and its spectral gap |
| `Lattice/PositiveSpec.lean`, `PositiveCone.lean`, `Positive.lean` | link reflection positivity, positivity of the transfer matrix |
| `Lattice/YMGapSpec.lean`, `YMStrongGap.lean` | plaquette correlations at strong coupling (and open statements about the gap at every coupling) |
| `Lattice/ChallengeSpec.lean`, `StrongSpec.lean`, `StrongSpec2.lean` | statement files the lattice files import (`ChallengeSpec.lean` from the OpenAI submission, unchanged); their open `Prop`s are not claimed |
| `ControlProofs/Pasym.lean` | Lemma P_asym and the proofs of the controls C3 and C4 of `NotWickTheory.lean` |

Conventions. `GaugeGroup.n` is an index shift: the group consists of `(n+1)×(n+1)` unitary matrices (so `n = 1` is
a subgroup of U(2)). `GaugeGroup.image` is the group itself, a closed subgroup of that unitary group (the name comes
from upstream). W0–W3 follow the Jaffe–Witten numbering: W0 is Hilbert-space covariance, the spectrum condition and a
unique invariant vacuum; W1 says the fields are tempered operator-valued distributions on a common dense invariant
domain, with the vacuum cyclic; W2 is Poincaré covariance of the fields; W3 is local commutativity at spacelike
separation.

The Lean files are byte-identical to their sources in the development repository (its Lake project `ym-target/`;
for `Lattice/`, its folders `lattice/`, `decouple/` and `targets/`, and for `ControlProofs/`, its folder `targets/`,
with the same module names) except for the
first line (a comment naming the source file). The tool that generates this snapshot checks that.
How the declarations relate to their earlier internal names is recorded in [TRANSPARENCY.md](TRANSPARENCY.md) §2.

Other files: `notes/` (the review notes of the Target, unedited except the redactions listed in TRANSPARENCY.md
§7; see `notes/README.md`), `notes/scripts/` (the SymPy/NumPy scripts of the constants checks), `verify-logs/`
(recheck logs), `tools/` (the kernel-term comparison, the recheck script and the axiom audits),
[TRANSPARENCY.md](TRANSPARENCY.md), [CHANGELOG.md](CHANGELOG.md), [CREDITS.md](CREDITS.md) (credits and sources),
[NOTICE](NOTICE), [LICENSE](LICENSE).

## Build

Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` (pinned in `lakefile.toml`, `lake-manifest.json`).

    lake exe cache get    # prebuilt Mathlib
    lake build            # the three libraries, YangMillsTarget, Lattice, ControlProofs; Mathlib from the cache

Mathlib needs several GB of memory.

## Contributing

Corrections are welcome, above all to the statement: a clause that is vacuous, trivially satisfiable, stronger or
weaker than its documentation, a wrong constant or convention, or a missing credit. See
[CONTRIBUTING.md](CONTRIBUTING.md).

## License

Apache-2.0 ([LICENSE](LICENSE)); third-party files and attributions: [NOTICE](NOTICE).
