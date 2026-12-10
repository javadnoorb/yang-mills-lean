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

## What this is

The Clay Mathematics Institute's Yang–Mills problem, posed by Jaffe and Witten, asks for a proof that for every
compact simple gauge group, quantum Yang–Mills theory exists on four-dimensional space-time (in the sense of
rigorous quantum field theory) and has a mass gap: its lightest particle has strictly positive mass. This repository
is an attempt to write that question down precisely as a single Lean 4 definition, together with machine-checked
sanity controls that test whether parts of the definition mean what they should. It contains no proof of the
problem, nor any part of one.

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

The details, module by module (all modules are under `YangMillsTarget/Controls/`):

| Module (namespace) | Content |
|---|---|
| `TrivialAndFreeFail.lean` (`YangMills.Controls`) | `not_of_connected_zero`: a theory with vanishing connected two-point functions (the trivial theory, gauge-blind constant insertions) fails `IsYangMills`; `not_of_wick`: a Wick theory of finitely many generalized free fields fails it; the v5 clause `NotWickOfFree` (the trace alone) is kept here, with `notWickTheory_of_notWickOfFree` (the v5 clause implies the v6 clause) |
| `OrderOfLimits.lean` (`YangMills.Controls.OrderOfLimits`) | Target v3: the old (torus-first only) statement implies the new one; subsequence mutants fail; the two orders of limits really differ (`orders_differ`, `orders_differ_converse`); gauge-blind insertions fail Part B in both orders; finite-spacing changes and the volume-first proviso (with a counterexample showing it is needed) |
| `ShortDistance.lean` (`YangMills.Controls.ShortDistance`) | Target v4: values of the stress-tensor structure `I_{ij,kl}(e_t)` and its zero trace; wrong amplitudes (`2 dim g/π⁴`, the `2⁸` slip) and wrong next-to-leading coefficients (`+102/121`, `−51/121`, `0`) are incompatible with the laws; a theory with vanishing connected two-point functions fails; v4 (here as the frozen v5) implies the previous version (`isYangMillsV5_toBase`) |
| `ConnectedGroups.lean` (`YangMills.Controls.ConnectedGroups`; statements first, then proofs) | Target v2: SU(2) is connected (`su2Connected`); some simple group satisfies both hypotheses (`hypothesesSatisfiable`: non-vacuity); `{u ∈ U(2) : det u = ±1}` is simple and not connected, so the connectedness hypothesis excludes something (`connectednessRestricts`) |
| `ClosedOF.lean` (`YangMills.Controls.ClosedOF`) | Target v5: the v4 `closed` implies the current one (`millennium_of_current`, against a verbatim copy of the old `closed`, everything else as now); `osConj` is the lattice Osterwalder–Seiler conjugate (`eval_osConj`); for a polynomial of definite reflection parity the new hypothesis follows from the old one (`pairing_of_parity`; spatial plaquettes `Re tr U_□`, `Im tr U_□`: `pairing_spatialPlaq`); the pairing ignores unimodular phases of the coefficients (`pairing_phase_invariant`); mutant `not_osConjNoBar` |
| `BeforeQ42.lean` (`YangMills.Controls.BeforeQ42`) | the 2026-11-29 edit (one connected two-point function) left the statement's meaning unchanged: `millennium_iff_beforeQ42`, the frozen v5 against verbatim copies of the old definitions. (The module name refers to an internal step of the development; the module holds the statement as it stood before the 2026-11-29 edit.) |
| `V5.lean` (`YangMills.Controls.V5`) | Target v6: a verbatim copy of the v5 definitions that changed, and the exact comparisons: v5 Part C implies Part C with the v6 non-triviality clause and without the rotation clause (`stressAndInteractionNoRotation_of_v5`); v6 Part C implies the same (`stressAndInteraction_toNoRotation`: the rotation clause is the only new requirement); v5 with the rotation clause implies v6 for a representation that sees every automorphism (`isYangMills_of_v5Rot`) and, at the level of the problem, given that every group has such a representation (stated, not proved), `millennium_of_v5Rot`; Part C depends on the group only through `dim g` (`stressAndInteraction_congr`) |
| `NotWickTheory.lean` (`YangMills.Controls.NotWickV6`) | Target v6, non-triviality: the v5 clause implies the v6 one; every Wick theory still fails (`notOfWickV6`); without the `log²` the trace law would admit the power `r⁻⁸` (`not_mutantNoLog`); further controls stated with their intended verdicts, not proved (constants and power laws are excluded; the joint clause is strictly weaker; the trace laws alone do not exclude a Wick trace) |
| `WardRotation.lean` (`YangMills.Controls.WardRotationV6`) | Target v6, rotation Ward identity: dropping it weakens Part C (`toNoRotation`); stated, not proved: the mutant without the spin term, the sign symmetry, and non-vacuity of the quantifier over Lorentz motions |
| `Representations.lean` (`YangMills.Controls.Representations`) | Target v6, choice of representation: a trace-preserving automorphism that is not inner violates the condition (`notTraceSees_of_outer`); SU(2) is not isomorphic to the disconnected `{u ∈ U(2) : det u = ±1}`, which has the same Lie algebra (`notSwapSU2Pm`); `IsYangMills` depends on the group only up to isomorphism (`isYangMillsCongr`); stated, not proved: SU(2) satisfies the condition, and the freedom of choice is real |
| `Support/ConstantLimit.lean` | lemmas used by the order-of-limits controls: constant insertions, separated configurations (`all_sep`, `timePair_separated`) and a bump test function (`bumpTest`) |

"Proved" here means: compiled from a fresh clone with no `sorry`, `#print axioms` showing only `propext`,
`Classical.choice`, `Quot.sound`, and replayed by `leanchecker`. For this release (Target v6) the Lean files passed
that check on a fresh GitHub Actions runner on 2026-12-10, before they were moved into place (`Statement.lean`
byte-identical; the control files differ only in comments), and this repository's GitHub Actions workflow repeats
the build, the axiom audit and `leanchecker` on every push (see the Actions tab); earlier rechecks are in
`verify-logs/`.

## Layout

**Where this comes from.** The statement is developed in a private development repository, which holds much more
than this release. This repository is a generated snapshot of the Target only. Some notes and logs here refer to
files and names of the development repository that are not published (the plan, the session log, other notes, the
bridge to Xi Yin's OSReconstruction, older names of the declarations); those references are left in place,
unedited.

| Module | What it is |
|---|---|
| `YangMillsTarget/Wightman.lean` | gauge groups, Wightman theories (W0–W3); **copied unchanged** from OpenAI's Yang–Mills Lean files (their `PublicTheory.lean`) |
| `YangMillsTarget/WilsonLattice.lean` | the 4D periodic Wilson lattice and its continuum limits; the OpenAI file (its `PublicWilson.lean`) **with additions** (Target v3: `ConvergesVolumeFirst`, `LimitOrder`, `ConvergesIn`) |
| `YangMillsTarget/Ingredients.lean` | the trace form and adjoint Casimir, two-loop running, Wick polynomials, Wilson-loop polynomials |
| `YangMillsTarget/Continuation.lean` | `timeAxisPair` (two points on the time axis) and `Continuation.*` (the ordered tube of complex times and the maps into it, used by the analyticity fields): ten definitions of the OpenAI `ChallengeSpec.lean` with their bodies unchanged and new names |
| `YangMillsTarget/Statement.lean` | **the Target**: `QFTCandidate`, `WilsonLatticeOrigin`, `IsYangMills`, `MassGap`, `MillenniumYangMills` (namespace `YangMills`) |
| `YangMillsTarget/Controls/…` | the controls above |

Conventions. `GaugeGroup.n` is an index shift: the group consists of `(n+1)×(n+1)` unitary matrices (so `n = 1` is
a subgroup of U(2)). `GaugeGroup.image` is the group itself, a closed subgroup of that unitary group (the name comes
from upstream). W0–W3 follow the Jaffe–Witten numbering: W0 is Hilbert-space covariance, the spectrum condition and a
unique invariant vacuum; W1 says the fields are tempered operator-valued distributions on a common dense invariant
domain, with the vacuum cyclic; W2 is Poincaré covariance of the fields; W3 is local commutativity at spacelike
separation.

The Lean files are byte-identical to their sources in the development repository (its Lake project `ym-target/`)
except for the first line (a comment naming the source file). The tool that generates this snapshot checks that.
How the declarations relate to their earlier internal names is recorded in [TRANSPARENCY.md](TRANSPARENCY.md) §2.

Other files: `notes/` (the review notes of the Target, unedited except the redactions listed in TRANSPARENCY.md
§7; see `notes/README.md`), `notes/scripts/` (the SymPy/NumPy scripts of the constants checks), `verify-logs/`
(recheck logs), `tools/` (the kernel-term comparison and the recheck script),
[TRANSPARENCY.md](TRANSPARENCY.md), [CHANGELOG.md](CHANGELOG.md), [CREDITS.md](CREDITS.md) (credits and sources),
[NOTICE](NOTICE), [LICENSE](LICENSE).

## Build

Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` (pinned in `lakefile.toml`, `lake-manifest.json`).

    lake exe cache get    # prebuilt Mathlib
    lake build            # about 8,700 jobs, nearly all Mathlib from the cache

Mathlib needs several GB of memory.

## Contributing

Corrections are welcome, above all to the statement: a clause that is vacuous, trivially satisfiable, stronger or
weaker than its documentation, a wrong constant or convention, or a missing credit. See
[CONTRIBUTING.md](CONTRIBUTING.md).

## License

Apache-2.0 ([LICENSE](LICENSE)); third-party files and attributions: [NOTICE](NOTICE).
