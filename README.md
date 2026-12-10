# YangMillsTarget: a Lean statement of the Yang–Mills existence and mass gap problem

> **Status (read this first).** This is a personal learning project. The statement and all Lean code here were
> drafted by AI agents (Claude Code, running Anthropic's Claude models) under the direction of the maintainer, who
> is not an expert in the field. The statement went through several adversarial reviews, **all of them by AI
> agents**; every review, including the ones that found errors, is published here (`notes/`, summarized in
> [TRANSPARENCY.md](TRANSPARENCY.md)). The maintainer approved each change to the statement, but **a full human
> line-by-line review has not been done**, and **no outside expert has reviewed it**. The Lean kernel checks the
> proofs of the controls; it cannot check that the statement means what its documentation says. Nothing here is a
> proof of the mass gap, or progress towards one.

## What this is

One Lean 4 definition, `YangMills.MillenniumYangMills` (in `YangMillsTarget/Statement.lean`), meant to state
the Clay Millennium problem of Jaffe and Witten: for every compact simple gauge group, a quantum Yang–Mills theory
exists on ℝ⁴ and has a mass gap. The hard part is saying what "is Yang–Mills" means; that is the predicate
`IsYangMills g T`, in three parts:

* **A.** `T` is a Wightman quantum field theory, read through its Euclidean (Schwinger) functions and their
  analytic continuation, with a unique vacuum.
* **B.** Its Euclidean functions are the continuum limit of Wilson lattice gauge theory for the group `g`
  (two-loop running coupling, fields realized by fixed-stencil Wilson-loop polynomials, the field content complete),
  in one of two iterated orders of limits (torus first, or infinite volume first), the same order for every clause.
* **C.** A Ward-normalized symmetric stress tensor; its trace is Hermitian, a Lorentz scalar, not a Wick polynomial
  of finitely many generalized free fields, and obeys the asymptotic-freedom law to next-to-leading order; the full
  stress-tensor two-point function has the free-gluon short-distance law.

Part B, not Part C, is what identifies Yang–Mills: free Maxwell fields meet the stress-tensor law, and Part C sees
the gauge group only through `dim g`.

and then

```lean
def MillenniumYangMills : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMills g T ∧ T.MassGap
```

The definition is **not equivalent** to Jaffe–Witten's text. It is a *sufficient*, Wilson-lattice route: a
construction by another route (another lattice action, other boundary conditions, a diagonal limit) would need a
universality theorem before it counts. It is stronger than Jaffe–Witten in some places and weaker in two (no
general operator product expansion is required, only two short-distance laws, for the stress tensor's two-point
function and for its trace to next-to-leading order, plus the two-loop running of the bare coupling; and only the
translation Ward identity is asked). The full list is in [TRANSPARENCY.md](TRANSPARENCY.md) §5, which also holds the
Jaffe–Witten comparison table refreshed for v4 (the table in the 2026-11-24 review is out of date: it predates the
order of limits of v3 and the laws of v4).

This is **Target v5** (2026-12-05): Target v4 plus one weakening of the completeness clause `closed` (the reflection
pairing hypothesis). Version history: [CHANGELOG.md](CHANGELOG.md).

## Controls (what is proved)

The controls are machine-checked theorems *about* the statement, showing that some clauses mean what they say.
They are consistency checks, not deep results.

**All controls are negative or mutant controls, or consistency checks between clauses. This release contains no
positive control: nothing in it shows that Parts A, B and C can be satisfied together.** In the working repository
(not in this release; it needs the OpenAI library) a partial positive control shows Part A, the Ward identity, the
leading trace law and a Hermitian trace satisfied by OpenAI's construction, for the text before v4; it does not
cover Part B (OpenAI's construction fails it), `NotWickOfFree`, the scalar clause or the v4 laws.

| Module | Content |
|---|---|
| `YangMillsTarget/Controls/TrivialAndFreeFail.lean` (namespace `YangMills.Controls`) | `not_of_connected_zero`: a theory with vanishing connected two-point functions (the trivial theory, gauge-blind constant insertions) fails `IsYangMills`; `not_of_wick`: Wick polynomials of finitely many generalized free fields fail it |
| `YangMillsTarget/Controls/OrderOfLimits.lean` (namespace `YangMills.Controls.OrderOfLimits`) | Target v3: the old (torus-first only) statement implies the new one; subsequence mutants fail; the two orders of limits really differ (`orders_differ`, `orders_differ_converse`); gauge-blind insertions fail Part B in both orders; finite-spacing changes and the volume-first proviso (with a counterexample showing it is needed) |
| `YangMillsTarget/Controls/ShortDistance.lean` (namespace `YangMills.Controls.ShortDistance`) | Target v4: values of the stress-tensor structure `I_{ij,kl}(e_t)` and its zero trace; wrong amplitudes (`2 dim g/π⁴`, the `2⁸` slip) and wrong next-to-leading coefficients (`+102/121`, `−51/121`, `0`) are incompatible with the laws; a theory with vanishing connected two-point functions fails; v4 implies the previous version (`IsYangMills.toBase`) |
| `YangMillsTarget/Controls/ConnectedGroups.lean` (statements first, then proofs; namespace `YangMills.Controls.ConnectedGroups`) | Target v2: SU(2) is connected (`su2Connected`); some simple group satisfies both hypotheses (`hypothesesSatisfiable`: non-vacuity); `{u ∈ U(2) : det u = ±1}` is simple and not connected, so the connectedness hypothesis excludes something (`connectednessRestricts`) |
| `YangMillsTarget/Controls/ClosedOF.lean` (namespace `YangMills.Controls.ClosedOF`) | Target v5: the v4 statement implies v5 (`millennium_of_current`, against a verbatim copy of the old `closed`); `osConj` is the lattice Osterwalder–Seiler conjugate (`eval_osConj`); for a polynomial of definite reflection parity the new hypothesis follows from the old one (`pairing_of_parity`; spatial plaquettes `Re tr U_□`, `Im tr U_□`: `pairing_spatialPlaq`); the pairing ignores unimodular phases of the coefficients (`pairing_phase_invariant`); mutant `not_osConjNoBar` |
| `YangMillsTarget/Controls/BeforeQ42.lean` (namespace `YangMills.Controls.BeforeQ42`) | the 2026-11-29 edit (one connected two-point function) leaves the statement's meaning unchanged: `millennium_iff_beforeQ42`, against verbatim copies of the old definitions |
| `YangMillsTarget/Controls/Support/ConstantLimit.lean` | lemmas used by the order-of-limits controls: constant insertions, separated configurations (`all_sep`, `timePair_separated`) and a bump test function (`bumpTest`) |

"Proved" here means: compiled from a fresh clone with no `sorry`, `#print axioms` showing only `propext`,
`Classical.choice`, `Quot.sound`, and replayed by `leanchecker`. For this release (Target v5) the same Lean files
passed that check in the working repository on 2026-12-05, and this repository's GitHub Actions workflow repeats the
build, the axiom audit and `leanchecker` on every push (see the Actions tab); earlier rechecks are in `verify-logs/`.

## Layout

| Module | What it is |
|---|---|
| `YangMillsTarget/Wightman.lean` | gauge groups, Wightman theories (W0–W3); **copied unchanged** from the audited OpenAI submission (its `PublicTheory.lean`) |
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

The Lean files are byte-identical to their sources in the working repository (the Lake project `ym-target/`)
except for the first line (a comment naming the source file). The tool that generates this snapshot checks that.
The working repository also keeps the statement under its older internal names (namespaces `YangMills.Clean`,
`YangMills.Audit`, `YangMills.O2`, ...), which its other proofs import; a comparison of the exported kernel terms
(`verify-logs/q27-clean-names-2026-11-27.md`, and `verify-logs/q39-release-polish-2026-11-28.md` and
`verify-logs/q42-readability-2026-11-28.md` for the later renames listed in [CHANGELOG.md](CHANGELOG.md)) shows that the two are the same declarations up
to that renaming.
Some notes refer to files and names of the working repository that are not published here (the plan, the session
log, other notes, the bridge to Xi Yin's OSReconstruction, the older names above). Those references are left in
place, unedited.

Other files: `notes/` (the review notes of the Target, unedited except the redactions listed in TRANSPARENCY.md
§8), `notes/scripts/` (the SymPy/NumPy scripts of the constants check), `verify-logs/` (recheck logs),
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
