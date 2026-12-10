-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Statement.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.Ingredients
import YangMillsTarget.Continuation

/-! # The Yang–Mills existence and mass gap problem: `MillenniumYangMills`

The Clay Millennium problem (Jaffe–Witten) asks: for every compact simple gauge group `G`, prove that a quantum
Yang–Mills theory on `ℝ⁴` exists, satisfies the Wightman axioms (or axioms at least as strong), and has a mass
gap `Δ > 0`. This file states that problem in Lean:

```
def MillenniumYangMills : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMills g T ∧ T.MassGap
```

The hard part of writing it down is the middle clause, "`T` IS quantum Yang–Mills theory for `g`". Without it the
problem is trivial (a free massive scalar field satisfies the Wightman axioms and has a gap). So `IsYangMills g T`
carries the weight of the whole statement, and it is the part most in need of review.

**Gauge groups.** `GaugeGroup` (from `YangMillsTarget.Wightman`) is a closed subgroup of a unitary group `U(n+1)`
(a compact group in a faithful unitary representation with closed image) together with its Lie algebra (the
matrices `X` with `exp(tX)` in the group for every real `t`). The statement asks
for every group whose Lie algebra is simple (`g.IsSimple`) and which is connected (`ConnectedSpace g.image`):
Jaffe–Witten's "compact simple gauge group". This includes SU(N), Sp(N), Spin(N) (N ≥ 3, N ≠ 4), the exceptional groups and
quotients such as SO(3). (The controls in `YangMillsTarget.Controls.ConnectedGroups`
show that both hypotheses can hold together, and that connectedness excludes some groups with simple Lie algebra.)
Jaffe–Witten name a group, not a representation: the clause `IsYangMills g T` depends on `g` only up to isomorphism
of topological groups. The Wilson lattice of Part B may be built in any faithful unitary representation of the group
whose trace sees every automorphism (a `GaugeGroup` `g'` with `g.image ≃ₜ* g'.image` and
`g'.TraceSeesAutomorphisms`: every trace-preserving continuous automorphism of `g'.image` is inner), chosen by the
construction; the one-loop slope is then computed in the trace form of that representation, which makes it come out
right for every choice (see "Known gaps"). Without the automorphism condition a construction could pick a
representation whose traces are blind to an outer automorphism (SU(3) in `3 ⊕ 3̄`: every loop trace is C-even), so
that `closed` never sees the C-odd sector.
`Controls.Representations` checks that this choice cannot trade the group for another one with the same Lie algebra
(SU(2) for SO(3)).

**Scope.** Here "Yang–Mills" means: reached as the continuum limit of Wilson's lattice gauge theory (Part B
below). This is a sufficient definition, not the only possible one; a theory built by another route would need a
universality theorem before it counts (see "Known gaps").

## The witness: `QFTCandidate`

A Wightman theory (`WightmanTheory`, axioms W0–W3, from `YangMillsTarget.Wightman`), together with Euclidean
(Schwinger) correlation functions of its fields at distinct points, and their analytic continuation in the times.

## The clause `IsYangMills g T`, in three parts

**A. `QFTAxioms`: a genuine relativistic quantum field theory, read through its Euclidean functions.** W0–W3;
every nonzero field acts nontrivially; the Euclidean functions are multilinear and symmetric in the fields, smooth
at distinct points, and are the analytic continuation of the Wightman functions of THIS theory (analyticity in
the ordered tube, equality at imaginary times, boundary values equal to the vacuum expectation values). W0
includes a unique vacuum; with `closed`, this rejects a mixture of phases (by the cluster theorem, not formalized
here).

**B. `WilsonLatticeOrigin`: the continuum limit of Wilson lattice gauge theory for `g`,** in a faithful unitary
representation of `g` chosen by the construction (a gauge group `g'` isomorphic to `g` as a topological group, whose
trace detects every non-inner automorphism; the Wilson action is `Σ (1 − Re tr U_P / (n'+1))` in that
representation). Lattice spacings `1/D N` for
a strictly increasing sequence of integers `D N` whose successive ratios are BOUNDED (`D (N+1) ≤ B · D N`:
geometric block-renormalization sequences are allowed, a sparse hand-picked sequence is not); a coupling `β N p`
(spacing `N`, volume `p`) that runs with the two-loop asymptotic-freedom law (`TwoLoopRunning`) and converges as
the volume grows, uniformly in the spacing (`betaVolume`: `β N p` converges as the volume grows, uniformly in the
spacing); Haar measure on `g`; a spanning family of fields, each realized on the lattice by a
polynomial in traces of closed Wilson loops at a FIXED stencil (gauge-invariant functions of the gauge field by
construction), with spacing-dependent coefficients (renormalization constants and operator mixing; they may also
depend on the volume). Every Euclidean function is the lattice limit in ONE of two orders, the same order for
every clause (Jaffe–Witten fix no order):

* torus first: the mesh limit on each fixed periodic torus, then the infinite volume along the FULL sequence of
  volumes;
* volume first: the infinite volume along the FULL sequence of volumes at each spacing, then the mesh limit along
  every spacing of the sequence.

There is no subsequence in either order. And the field content is COMPLETE (`closed`): every Wilson-loop
polynomial whose OWN correlations converge in the same order (for some spacing-dependent coefficients `c`), and
whose REFLECTION PAIRING converges too, is one of the theory's fields, jointly with the given ones (for
coefficients, possibly volume-dependent, with the same own correlations). The reflection pairing is the
two-point function of the polynomial's lattice Osterwalder–Seiler conjugate (`LoopPolynomial.osConj`: every loop
time-reflected and reversed, coefficients `c̄`) with the polynomial itself, smeared in the same order; on a
positive-time test it is the squared norm `‖φ(f)Ω‖²` of the field. It adds nothing for a polynomial of definite
reflection parity (`Re tr U_□` and `Im tr U_□` of a spatial plaquette, the clover `F F̃`: there it is the own
two-point function up to a sign), and it is blind to signs and phases of the coefficients. It excludes a
polynomial whose own correlations converge only because they vanish at leading order while its norm diverges (the
`a⁻³` clover `F⁺ = F₀₁ + F₂₃` of free U(1): its own two-point function is a lattice artifact, its norm grows like
`a⁻²`); no Hilbert-space theory has such a field. The hypothesis of `closed` mentions only the polynomial and its
conjugate, so the choice of fields in a construction cannot void it. A polynomial whose correlations converge only
in the OTHER order is not covered; no such polynomial is known. Without `closed`, a construction could keep only
the fields generated by the stress tensor and prove the mass gap on that sector alone (the `0⁻⁺` and C-odd
sectors would be left out).

**C. `StressAndInteraction`: the right short-distance physics, and interacting.** A symmetric stress tensor
obeying the translation Ward identity (this fixes its normalization: no freedom to rescale it) and the rotation
Ward identity (`T` generates the Lorentz transformations of every field: the orbital part follows from the
translation identity, the spin part is the Lorentz action on labels of Part A; `WardRotation`); the connected
two-point function of its trace `Θ` has the asymptotic-freedom law `A / (r⁸ log²(1/r))` with `A = 3 dim g / π⁴`
(leading-order perturbation theory: the trace anomaly); and the theory is not a Wick theory of finitely many
generalized free fields: no finite family of Gaussian fields and no assignment of Wick polynomials to the fields
reproduces all the Euclidean functions (Jaffe–Witten's "non-trivial": the measure is not Gaussian). The trace is
Hermitian and a
Lorentz scalar. Two more short-distance laws of the same tensor: the full two-point function
`r⁸ ⟨T_ij T_kl⟩_c → (4 dim g/π⁴) I_{ij,kl}(e_t)` (`dim g` free gluons, no logarithm: Jaffe–Witten's "stress
tensor … with prescribed local singularities", for `T × T → 1`), and the next term of the trace law,
`(L / log L)(r⁸ L² ⟨ΘΘ⟩_c − A) → −(102/121) A`, `L = log(1/r)`, `102/121 = b₁/b₀²`. The operator product
expansion in general is NOT stated (no form of it is known that is both true for Yang–Mills and excludes fakes).

The mass gap (`QFTCandidate.MassGap`): the joint energy-momentum spectrum has no point with `0 < p² < m²` other than
the vacuum at `p = 0`, for some `m > 0`.

## Which known failure each part blocks

| failure | blocked by |
|---|---|
| lattice insertions that ignore the gauge field (gauge-blind constants) | A and C: one set of Euclidean functions is both the lattice limit and the tested theory, and constant fields give a zero connected trace function (constants ARE loop polynomials: empty loop lists); see `Controls.OrderOfLimits.blind_not_validIn` |
| keeping only a sub-sector of fields, so the gap is proved on part of the Hilbert space | B: `closed` (for a polynomial of definite reflection parity the pairing hypothesis follows from the own one, `Controls.ClosedOF.pairing_of_parity`, and every field direction of finite norm has such a representative) |
| a constant field posing as a second unit (`e = 2·1`) | A: multilinearity |
| rescaling a field to fit an amplitude | C: Ward normalization of the stress tensor |
| a stress tensor that generates translations but not the Lorentz transformations of the fields (spin term missing or wrong) | C: rotation Ward identity |
| free fields, generalized free fields, and every Wick theory of finitely many of them | C: the trace law excludes every theory whose `⟨ΘΘ⟩_c` behaves like a power at short distance (free, massive free, scale-invariant); `NotWickTheory` excludes every Wick theory (`Controls.not_of_wick`); a Wick trace next to a non-Wick sector passes Part C (the trace laws hold for a log-dressed generalized free trace) and is excluded by B only (the state is the Wilson measure) |
| limits along a chosen subsequence; several phases | B: every volume and every spacing, in either order (subsequence mutants in `Controls.OrderOfLimits`), a spacing sequence with bounded ratios (coefficients may depend on the volume; the lattice state is the Wilson measure); A: unique vacuum, which rejects a mixture of phases because `closed` puts every converging phase-distinguishing polynomial whose reflection pairing converges among the fields (for one of definite reflection parity, `P + osConj P` or `i (P − osConj P)` with conjugated coefficients, the pairing is its own two-point function up to a sign) |
| dropping the C-odd sector by alternating the sign of a C-odd field across volumes, so that no other C-odd field's joint correlations converge | B: `closed` asks about each polynomial alone (with its own OS conjugate; the pairing is blind to signs and phases of the coefficients) |
| the wrong group with matching leading coefficients; the θ angle | B: the Wilson action is for a group isomorphic to `g` as a topological group (not merely one with the same Lie algebra: `Controls.Representations`), at θ = 0 |
| a representation whose loop traces are blind to an outer automorphism (SU(3) in `3 ⊕ 3̄`), so that the C-odd sector is never forced into the theory | B: `TraceSeesAutomorphisms` (every trace-preserving automorphism of the chosen representation is inner) |
| a strong-coupling (non-continuum) limit | B: two-loop running coupling |

## Known gaps (for the reviewer)

Status: reviewed adversarially by AI agents (no witness found that satisfies the clause without being
Yang–Mills; the constants `3 dim g / π⁴`, `11 C_A / (24π²)` and `51/121` re-derived independently; the two
short-distance laws of Part C (the stress-tensor two-point law and the next-to-leading trace law) reviewed
adversarially with their constants `4 dim g / π⁴` and `102/121` recomputed, no fatal problem found; review notes in
`notes/`). Not yet reviewed by an outside expert.

* Part B is a CONSTRUCTION ROUTE: the Wilson action, periodic tori, fixed-stencil loop fields. This is stronger
  than Jaffe–Witten's notion: a construction by another route (another lattice action, gradient-flow fields,
  non-periodic boundary conditions, a diagonal limit with spacing and volume tied) would need a universality
  theorem before it counts. Either iterated order (torus first, or infinite volume first at each spacing) is
  accepted, one order for all clauses. Genuine Yang–Mills is expected to pass (lattice lore), but it is a choice,
  and the name `IsYangMills` should be read as "is Yang–Mills, reached by the Wilson lattice".
* The constants `3 dim g / π⁴`, `4 dim g / π⁴` (with the tensor `I_{ij,kl}(e_t)`, Euclidean components:
  `(t,k),(t,k)` negative), `102/121` (Part C), `51/121` and the one-loop slope `11 C_A/(24π²)` (Part B; `C_A` computed
  in the trace form `−Re tr(XY)/(n+1)`, `2N²` for SU(N) in the defining representation) must hold exactly; a convention slip would make
  the problem unprovable. They were rechecked in an adversarial review of the two short-distance laws (review notes
  in `notes/`). They exclude no extra witness given B and the Ward identity; the trace law (with `NotWickTheory`) is
  what excludes the trivial theory (`labels = ℂ·1`, `H = ℂ`, `Tij = 0`, which passes A, the Ward identity and every
  clause of B except possibly `closed`; the trace law is what PROVABLY excludes it), and, with its `log²`, every
  theory whose trace two-point function is a power at short distance (free, conformal).
* The Ward identity fixes `Tij` only up to identically conserved improvement terms and constant shifts `c δ_ij·1`.
  Shifts drop out of every connected function. Improvements have dimension ≥ 6 in pure Yang–Mills (every
  gauge-invariant scalar has dimension ≥ 4), so they make the trace law and the stress-tensor law diverge: the laws
  are met only by the unimproved tensor. Neither changes the rotation Ward identity (an improvement carries no
  momentum and no angular momentum). All components of `Tij` are used (the two-point law); its trace `Θ` in the
  trace laws.
* Agreement with perturbation theory beyond leading order (all orders, for all fields) is NOT required; only
  the two-loop running of the lattice coupling, the trace law to next-to-leading order (its `log L / L` term, fixed
  by the two universal β coefficients), and the leading stress-tensor two-point law. Stating all orders needs renormalized
  perturbation theory as a formal object.
* `NotWickTheory` allows only FINITELY many generalized free fields, with arbitrary kernels, and asks about all
  fields jointly. A theory in which the trace ALONE is a Wick polynomial is not excluded by C (the trace laws
  cannot exclude it: they hold for a generalized free field with a log-dressed spectral weight); none with a Ward
  stress tensor is known, and B makes the witness the Wilson limit. Jaffe–Witten's "non-trivial" is about the
  measure (Gaussian or not), not about one field.
* `closed` asks completeness only for polynomials whose reflection pairing converges as well as their own
  correlations. Without the pairing the clause is false in the free U(1) model (the `a⁻³` clover `F⁺` has
  convergent own correlations, a lattice artifact, and no jointly convergent field), and for Yang–Mills it would
  assert that no field direction has vanishing own correlations at any dimension (a dynamical claim). The price:
  a construction whose limit has a field direction with zero own correlations but nonzero norm, reached by
  amplifying lattice artifacts, is not certified complete in that direction (own-moment completeness is replaced
  by norm completeness).
* Representations: the construction chooses ONE faithful unitary representation of the group for its Wilson action
  (Target v6; v5 asked for every faithful representation, each a separate obligation). In a representation `R` the
  Wilson energy is `(1/2)⟨F, F⟩_R a⁴ + O(a⁶)` per plaquette with `⟨X, Y⟩_R = −Re tr_R(XY)/dim R`, and the Casimir
  `C_A` computed in the same form scales inversely to it, so the slope `11 C_A/(24π²)` of `TwoLoopRunning` follows
  the representation: the two-loop trajectory is the same bare coupling for every choice (up to the `O(1)` allowed).
  Some representations have metastable lattice defects (centre-flipped links for SU(2) in `fund ⊕ adj`; non-central
  ones already for the irreducible spin-3/2 representation of SU(2)); no clause depends on avoiding them, and the
  defining representations of SU(N) and Sp(N) are the standard choice. The chosen representation must see every
  automorphism (`TraceSeesAutomorphisms`); such a representation exists for every compact connected simple group
  (Out acts faithfully on the Dynkin diagram: SU(N): the defining one; Spin(4k+2): a half-spin; Spin(4k): `S₊ ⊕ V`;
  Spin(8): `S₊ ⊕ 2V`; E₆: `27`; Out = 1: any) [argued, not formalized]. Residual (as in v5): the algebra generated
  by the traces in one representation need not be all gauge-invariant functions (junction or ε-type invariants);
  without a symmetry behind it this is not expected to split off a sector.
* The amplitude `3 dim g / π⁴` is the value for the Ward-normalized trace; it was rechecked three times in
  independent reviews, including the convention for `σ`, the trace form and `r` vs `r/2`.
* The spins of the fields are the Lorentz action on labels (W2), not listed field by field; `Tij` is not required
  to transform as a tensor (only its trace is required to be a scalar); the operator content (which local
  polynomials in `F`) is not stated; the coefficient freedom in B (arbitrary sequences) is wide and argued harmless
  only because A and C pin down normalizations.
* `WardRotation` asserts that `s ↦ S(ρ_s · B, q)` is differentiable for every label `B`: a regularity demand on the
  label space that v5 did not make. It holds when every label lies in a finite-dimensional Lorentz multiplet (all
  local fields of Yang–Mills of bounded dimension; `closed` only adds such fields).
* Universality (independence of the lattice details) and uniqueness of the theory are not asked: the problem asks
  for existence. In particular a construction along ONE strictly refining spacing sequence with bounded ratios
  counts; the prover chooses it (e.g. only powers of 2, or only even `D N`), and convergence along other spacings is
  not asked. No mechanism is known by which this admits a theory that is not Yang–Mills.
* The θ angle is fixed by B (Wilson action); a θ ≠ 0 theory would need a different origin clause. -/
set_option autoImplicit false
noncomputable section
namespace YangMills
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators ContDiff

/-! ## The witness -/

/-- A candidate theory: a Wightman theory, the Euclidean (Schwinger) functions of its fields at points of
`Points n` (meaningful at distinct points), and their analytic continuation in the times. -/
structure QFTCandidate where
  H : HilbertSpace
  labels : FieldLabels
  theory : WightmanTheory H labels
  schwinger {n : ℕ} : (Fin n → labels.carrier) → Points n → ℂ
  continuation {n : ℕ} : (Fin n → labels.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ

namespace QFTCandidate
variable (T : QFTCandidate)

/-- The Euclidean function at a list of points. -/
def schwingerAt {n : ℕ} (a : Fin n → T.labels.carrier) (x : Fin n → Spacetime) : ℂ :=
  T.schwinger a (WithLp.toLp 2 x)

/-! ## Part A: a relativistic quantum field theory -/

/-- W0–W3, faithful fields, and Euclidean functions that are the analytic continuation of this theory's Wightman
functions. -/
structure QFTAxioms : Prop where
  wightman : T.theory.Axioms
  faithful : T.theory.fields.Faithful
  multilinear {n : ℕ} (x : Points n) (hx : x ∈ WilsonFamily.separated n) (a : Fin n → T.labels.carrier)
      (k : Fin n) : IsLinearMap ℂ (fun b : T.labels.carrier => T.schwinger (update a k b) x)
  symmetric {n : ℕ} (a : Fin n → T.labels.carrier) (x : Points n) (hx : x ∈ WilsonFamily.separated n)
      (π : Equiv.Perm (Fin n)) : T.schwinger (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = T.schwinger a x
  smooth {n : ℕ} (a : Fin n → T.labels.carrier) :
    ContDiffOn ℝ ∞ (T.schwinger a) (WilsonFamily.separated n)
  analytic {n : ℕ} (a : Fin n → T.labels.carrier) (space : Fin n → Space) :
    DifferentiableOn ℂ (fun z => T.continuation a z space) (Continuation.orderedTube n)
  /-- Joint regularity: the continuation is jointly continuous in the complex times and the spatial points.
  Without it and `continuationBound`, `analytic` constrains `C(z, s)` only slice by slice in `s`, and the
  Euclidean functions would not be known to be determined by the Wightman functions. Every Wightman theory has
  this (forward-tube analyticity). -/
  continuationContinuous {n : ℕ} (a : Fin n → T.labels.carrier) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => T.continuation a p.1 p.2)
      (Continuation.orderedTube n ×ˢ Set.univ)
  /-- Polynomial growth, uniform for imaginary heights in a compact set of strictly increasing heights (as in
  the upstream challenge's `forwardAnalyticity`). -/
  continuationBound {n : ℕ} (a : Fin n → T.labels.carrier) (K : Set (Fin n → ℝ)) :
    IsCompact K → (∀ h ∈ K, StrictMono h) →
    ∃ (C : ℝ) (N : ℕ), ∀ (t : Fin n → ℝ), ∀ h ∈ K, ∀ s : Fin n → Space,
      ‖T.continuation a (fun k => (t k : ℂ) + (h k : ℂ) * Complex.I) s‖ ≤ C * (1 + ‖t‖ + ‖s‖) ^ N
  root {n : ℕ} (a : Fin n → T.labels.carrier) (x : Points n) (h : StrictMono fun i => time (x i)) :
    T.continuation a (Continuation.imaginaryTimes x) (Continuation.spatialPoints x) = T.schwinger a x
  boundaryIntegrable {n : ℕ} (a : Fin n → T.labels.carrier) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → TestFunction) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    Integrable (fun x : Points n => T.continuation a (Continuation.complexShift r height x)
        (Continuation.spatialPoints x) * Continuation.tensorTest tests x)
  boundary {n : ℕ} (a : Fin n → T.labels.carrier) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → TestFunction) :
    Tendsto (fun r => ∫ x : Points n, T.continuation a (Continuation.complexShift r height x)
        (Continuation.spatialPoints x) * Continuation.tensorTest tests x) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation a tests))

/-! ## Part C: the stress tensor, the short-distance law, interaction -/

/-- `Tij` obeys the translation Ward identity with sign `σ`:
`Σᵢ ∫ ∂ᵢχ(y) ⟨Tᵢⱼ(y) B(x₀) q(xs)⟩ dy = σ ∂ⱼ^{x₀} ⟨B(x₀) q(xs)⟩` for every smooth compactly supported `χ` equal to
`1` near `x₀` and `0` near each `xs k`. -/
def WardTranslation (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ) : Prop :=
  ∀ (n : ℕ) (B : T.labels.carrier) (q : Fin n → T.labels.carrier) (x₀ : Spacetime) (xs : Fin n → Spacetime)
    (j : Axis) (χ : Spacetime → ℝ),
    Injective (Fin.cons x₀ xs : Fin (n+1) → Spacetime) → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ y in 𝓝 x₀, χ y = 1) → (∀ k, ∀ᶠ y in 𝓝 (xs k), χ y = 0) →
    ∑ i, ∫ y, ((fderiv ℝ χ y (EuclideanSpace.single i 1) : ℝ) : ℂ) *
        T.schwingerAt (Fin.cons (Tij i j) (Fin.cons B q)) (Fin.cons y (Fin.cons x₀ xs))
      = (σ : ℂ) * fderiv ℝ (fun z => T.schwingerAt (Fin.cons B q) (Fin.cons z xs)) x₀ (EuclideanSpace.single j 1)

/-- The one-parameter Lorentz motion in the plane of a spatial axis `a` and an axis `b ≠ a`: the rotation by angle
`s` (`x_a ↦ cos s x_a + sin s x_b`, `x_b ↦ −sin s x_a + cos s x_b`) if `b` is spatial, the boost of rapidity `s`
(`x_a ↦ cosh s x_a + sinh s x_b`, `x_b ↦ sinh s x_a + cosh s x_b`) if `b = timeAxis`. -/
def _root_.YangMills.planeMotion (a b : Axis) (s : ℝ) (x : Spacetime) : Spacetime :=
  WithLp.toLp 2 fun c =>
    if c = a then
      (if b = timeAxis then Real.cosh s else Real.cos s) * x a +
        (if b = timeAxis then Real.sinh s else Real.sin s) * x b
    else if c = b then
      (if b = timeAxis then Real.sinh s else -Real.sin s) * x a +
        (if b = timeAxis then Real.cosh s else Real.cos s) * x b
    else x c

/-- The rotation-current flux around `x₀`:
`Σᵢ ∫ ∂ᵢχ(y) [(y − x₀)_b ⟨Tᵢₐ(y) B(x₀) q(xs)⟩ − (y − x₀)_a ⟨Tᵢ_b(y) B(x₀) q(xs)⟩] dy`. -/
def rotationFlux (Tij : Axis → Axis → T.labels.carrier) {n : ℕ} (B : T.labels.carrier)
    (q : Fin n → T.labels.carrier) (x₀ : Spacetime) (xs : Fin n → Spacetime) (a b : Axis) (χ : Spacetime → ℝ) : ℂ :=
  ∑ i, ∫ y, ((fderiv ℝ χ y (EuclideanSpace.single i 1) : ℝ) : ℂ) *
    (((y b - x₀ b : ℝ) : ℂ) * T.schwingerAt (Fin.cons (Tij i a) (Fin.cons B q)) (Fin.cons y (Fin.cons x₀ xs)) -
      ((y a - x₀ a : ℝ) : ℂ) * T.schwingerAt (Fin.cons (Tij i b) (Fin.cons B q)) (Fin.cons y (Fin.cons x₀ xs)))

/-- `Tij` obeys the rotation Ward identity with sign `σ` (the sign of `WardTranslation`): for every plane `(a, b)`
(`a` spatial) and every family `ρ` of symmetries acting as `planeMotion a b`, the derivative of the Lorentz action
on the label of `B` is `T`'s rotation flux around `x₀`, times `σ` (rotations) or `κ σ` (boosts, `κ = i`; `−i`
admitted). With `WardTranslation` this says that `T` generates the Lorentz transformations of every field. -/
def WardRotation (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ) : Prop :=
  ∃ κ : ℂ, (κ = Complex.I ∨ κ = -Complex.I) ∧
  ∀ (n : ℕ) (B : T.labels.carrier) (q : Fin n → T.labels.carrier) (x₀ : Spacetime) (xs : Fin n → Spacetime)
    (a b : Axis) (ρ : ℝ → T.theory.poincare.Symmetry) (χ : Spacetime → ℝ),
    a ≠ timeAxis → a ≠ b →
    (∀ s, (T.theory.poincare.coordinates (ρ s)).2 = 0 ∧
      ∀ x, (T.theory.poincare.coordinates (ρ s)).1.val.val x = planeMotion a b s x) →
    Injective (Fin.cons x₀ xs : Fin (n+1) → Spacetime) → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ y in 𝓝 x₀, χ y = 1) → (∀ k, ∀ᶠ y in 𝓝 (xs k), χ y = 0) →
    HasDerivAt (fun s : ℝ => T.schwingerAt (Fin.cons (T.theory.poincare.onLabels (ρ s) B) q) (Fin.cons x₀ xs))
      ((if b = timeAxis then κ else 1) * (σ : ℂ) * T.rotationFlux Tij B q x₀ xs a b χ) 0

/-- Correlation of Wick polynomials (one per slot, possibly different) of `k` generalized free fields with
two-point functions `W`. -/
def wickCorrelationOf {k : ℕ} (W : Fin k → Fin k → Spacetime → ℂ) {n : ℕ} (P : Fin n → WickPolynomial k)
    (y : Fin n → Spacetime) : ℂ :=
  ∑ j : (i : Fin n) → Fin (P i).J, (∏ i, (P i).coeff (j i)) * wickMonomials k W (fun i => (P i).mono (j i)) y

/-- The theory is not a Wick theory of finitely many generalized free fields: no finite family of Gaussian fields
(two-point functions `W`, arbitrary) and no assignment of a Wick polynomial to each field reproduces all the
Euclidean functions (every word of fields) at distinct points. -/
def NotWickTheory : Prop :=
  ¬ ∃ (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) (P : T.labels.carrier → WickPolynomial k),
    ∀ (n : ℕ) (a : Fin n → T.labels.carrier) (y : Fin n → Spacetime), Injective y →
      T.schwingerAt a y = wickCorrelationOf W (fun i => P (a i)) y

/-- The inversion tensor `I_ij(e_t) = δ_ij − 2 δ_it δ_jt` for the unit vector along the time axis. -/
def _root_.YangMills.ShortDistance.inversionAlongTime (i j : Axis) : ℝ :=
  if i = j then (if i = timeAxis then -1 else 1) else 0

/-- Kronecker delta. -/
def _root_.YangMills.ShortDistance.kronecker (i j : Axis) : ℝ := if i = j then 1 else 0

/-- The spin-2 structure `I_{ij,kl}(e_t) = ½(I_ik I_jl + I_il I_jk) − ¼ δ_ij δ_kl` of a conserved, traceless
stress tensor's two-point function, for two points on the time axis. -/
def _root_.YangMills.ShortDistance.ttStructure (i j k l : Axis) : ℝ :=
  (ShortDistance.inversionAlongTime i k * ShortDistance.inversionAlongTime j l
      + ShortDistance.inversionAlongTime i l * ShortDistance.inversionAlongTime j k) / 2
    - ShortDistance.kronecker i j * ShortDistance.kronecker k l / 4

/-- The connected two-point function of two fields `A` (at `−r/2`) and `B` (at `r/2`) on the time axis. -/
def connectedPair (A B : T.labels.carrier) (r : ℝ) : ℂ :=
  T.schwinger ![A, B] (timeAxisPair r) -
    T.schwingerAt (fun _ : Fin 1 => A) (fun _ => 0) * T.schwingerAt (fun _ : Fin 1 => B) (fun _ => 0)

/-- The next-to-leading trace law with leading amplitude `A` and log-coefficient `a`:
`(L / log L) (r⁸ L² ⟨ΘΘ⟩_c − A) → a A`, `L = log(1/r)`. -/
def TraceLawNextOrder (Θ : T.labels.carrier) (A a : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (Real.log r⁻¹ / Real.log (Real.log r⁻¹)) •
      ((r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair Θ Θ r - ((A : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 ((a * A : ℝ) : ℂ))

/-- Part C: a symmetric stress tensor `Tij` with the translation and rotation Ward identities (sign `σ = ±1`),
whose trace
`Θ = Σᵢ Tᵢᵢ` has the short-distance law `r⁸ log²(1/r) · ⟨Θ(-r/2) Θ(r/2)⟩_conn → 3 dim g / π⁴` as `r → 0⁺`, is
Hermitian and is invariant under the Poincaré group; the theory is not a Wick theory of finitely many generalized
free fields; the full two-point function of `Tij` has the free-gluon short-distance law
`r⁸ ⟨T_ij(-r/2) T_kl(r/2)⟩_conn → (4 dim g / π⁴) I_{ij,kl}(e_t)`, and the trace law holds to next-to-leading order
with coefficient `−102/121` (`TraceLawNextOrder`). -/
def StressAndInteraction (g : GaugeGroup) : Prop :=
  ∃ (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
    T.WardTranslation Tij σ ∧
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r) (𝓝[>] 0)
      (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) ∧
    T.NotWickTheory ∧
    -- the trace is Hermitian and a Lorentz scalar
    T.theory.adjointLabel (∑ i, Tij i i) = ∑ i, Tij i i ∧
    (∀ s : T.theory.poincare.Symmetry, T.theory.poincare.onLabels s (∑ i, Tij i i) = ∑ i, Tij i i) ∧
    -- the full stress-tensor two-point function at short distance: `dim g` free gluons, `C_T = 4/π⁴` each,
    -- no logarithm (the stress tensor is not renormalized)
    (∀ i j k l : Axis, Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij i j) (Tij k l) r) (𝓝[>] 0)
      (𝓝 ((4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * ShortDistance.ttStructure i j k l : ℝ) : ℂ))) ∧
    -- the next term of the trace law, fixed by the two-loop β-function: `−b₁/b₀² = −102/121`
    T.TraceLawNextOrder (∑ i, Tij i i) (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121)) ∧
    -- `T` generates the Lorentz transformations of the fields (orbital part: the translation identity; spin part:
    -- the Lorentz action on labels of Part A)
    T.WardRotation Tij σ

/-- The mass gap: no energy-momentum spectrum with `0 < p²  < m²` other than the vacuum at `p = 0`. -/
def MassGap : Prop :=
  ∃ m : ℝ, 0 < m ∧ T.theory.energyMomentum.projection {q | q ≠ 0 ∧ minkowskiSquare q < m ^ 2} = 0

end QFTCandidate

/-! ## Part B: the continuum limit of Wilson lattice gauge theory for `g` -/

/-! ### The lattice Osterwalder–Seiler conjugate of a loop polynomial -/

namespace LoopPolynomial

/-- The reverse of a lattice path: the steps in reverse order, each traversed backwards (its holonomy is the
inverse). -/
def pathRev (γ : List (Axis × Bool)) : List (Axis × Bool) := γ.reverse.map fun s => (s.1, !s.2)

/-- The time flip of a lattice path: every step along the time axis changes direction (`t ↦ -t`). -/
def timeFlip (γ : List (Axis × Bool)) : List (Axis × Bool) :=
  γ.map fun s => (s.1, if s.1 = timeAxis then !s.2 else s.2)

theorem displacement_append (γ δ : List (Axis × Bool)) :
    displacement (γ ++ δ) = displacement γ + displacement δ := by
  induction γ with
  | nil => simp [displacement]
  | cons s rest ih => obtain ⟨i, b⟩ := s; simp [displacement, ih, add_assoc]

theorem displacement_pathRev (γ : List (Axis × Bool)) : displacement (pathRev γ) = -displacement γ := by
  induction γ with
  | nil => simp [displacement, pathRev]
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    have h : pathRev ((i, b) :: rest) = pathRev rest ++ [(i, !b)] := by simp [pathRev]
    rw [h, displacement_append, ih]
    cases b <;> simp [displacement]

/-- The time flip negates the time component of the displacement. -/
theorem displacement_timeFlip (γ : List (Axis × Bool)) (a : Axis) :
    displacement (timeFlip γ) a = if a = timeAxis then -displacement γ a else displacement γ a := by
  induction γ with
  | nil => simp [displacement, timeFlip]
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    have ih' : displacement (timeFlip rest) a = if a = timeAxis then -displacement rest a else displacement rest a :=
      ih
    simp only [timeFlip, List.map_cons] at ih' ⊢
    simp only [displacement, Pi.add_apply]
    rw [show displacement (List.map (fun s => (s.1, if s.1 = timeAxis then !s.2 else s.2)) rest) a =
      displacement (timeFlip rest) a from rfl, ih]
    by_cases hi : i = timeAxis
    · subst hi
      by_cases ha : a = timeAxis
      · subst ha; cases b <;> simp <;> ring
      · cases b <;> simp [ha]
    · by_cases ha : a = timeAxis
      · subst ha
        cases b <;> simp [hi]
      · cases b <;> simp [hi, ha]

theorem timeFlip_closed {γ : List (Axis × Bool)} (hγ : displacement γ = 0) : displacement (timeFlip γ) = 0 := by
  funext a; rw [displacement_timeFlip, hγ]; simp

/-- **The lattice OS conjugate of a loop polynomial**: every loop time-flipped and reversed, the terms unchanged.
With the complex-conjugated coefficients `c̄` it evaluates at `(U, x)` to `conj (P_c (θU, θx))`, where `θ` is the
time reflection of sites and links (Osterwalder–Seiler's `Θ`; `Controls.ClosedOF.eval_osConj`). -/
def osConj (P : LoopPolynomial) : LoopPolynomial where
  terms := P.terms
  loops t := (P.loops t).map fun γ => pathRev (timeFlip γ)
  closed t γ hγ := by
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hγ
    rw [displacement_pathRev, timeFlip_closed (P.closed t δ hδ), neg_zero]

end LoopPolynomial

namespace WilsonFamily

/-- Convergence in order `o` of ONE word `v` of insertions to the function `w`: the clause of `Converges id`
(`torusFirst`) or of `ConvergesVolumeFirst` (`volumeFirst`) for this `n` and `v` only. `ConvergesIn o U` gives it
for every word, with `w = U v` (`Controls.ClosedOF.convergesWordIn_of_convergesIn`). -/
def ConvergesWordIn {g : GaugeGroup} (C : WilsonFamily g) (o : LimitOrder) {n : ℕ} (v : Fin n → C.Token)
    (w : Points n → ℂ) : Prop :=
  match o with
  | .torusFirst => ∀ t : SeparatedTest n,
      (∀ᶠ k : ℕ in atTop, C.suitable k t) ∧ ∃ row : ℕ → ℂ,
      (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
      Tendsto row atTop (𝓝 (∫ x, t x * w x))
  | .volumeFirst => ∀ t : SeparatedTest n,
      (∀ᶠ p : ℕ in atTop, C.suitable p t) ∧ ∃ col : ℕ → ℂ,
      (∀ N, Tendsto (fun p => C.smear N p v t) atTop (𝓝 (col N))) ∧
      Tendsto col atTop (𝓝 (∫ x, t x * w x))

end WilsonFamily

/-- Lattice data realizing `T`: spacings `1/denominator N` (strictly refining, bounded ratios), couplings
`beta N p` (with a volume limit, uniform in `N`), the Haar measure, and for each field of a spanning family a
Wilson-loop polynomial at a fixed stencil with coefficients `coeff N p`. -/
structure WilsonLatticeOrigin (g : GaugeGroup) (T : QFTCandidate) where
  denominator : ℕ → ℕ+
  denominatorStrict : StrictMono fun N => (denominator N).val
  ratio : ∃ B : ℕ, ∀ N, (denominator (N + 1)).val ≤ B * (denominator N).val
  beta : ℕ → ℕ → ℝ
  betaVolume : ∃ βinf : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p, P ≤ p → ∀ N, |beta N p - βinf N| ≤ ε
  haar : Measure g.image
  probability : IsProbabilityMeasure haar
  invariantHaar : haar.IsHaarMeasure
  Index : Type
  field : Index → T.labels.carrier
  loops : Index → LoopPolynomial
  coeff : (N p : ℕ) → (i : Index) → Fin (loops i).terms → ℂ

namespace WilsonLatticeOrigin
variable {g : GaugeGroup} {T : QFTCandidate} (R : WilsonLatticeOrigin g T)

/-- A Wilson family from lattice data: torus of side `(p+1) · den N` at spacing `1/den N`, coupling `β N p`,
the insertion of token `t` the loop polynomial `P t` with coefficients `coeff N p t`. -/
def wilson (den : ℕ → ℕ+) (hden : StrictMono fun N => (den N).val) (beta : ℕ → ℕ → ℝ)
    (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure)
    (Tok : Type) (P : Tok → LoopPolynomial) (coeff : (N p : ℕ) → (t : Tok) → Fin (P t).terms → ℂ) :
    WilsonFamily g where
  period p := ⟨p + 1, Nat.succ_pos p⟩
  denominator := den
  periodStrict := by
    intro a b h
    show a + 1 < b + 1
    omega
  denominatorStrict := hden
  beta := beta
  haar := haar
  probability := hp
  invariantHaar := hh
  Token := Tok
  insertion N p t x U := (P t).eval (coeff N p t) U x

/-- The Wilson family of the realization. -/
def family : WilsonFamily g :=
  wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar R.Index R.loops R.coeff

/-- The loop polynomial `P` alone (one token), with coefficients `c N`. -/
def single (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) : WilsonFamily g :=
  wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar Unit (fun _ => P)
    (fun N _ _ => c N)

/-- The loop polynomial `P` alone, with coefficients `c N p` that may depend on the volume. -/
def singleVol (P : LoopPolynomial) (c : (N p : ℕ) → Fin P.terms → ℂ) : WilsonFamily g :=
  wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar Unit (fun _ => P)
    (fun N p _ => c N p)

/-- The family with one more insertion (token `none`): the loop polynomial `P` with coefficients `c N p`. -/
def extendedVol (P : LoopPolynomial) (c : (N p : ℕ) → Fin P.terms → ℂ) : WilsonFamily g :=
  wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar (Option R.Index)
    (fun o => o.elim P R.loops)
    (fun N p o => match o with
      | none => c N p
      | some i => R.coeff N p i)

/-- The loop polynomial `P` (token `true`, coefficients `c N`) together with its lattice OS conjugate
(token `false`: `P.osConj`, coefficients `conj (c N)`). Its two-point word `![false, true]` is the reflection
pairing of `P`. -/
def osPair (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) : WilsonFamily g :=
  wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar Bool
    (fun b => bif b then P else P.osConj)
    (fun N _ b => match b with
      | true => c N
      | false => fun k => starRingEnd ℂ (c N k))

/-- Part B in a fixed order of limits `o`: the fields span, the coupling runs with the two-loop law (so `β → ∞`),
every Euclidean function is the lattice limit in the order `o` (`torusFirst`: mesh first on each fixed torus, then
every volume; `volumeFirst`: every volume at each spacing first, then every spacing), and the field content is
complete IN THE SAME ORDER: any loop polynomial whose own correlations converge in order `o`, for some
spacing-dependent coefficients `c`, and whose reflection pairing (the two-point function of `(P.osConj, c̄)` with
`(P, c)`) converges in order `o` too, is one of the theory's fields `ℓ`: for some coefficients `c'` (possibly
volume-dependent, to undo sign conventions of the realization; in the volume-first order the volume dependence is
inert: only the infinite-volume limit at each spacing counts) with the same own correlations in order `o`, the
polynomial joined to the given fields converges in order `o` to the theory's correlations with `ℓ`. The
hypothesis does not mention the realization's fields, so they cannot void it (a form asking for joint
convergence with the given fields could be voided by a C-odd field whose sign alternates with the volume); the
reflection pairing involves only `P` and its own conjugate, and it is blind to signs and phases of `c`. One
order serves all clauses: a prover cannot use one order for the fields and the other for `closed`. -/
structure ValidIn (o : LimitOrder) : Prop where
  spans : Submodule.span ℂ (Set.range R.field) = ⊤
  twoLoop : TwoLoopRunning R.family
  converges : R.family.ConvergesIn o (fun v => T.schwinger (R.field ∘ v))
  closed : ∀ (P : LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) (U : {n : ℕ} → (Fin n → Unit) → Points n → ℂ),
    (R.single P c).ConvergesIn o U →
    (∃ w : Points 2 → ℂ, (R.osPair P c).ConvergesWordIn o ![false, true] w) →
    ∃ (ℓ : T.labels.carrier) (c' : (N p : ℕ) → Fin P.terms → ℂ),
      (R.singleVol P c').ConvergesIn o U ∧
      (R.extendedVol P c').ConvergesIn o (fun v => T.schwinger (fun k => (v k).elim ℓ R.field))

/-- Part B: valid in one of the two orders of limits (Jaffe–Witten fix no order). -/
def Valid : Prop := ∃ o : LimitOrder, R.ValidIn o

end WilsonLatticeOrigin

/-! ## The clause and the problem -/

/-- The trace of the representation `g'` sees every automorphism: every continuous automorphism of `g'.image` that
preserves the trace is inner. Then no global symmetry of the Wilson measure fixes every loop polynomial except gauge
transformations, so Part B's `closed` sees every sector. (Fails for SU(3) in `3 ⊕ 3̄`, where charge conjugation is
a trace-preserving outer automorphism.) -/
def GaugeGroup.TraceSeesAutomorphisms (g' : GaugeGroup) : Prop :=
  ∀ φ : g'.image ≃ₜ* g'.image, (∀ u : g'.image, (φ u).1.1.trace = u.1.1.trace) →
    ∃ h : g'.image, ∀ u : g'.image, φ u = h * u * h⁻¹

/-- **`T` is quantum Yang–Mills theory for `g`** (reached as the continuum limit of Wilson's lattice gauge
theory): Parts A, B and C. Part B may use any faithful unitary representation of the group whose trace sees every
automorphism: a gauge group `g'` isomorphic to `g` as a topological group (`g.image ≃ₜ* g'.image`) with
`g'.TraceSeesAutomorphisms`, whose Wilson action, Haar measure and one-loop slope (`TwoLoopRunning`, in `g'`'s trace
form) are used. -/
structure IsYangMills (g : GaugeGroup) (T : QFTCandidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ g' : GaugeGroup, Nonempty (g.image ≃ₜ* g'.image) ∧ g'.TraceSeesAutomorphisms ∧
    ∃ R : WilsonLatticeOrigin g' T, R.Valid
  physics : T.StressAndInteraction g

/-- **The Millennium problem, as formalized here.** For every gauge group with simple Lie algebra that is
connected, there is a candidate theory that is quantum Yang–Mills theory for it and has a mass gap. The clause
depends on `g` only up to isomorphism (Part B chooses the representation), so this is one obligation per compact
connected simple group, as in Jaffe–Witten. -/
def MillenniumYangMills : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : QFTCandidate, IsYangMills g T ∧ T.MassGap

end YangMills
