# Our Lean work vs. two external libraries: OS reconstruction (Xi Yin) and lgt (Douglas)

Written 2026-11-13, by reading only. No Lean was run, no VM was used, and nothing was fetched from the network.
Every claim about a definition cites file:line. Paths:

* **ours** is relative to the working repository's root [path redacted]. The statement files are `decouple/` and the lattice files are
  `lattice/`. Both use Lean 4.32.0 and Mathlib `81a5d257` (`decouple/lean-toolchain`, `decouple/lakefile.toml`).
* **OS** is relative to the root of the OSReconstruction checkout (`os-reconstruction/`), local commit `32feb1f`.
* **LGT** is relative to the root of the lgt checkout, local commit `b8793cc`.

Caveat: `decouple/IsYangMills.lean` has never been compiled (`IsYangMills.lean:5-6`). Its clauses are compared here as
written.

---

## 1. Part A (`QFTAxioms`) vs. their OS specification

### 1.0 The objects are different

| | ours | OS |
|---|---|---|
| fields | operator-valued: `FieldSystem.field : Labels →ₗ TestFunction →ₗ (domain →ₗ domain)` (`PublicTheory.lean:105-109`), many fields, indexed by a complex vector space of labels | none. There is one scalar field, and only its n-point distributions `W n : SchwartzNPoint d n → ℂ` (`Specification/Wightman.lean:196-198`) |
| Hilbert space, vacuum | in the data: `HilbertSpace`, `vacuum` (`PublicTheory.lean:79-83, 107`) | none in the output. `WightmanQFT` (`Wightman/WightmanAxioms.lean:155`) is defined but nothing constructs it, and "Operator/GNS reconstruction is not an endpoint" (`README.md:56`) |
| energy–momentum | a projection-valued measure tied to the translations (`PublicTheory.lean:180-201`, `W0.spectralRepresentation` `:271-273`, `positiveEnergy` `:274-275`) | a support condition on reduced distributions (`spectralSupport`, `verification/comparator/Definitions.lean:133-139`; production `Wightman/SpectralCondition.lean:1147-1159`) |
| Euclidean data | `schwinger : (Fin n → labels) → Points n → ℂ`, POINTWISE, used at distinct points (`IsYangMills.lean:104`, `smooth` `:125-126`) | `S n : ZeroDiagonalSchwartz d n → ℂ`, a DISTRIBUTION on Schwartz tests vanishing to infinite order on all diagonals (`Specification.lean:52-68`; `Definitions.lean:221-256, 272`) |
| analytic continuation | `continuation : labels → (Fin n → ℂ) → (Fin n → Space) → ℂ`: complex TIMES only, real spatial points (`IsYangMills.lean:105`) | `F : (Fin n → Fin (d+1) → ℂ) → ℂ`: all coordinates complex (`Specification.lean:190-208`) |
| primary data | the Wightman theory (operators), with Euclidean functions attached to it | the Euclidean data (OS axioms), with the Wightman functions derived from them by a theorem |

So our Part A is "a Wightman operator theory plus the statement that its Euclidean functions are given functions".
Their package has "Euclidean distributions satisfying OS E0–E4 plus a growth bound ⟹ Wightman distributions".
The two meet only in the Wick-rotation link: our `analytic`/`root`/`boundary` and their `IsWickRotationPair`.

### 1.1 Our W0–W3 vs. their Wightman output record

Their record: `WightmanFunctions` (`Specification/Wightman.lean:196-257`), audit copy `Wightman`
(`Definitions.lean:194-208`). To compare the two, fix one label `ℓ` and set
`W_n(f₁⊗…⊗f_n) := vacuumExpectation (fun _ => ℓ) f` (`PublicTheory.lean:121-124`).

| their clause | our counterpart | relation |
|---|---|---|
| `linear`, `tempered`: `W n` is a continuous linear functional on all of `SchwartzNPoint` (`Wightman.lean:198-202`) | `field` is ℂ-linear in the test (`PublicTheory.lean:108-109`), and `DomainAxioms.tempered` makes `f ↦ φ(f)ψ` continuous for each state (`:132-133`) | **ours weaker as stated.** Ours gives a separately continuous multilinear form on product tests. Extending it to a continuous functional on `S(ℝ^{4n})` is the Schwartz kernel theorem, which is not in Mathlib. gaussian-field has pieces of it (`gaussian-field/SchwartzNuclear/NuclearExtension.lean:200, 268, 317`) |
| `normalized`: `W 0 f = f 0` (`:150-151`) | `‖vacuum‖ = 1` (`PublicTheory.lean:128`) | equivalent |
| `translation_invariant` (`:39-45`) | W2 `vacuumInvariant` + `fieldCovariance` on pure translations (`PublicTheory.lean:297-308`) | ours implies theirs |
| `lorentz_covariant`: SCALAR invariance under `SO⁺(1,d)` (`:57-64`; `Definitions.lean:53-55, 86-88`) | W2 with `onLabels` (`PublicTheory.lean:225, 287-308`): covariance with a linear action on labels | **ours more general** (spin). For `ℓ` with `onLabels g ℓ = ℓ` on Lorentz elements, ours implies theirs. Our Part A/C do NOT force any label, `Θ` included, to be a scalar (see 1.4) |
| `spectrum_condition`: holomorphic on their forward tube, polynomially bounded on compact sets of imaginary parts, boundary values in all forward directions on full Schwartz tests (`SpectralCondition.lean:1166-1185`; `Definitions.lean:141-152`) | none at the Wightman level. Part A's `analytic`/`boundary` give only a time-only slice (1.3) | ours implies theirs only through the standard theorem "spectrum ⟹ tube analyticity" (Laplace transform of the PVM). That theorem is not formalized in either library for this input |
| `spectral_support`: the reduced distribution `w` has `ŵ` supported in `C̄₊ⁿ` (`Definitions.lean:133-139`) | `positiveEnergy`: `E(forwardConeᶜ) = 0` (`PublicTheory.lean:274-275`), with `spectralRepresentation` (`:271-273`) | **ours stronger** (operator form). Ours ⟹ theirs is standard (vector-valued Fourier analysis) but unformalized. Conventions agree (1.5, 2) |
| `locally_commutative`: ADJACENT swap, `f` vanishing unless `x_i − x_{i+1}` is spacelike (`:81-91`) | W3 on PRODUCT tests with spacelike-separated closed supports (`PublicTheory.lean:145-157`) | ours ⟹ theirs by density of product tests in tests supported in the open spacelike region. Theirs uses `f x ≠ 0` (open support), so as a conclusion it is slightly stronger. Standard, unformalized |
| `positive_definite` (`:146-147`) | automatic: `vacuumExpectation` is an inner product in `H` (`PublicTheory.lean:121-124`) | ours ⟹ theirs (via the kernel-theorem extension) |
| `hermitian`: `W n g = conj (W n f)` with arguments reversed (`:184-186`) | `AdjointAxiom` with `adjointLabel` (`PublicTheory.lean:136-141`) | ours more general (non-Hermitian fields). For `adjointLabel ℓ = ℓ` it gives theirs |
| `cluster` (`:240-245`) | `W0.uniqueVacuum` (`PublicTheory.lean:276-278`) | ours ⟹ theirs by the standard "unique vacuum + spectrum ⟹ cluster" theorem (Streater–Wightman 3-5), unformalized |
| — | `cyclicVacuum`, `denseDomain` (`PublicTheory.lean:129-131`), `Faithful` (`:159-161`; `QFTAxioms.faithful`, `IsYangMills.lean:120`), the PVM, the unitary Poincaré representation on states | **only ours.** In their framework these come from GNS, which they do not do |

### 1.2 The Euclidean side: our `QFTAxioms` vs. their `OsterwalderSchraderAxioms`

Theirs: `Specification.lean:52-135`, audit copy `Definitions.lean:300-328`. Our Part A (`IsYangMills.lean:118-135`)
has NO Euclidean axioms of its own. Each OS axiom holds for our `schwinger` only as a consequence of W0–W3 and the
link clauses.

| OS clause | our clause | relation |
|---|---|---|
| E0 tempered and linear on `°S` (`Specification.lean:66-68`) | `smooth`: `ContDiffOn ℝ ∞` on the separated set (`IsYangMills.lean:125-126`). No bound at the diagonal or at infinity | **different objects.** Ours is pointwise and smooth, which is stronger locally. It has no growth bound, so it does not by itself define a distribution on `°S`: a smooth function with `exp(1/|x−y|)` blow-up does not pair with `°S`. For a Wightman theory both properties hold (real analyticity at non-coincident Euclidean points via BHW/Jost, plus temperedness) |
| E0 reality (`:75-77`) | none | derivable from `AdjointAxiom` + `boundary`, for Hermitian labels only |
| E1 translation, `SO(d+1)` rotation (`:80-93`) | none for `schwinger` | derivable from W2 through the continuation (BHW). Not stated |
| E2 reflection positivity (`:102-105`) | none | derivable from positivity in `H` + `root` |
| E3 symmetry (`:109-112`) | `symmetric`, with labels permuted along (`IsYangMills.lean:123-124`) | equivalent, multi-field version |
| E4 cluster, spatial translations (`:120-135`) | none | derivable from `uniqueVacuum` |
| — | `multilinear` in the labels (`IsYangMills.lean:121-122`) | only ours (their single field has no labels) |
| growth E0′ (`OSArityLinearGrowthCondition`, `Specification.lean:149-160`) | none | see 1.6 |

### 1.3 The Wick-rotation link: ours vs. `IsWickRotationPair`

Theirs: `Specification.lean:190-208` (`wickPair`, `Definitions.lean:350-359`).

| | ours (`IsYangMills.lean:127-135`, `ChallengeSpec.lean:95-115`) | theirs |
|---|---|---|
| domain of holomorphy | `orderedTube n = {z : Fin n → ℂ | Im z strictly increasing}`: times only, spatial points real (`ChallengeSpec.lean:95-96`) | `ForwardTube d n`: `Im z₀ ∈ V₊` and `Im(z_k − z_{k−1}) ∈ V₊`, all coordinates complex (`Wightman/WightmanAxioms.lean:352-356`; `Definitions.lean:76-80`). Its basepoint condition makes it smaller than the usual tube (`Definitions.lean:70-75`) |
| boundary values | along `complexShift r height` only, i.e. purely temporal imaginary directions with `height` strictly increasing, against PRODUCT tests (`ChallengeSpec.lean:99-102, 113-115`) | along every `η` with successive differences in `V₊`, against every full Schwartz test (`Specification.lean:198-204`) |
| Euclidean identity | pointwise at strictly time-ordered points: `continuation (i·t) x⃗ = schwinger x` (`root`, `IsYangMills.lean:129-130`; `imaginaryTimes`, `ChallengeSpec.lean:105-106`) | integrated: `S n f = ∫ F(wick x) f x` for every `f ∈ °S`, over ALL Euclidean configurations (`Specification.lean:206-208`) |
| growth of the continuation | none | compact-height polynomial bound inside `spectrum_condition` (`SpectralCondition.lean:1172-1178`) |
| integrability of the boundary integrand | none (review M2, `notes/isym-attack-2026-11-13.md:163-171`) | none either. The comparator note says integrals are totalized to 0 off integrable integrands, so the same junk-integral convention applies |

**Verdict.** Ours is a weaker analyticity statement: a time-only slice and fewer directions. It is still enough for
uniqueness, because `orderedTube` is connected and `i·{ordered τ}` is a maximal totally real set, so the identity
theorem applies (as the attack note says, `notes/isym-attack-2026-11-13.md:15-18`). Both use the same Wick map
`τ ↦ iτ` on the time coordinate (`ChallengeSpec.lean:105-106` vs. `WightmanAxioms.lean:362-363`) and the same
orientation (imaginary parts increase to the right).

### 1.4 Would "OS axioms + their linear growth (hence `os_to_wightman`)" be a faithful substitute for Part A?

**No, not as is.** The proposal is to replace Part A by: the Euclidean data satisfy `OsterwalderSchraderAxioms 3`
and `OSLinearGrowthCondition 3`, so that `os_to_wightman` (`Wightman/Reconstruction/Main.lean:26-30`) gives
`∃ Wfn, IsWickRotationPair`. Reasons:

1. **One scalar field.** Their records carry one family `S n`/`W n`, with scalar `SO(d+1)`/`SO⁺(1,d)` invariance
   (`Specification.lean:89-93`, `Wightman.lean:57-64`). Part C needs a symmetric tensor `Tij` and its translation
   Ward identity (`IsYangMills.lean:142-149, 170-175`). Part B needs a whole label space: `spans`, and `closed`, which
   says every convergent loop polynomial is a label (`IsYangMills.lean:237-244`). Components of `Tij`, or of
   `F_μν`-type loop polynomials, are not Lorentz scalars, so their Schwinger functions violate E1 as stated. Only a
   multi-component generalization of their records (a finite-dimensional representation of `Spin(4)` /
   `SL(2,ℂ)` on labels) could host Part B and Part C. Their package has no such generalization.
2. **The gap would be on a sub-sector.** Even if we restricted to the one scalar `Θ`, their output would be the
   Wightman functions of `Θ` alone. A mass gap read off them lives on the cyclic subspace of `Θ`, the `0⁺⁺` sector:
   this is exactly the S1 problem that `closed` was added to fix (`IsYangMills.lean:35-37, 50`).
3. **No Hilbert space, operators or PVM.** Our `MassGap` reads `theory.energyMomentum.projection`
   (`IsYangMills.lean:178-179`). Their output has none of these, so the gap must be restated (1.5).
4. **E0′ makes the problem harder than "Wightman".** Their reverse theorem gives OS from Wightman but explicitly not
   E0′ (`README.md:27-29`; `Specification.lean:278-284`; `docs/CONTRACT_CHANGES.md:40-41`). Requiring E0′ therefore
   excludes any Wightman theory whose Schwinger functions violate the arity-linear bound. No one knows whether
   Yang–Mills satisfies it. Jaffe–Witten accept "axioms at least as strong as" Wightman or OS, so OS + E0′ is
   admissible in their sense, but it is a strictly stronger demand than our Part A.
5. **Test functions.** Part B gives limits only against `SeparatedTest n`, the compactly supported smooth functions
   on the separated set (`PublicWilson.lean:59-73, 85-90`). These lie in `°S`, but their E0 needs a continuous
   functional on all of `°S`. Getting there takes a uniform temperedness estimate on the lattice limits, which is a
   new and substantial analytic step.
6. **Hypotheses `Θ` lacks.** E0 reality needs a Hermitian field, and E1 needs a scalar. In `IsYangMills`, neither
   `adjointLabel Θ = Θ` nor `onLabels g Θ = Θ` is required (Part C, `IsYangMills.lean:170-175`). Rung 3d's
   `TraceHermitian` is in `StrongSpec`, not here. A bridge for `Θ` would have to add both.

**Lost by substituting:** multiple fields and the completeness clause, operators, the Hilbert space, the joint PVM
and our `MassGap`, `Faithful`, explicit cyclicity, and non-Hermitian or spinning fields.

**Gained:** the Euclidean axioms are what a lattice construction delivers directly. Reflection positivity is
already proved on the lattice (`lattice/Transfer.lean:825`, `reflection_positivity`; `PLAN.md` §9). A proved theorem
(`os_to_wightman`, comparator-checked against `Definitions.lean`) would then do the reconstruction. Under our Part A
the prover must exhibit the Wightman theory and prove the link themselves, so in practice they need an OS
reconstruction theorem anyway, plus GNS.

**Recommended shape** (section 5): keep Part A, and add a bridge that relates the two specifications.

### 1.5 The mass gap in their framework

Their Wightman record has no spectral measure. The natural restatement is a strengthening of `spectralSupport`
(`Definitions.lean:133-139`). Write `quadratic` for their mostly-plus form (`Definitions.lean:47-48`), and let
`m > 0`. Define

```
massGapSupport m W := ∀ n, ∃ w, Continuous w ∧ IsLinearMap ℂ w ∧
  (∀ f, ∃ g, (∀ ξ, g ξ = reduceBasepoint d n f ξ) ∧ W (n+1) f = w g) ∧
  ∀ φ, (∀ q, φ q ≠ 0 → ∃ k, q k ≠ 0 ∧ ¬ (q k 0 ≥ 0 ∧ quadratic d (q k) ≤ -(m / (2π))²)) → w (fourier d n φ) = 0
```

In words: `ŵ` is supported in `∏_k ({0} ∪ {q⁰ ≥ 0, −q² ≥ (m/2π)²})`. The `2π` appears because their Fourier
transform is `exp(−2πi⟨x,q⟩)` (`Definitions.lean:108-126`), while our `U(a) = ∫ e^{i⟨a,p⟩} dE(p)`
(`PublicTheory.lean:271-273`, Mathlib `charFun`). I checked by hand: with `U(a)φ(x)U(a)⁻¹ = φ(x+a)` (our W2,
`PublicTheory.lean:242-243, 300-308`), `W₂(ξ) = ∫ e^{i⟨ξ,p⟩} dμ(p)` with `ξ = x₂ − x₁`, matching their
`ξ_k = x_{k+1} − x_k` (`Definitions.lean:128-130`). So `ŵ` lives at `q = p/2π` and positive energy maps to `q⁰ ≥ 0`.
This sign check must be redone in Lean, because a slip makes the bridge false.

For a scalar Hermitian `ℓ` whose words are cyclic, our `MassGap` ⟹ `massGapSupport m` for `W` of `ℓ`. The converse
holds only on the cyclic subspace of `ℓ`. The Euclidean form, exponential decay of
`S(f ⊗ τ_t g) − S(f)S(g)` in Euclidean time with a constant depending on `f, g`, gives the same gap on the OS Hilbert
space by the argument of our `gap_of_decay` (`lattice/Transfer.lean:346`), which needs only per-vector constants.
Their unused `SpectralConditionQFT` (`WightmanAxioms.lean:87-110`) is only a quadratic-form proxy for the spectrum
condition and is not connected to their output.

### 1.6 The growth-condition subtlety: does our Part A have an analogous problem?

Theirs: the old fixed-order E0′ forces Schwartz order 0 under normalization
(`OSFixedOrderGrowthCondition.sobolev_index_eq_zero`, `README.md:34-36`). It therefore excludes the massive free
field (`gffOS_no_linearGrowth`, `README.md:40-43`). The corrected arity-linear condition (`Specification.lean:141-160`;
`CONTRACT_CHANGES.md:8-12`) is said to be inhabited by the free field and by a Proca Wick square, but those proofs
are in a private repository (`README.md:43-52`), so we cannot check them. Neither input is inhabited inside the
package (`README.md:33`).

Ours: **no analogous clause.** Part A has no Euclidean growth hypothesis, because the Wightman theory is given
directly. I went through the clauses for a theory like the free field:

* `smooth` holds by BHW/Jost.
* `analytic` holds, because `orderedTube` with real spatial points lies inside the forward tube.
* `root` and `symmetric` hold.
* `boundary` holds: at fixed `r > 0` the continuation is polynomially bounded in the real variables (Vladimirov), so
  the integrand is integrable against product Schwartz tests.
* W0–W3 and `Faithful` hold.

I found no clause that the intended inhabitants violate. The real gap is different: **Part A has no non-trivial
inhabitant in Lean.** Only the trivial theory (`H = ℂ`, `labels = ℂ·1`) is known to pass, on paper
(`IsYangMills.lean:70-71`). Their package has the same status for its inputs. The analogous safeguard would be to
inhabit `QFTAxioms` with the free scalar field: Fock space, about 3–6k lines.

---

## 2. Dimension, signature, time axis and test spaces

| | ours | OS |
|---|---|---|
| spacetime | `EuclideanSpace ℝ (Fin 4)`, an `L²`-normed `PiLp 2` (`PublicTheory.lean:51-55`) | `Fin (d+1) → ℝ`, a plain Pi type with the sup norm (`Wightman/OperatorDistribution.lean:61`; `Definitions.lean:40`). `d ≥ 1` spatial, `[NeZero d]` (`Specification.lean:26`) |
| dimension | fixed: 3+1 | any `d+1`. Use `d = 3` |
| time axis | last coordinate, `timeAxis = Fin.last 3` (`PublicTheory.lean:53`); spatial `i.castSucc` (`:59-60`) | coordinate `0`; spatial `Fin.succ i` (`Definitions.lean:45, 185`) |
| quadratic form | `minkowskiSquare = t² − |x⃗|²`, mostly minus (`PublicTheory.lean:66`) | `quadratic = −x₀² + Σ xᵢ²`, mostly plus (`Definitions.lean:45-48`; `Spacetime/Metric.lean:66-67, 99-100`) |
| spacelike | `minkowskiSquare < 0` (`PublicTheory.lean:68`) | `quadratic > 0` (`Definitions.lean:92`) |
| cones | `forwardCone = {|x⃗| ≤ t}`, closed (`PublicTheory.lean:64`) | `openForwardCone` (`x₀ > 0 ∧ q < 0`) for the tube; `momentumCone` (`q ≤ 0 ∧ x₀ ≥ 0`) for the spectrum (`Definitions.lean:61-63`) |
| Lorentz group | units of `Spacetime →L Spacetime` with det 1 that preserve `minkowskiSquare` and `forwardCone` (`PublicTheory.lean:209-212`) | matrices with `LᵀJL = J`, det 1, `L₀₀ ≥ 1` (`Definitions.lean:53-55`) |
| configurations | `Points n = PiLp 2 (Fin n → Spacetime)` (`PublicWilson.lean:10`) | `Fin n → Fin (d+1) → ℝ` (`Definitions.lean:41`) |
| tests | `SchwartzMap Spacetime ℂ` on one point; n-point only as `tensorTest` products (`PublicTheory.lean:70`, `ChallengeSpec.lean:113-115`); Part B uses `SeparatedTest n` (`PublicWilson.lean:73`) | full `SchwartzMap (Config d n) ℂ` and `ZeroTest` (`Definitions.lean:42, 256`) |
| Wick rotation | `imaginaryTimes x = time x · I` (`ChallengeSpec.lean:105-106`) | `wickRotatePoint`: coordinate 0 ↦ `I · x₀` (`Definitions.lean:155-156`) |

**What a bridge file would need** (in a 4.33 project, section 3):

1. A coordinate map `e : Spacetime ≃L[ℝ] (Fin 4 → ℝ)`, `(e x) μ = x (finRotate 4 ⁻¹ μ)` (sends our index 3 to their 0
   and `castSucc i` to `succ i`), composed with `WithLp.equiv`. Lemmas:
   * `quadratic 3 (e x) = −minkowskiSquare x`
   * `e '' forwardCone = momentumCone 3`
   * `e` is measure-preserving (Mathlib: `EuclideanSpace.volume_preserving_measurableEquiv`, plus a coordinate
     permutation)
   * `wickRotatePoint (e x) = e_ℂ (imaginaryTimes …)`
   * the n-point version `Points n ≃L Config 3 n`.
2. `ProperLorentz ≃* ConnectedLorentz 3` by conjugation with `e` (forward-cone preservation ⇔ `L₀₀ ≥ 1` for
   Lorentz matrices).
3. Schwartz transport: `SchwartzMap.compCLMOfContinuousLinearEquiv` along `e`; `tensorTest` ↦ their
   `tensorRelation` witness; `separated n` ↦ the complement of `coincidenceLocus`; `SeparatedTest n ↪ ZeroTest 3 n`
   (compact support away from the diagonals implies vanishing to infinite order there).
4. A scalar-label extraction: from `T : Candidate` and `ℓ` with `adjointLabel ℓ = ℓ` and `ℓ` Lorentz-invariant
   under `onLabels`, define `W_n` on product tests and extend by the kernel theorem.
5. The `2π` momentum rescaling and the sign check of 1.5.

---

## 3. Porting cost

| package | Lean | Mathlib | other dependencies | size |
|---|---|---|---|---|
| ours (`decouple`, `lattice`) | 4.32.0 | `81a5d257` | none (Mathlib only) | ~13.4k lines Lean; public statement ~610 |
| OS | 4.33.0-rc1 (`lean-toolchain`) | `79d0395a` = tag `v4.33.0-rc1` (`lake-manifest.json`, `lakefile.toml`) | GaussianField `f2481cf` (used by `Wightman/NuclearSpaces/ComplexSchwartz.lean:28`, which is in the closure of the main theorem) | 846 files, ~352k lines; 136 `set_option backward.isDefEq.respectTransparency`, 168 `maxHeartbeats` overrides |
| LGT | 4.30.0 (`lean-toolchain`; the README's "v4.29.0" at `README.md:179-181` is stale) | `c5ea0035` = `v4.30.0` | MarkovSemigroups `acf6491` (~38.6k lines), GaussianField `dc2b3b8` (a different rev from OS's), and transitively SpectralPositivity, HilleYosida, BochnerMinlos, kolmogorov_extension4 | LGT ~10k lines |

Lean cannot load `.olean` files from different toolchains. Importing two packages means building both at one
Lean and one Mathlib.

* **Backport OS to 4.32:** not feasible. It is 352k lines tuned to 4.33, and the `respectTransparency` settings show
  it depends on 4.33 elaboration behaviour.
* **Upgrade our side to 4.33.0-rc1:** feasible for `decouple/` and `lattice/` (Mathlib-only, ~13k lines, one minor
  bump). Expect a day or two of agent fixes (renames, defeq changes). But the `derive/` files compile inside
  `upstream/` (the audited repository, ~986k lines at 4.32), and upgrading that is out of the question. The audit
  of `upstream` stays at 4.32.
* **Recommended: a separate bridge project at 4.33.0-rc1.** It would import OS and contain copies of our
  Mathlib-only statement files (`PublicTheory`, `PublicWilson`, `ChallengeSpec`, the definitions `IsYangMills`
  needs). The public files are 610 lines, so re-checking them at 4.33 is cheap. Nothing in `upstream/` or `derive/`
  is needed for a Part-A bridge.
* **LGT:** cite it, don't import it. Using it at 4.33 means porting LGT plus the needed part of markov-semigroups
  across three minor versions, and reconciling two GaussianField revisions. The local gaussian-field checkout
  (`1283a27`) is already on 4.33.0-rc1, so its author has ported it; markov-semigroups has not been ported (4.30.0).

**Largest risks:**

1. Building OS needs a large Lean VM: hundreds of thousands of lines, heavy files. Never build it on a small machine.
   Plan several hours on a 16-core, ≥ 32 GB VM; a short test should come first.
2. `4.33.0-rc1` is a release candidate, and our Mathlib pin is older. Upgrade friction is unknown until tried.
3. GaussianField rev skew between OS and LGT (`f2481cf` vs. `dc2b3b8`) blocks a single project importing both.
4. The hard implications (spectrum ⟹ tube analyticity, PVM ⟹ spectral support, the kernel theorem) are large
   formalizations in their own right (section 5). The bridge statements are cheap; their proofs are not.

---

## 4. LGT vs. our lattice files

### 4.1 Their headline theorems, exactly

`ym_mass_gap_exponential_decay` (`LGT/MassGap/StrongCoupling.lean:2049-2067`) and `ym_mass_gap_rate_exists`
(`:2180-2196`).

* **Group:** `Matrix.unitaryGroup (Fin n) ℂ`, `n ≥ 1`, i.e. U(n) only. The instances `CompactSpace`,
  `SecondCountableTopology` and `HasHaarProbability` are explicit arguments. `HasHaarProbability` is ANY probability
  measure; invariance is not required (`LGT/MassGap/YMMeasure.lean:57-59`). The generic wrapper
  `ym_mass_gap_strong_coupling` (`StrongCoupling.lean:1587-1621`) takes any compact group with
  `HasGaugeTrace G n` (a hom to `n×n` matrices, `GaugeField/GaugeGroup.lean:18-19`), trace bounds `|Re tr| ≤ n`, and
  a link distance with a support hypothesis. That support hypothesis is discharged generically by
  `linkGraphDist_support` (`StrongCoupling.lean:1917-1930`, generic in `G`), and `boundary_sum_bound` (`:1950`) does
  not mention `G`. So an SU(n) or general-`G ⊆ U(n)` headline should be cheap; it is not stated
  (`README.md:45-46`).
* **Lattice:** the torus `(ℤ/N)^d`, `FinLatticeSites d N = Fin d → ZMod N`
  (`gaussian-field/Lattice/Sites.lean:34`), with `d ≥ 2`, `N > 2`, `[NeZero N]`. Links are site +
  direction and plaquettes are site + `dir1 < dir2` (`LGT/Lattice/CellComplex.lean:27-30, 50-55`). The holonomy is
  `U(l₀)U(l₁)U(l₂)⁻¹U(l₃)⁻¹` (`GaugeField/Connection.lean:40-42`), the same as our `plaquette`
  (`PublicWilson.lean:20-23`).
* **Action:** `S = β Σ_{p ∈ plaq} (n − Re tr U_p)` over an ARBITRARY `plaq : Finset` of plaquettes
  (`YMMeasure.lean:82-89`; `GaugeGroup.lean:30-31`). The full periodic action is the case `plaq = univ`. Expectation
  is `∫ f e^{−S} dHaar^⊗ / Z` (`YMMeasure.lean:195-198`).
* **β range:** `0 ≤ β < 1/(4n · maxNeighbors d)`, with `maxNeighbors d = 8(d−1)` (`DobrushinVerification.lean:128-131`).
  This is `1/(32n(d−1))`, i.e. `1/(96n)` in d = 4. The rate form needs `β > 0`.
* **Observable:** only `plaqObs p = Re tr U_p` against `plaqObs q`, via `connected2pt` (`YMMeasure.lean:209-219`).
* **Distance:** `latticePlaquetteDist`, the periodic L¹ distance between plaquette ANCHOR sites
  (`LGT/Lattice/LatticeDistance.lean:24-25, 63-64, 92-93`).
* **Constants:** `α = 8(d−1)(1 − e^{−4nβ})` (`DobrushinVerification.lean:85, 140-141`).
  * `|⟨Re tr U_p Re tr U_q⟩_c| ≤ 32n²/(1−α) · α^{⌊(dist−1)/2⌋}`, with natural-number subtraction and division.
  * Rate form: `∃ m > 0` (`m = −log α / 2`) with bound `32n²/(α(1−α)) · e^{−m·dist}`. The prefactor blows up as
    `β → 0`, an artifact of the rate form.
* **Volume:** finite `N` only. The bounds are uniform in `N`. No infinite-volume statement.

Their other files:

* `mass_gap_2d` (`LGT/MassGap/MassGap2D.lean:50`) is conditional: its docstring says the correlation bound is a
  hypothesis (`:43-49`).
* `ym_mass_gap` / `ym_mass_gap_uniform` (`MassGap3D.lean:85-121`) bound only `α^dist` by an exponential and say
  nothing about correlations.
* `TransferMatrix.lean` holds Doeblin weights, not an operator.
* 6 `sorry`/axiom hits sit in `LGT/Bridge/` (tensor-network bridge), outside the headline closure.
* Dobrushin UNIQUENESS (`markov-semigroups/MarkovSemigroups/Dobrushin/Uniqueness.lean:865-884`) needs
  `[Countable S]` and an extra hypothesis `hMargToFull`. It does not apply to a compact Lie group's link variables,
  and LGT does not use it.

### 4.2 Normalization

Our weight is `exp(−β Σ_p (1 − Re tr U_p/(n+1)))`, with group `⊆ U(n+1)` (`PublicWilson.lean:25-33`). With
`N := n_ours + 1 = n_LGT` (the matrix size), `β_ours = N · β_LGT`.

### 4.3 Side by side

| result | ours | LGT | overlap |
|---|---|---|---|
| exponential clustering | `strongCouplingClustering` (`lattice/LatticeGap.lean:51-68`; statement `StrongCoupling.lean:863-873`): any closed subgroup of U(n+1), any probability measure on it, d = 4, any side `l`, `0 ≤ β ≤ 1/9216`, any bounded measurable `A, B` with finite link supports (complex, not necessarily gauge invariant), max-norm distance between link END sites; bound `24 · |SA| · ‖A‖∞ ‖B‖∞ · (4608 β)^d` (constants `clustering_of_animals`, `Clustering.lean:759-769`, `K₁ = animalConst 24 = 576`) | Re tr plaquette pairs only, U(n), any d ≥ 2, N > 2, any plaquette subset as action, `β_ours < 1/96` (d = 4, any n), L¹ anchor distance, bound `32n²/(1−α) α^{⌊(D₁−1)/2⌋}` with `α ≈ 96 β_ours` | **yes**: both are finite-volume exponential clustering, uniform in the volume. Theirs has a ~96× wider β range and general d. Ours has general observables and groups. Rates: ours `−log(4608β)` per max-norm unit, theirs `≈ −log(96β)/2` per L¹ unit, so for axis-aligned separations ours is better only for `β ≲ 4.5·10⁻⁶`. Theirs is not limited to centre-acting groups, and neither is our clustering |
| clustering in time, "mass" | `timeClustering`, `mass_lower_bound` (`Transfer.lean:888-935`) | (the rate form) | corollary-level overlap |
| area law | `strongCouplingAreaLaw`, `uniformAreaLaw` (`LatticeAreaLaw.lean:17-31`; statements `StrongCoupling.lean:828-849`): centre acts nontrivially, left-invariant measure, `2R, 2S ≤ l`, `‖⟨tr W(R×S)⟩‖ ≤ K (cβ)^{RS}`; constants from `animalConst 1377` (`AreaLaw.lean:984-992`), with `β₀ = min(1/2, 1/(8K⁵))`, `K = 1377²`, about `5·10⁻³³` | none (Dobrushin bounds covariances, not loop expectations) | **only ours** |
| infinite-volume limit | `expectation_tendsto`, `expectation_rate`, `expectations_converge` (`Volume.lean:863-877, 1040-1045`), `0 ≤ β ≤ volBeta = 1/9216` (`:687`), by comparing the torus with a free-boundary cube | none (finite N only); their uniqueness theorem does not apply (4.1) | **only ours** |
| reflection positivity, GNS, transfer operator, spectral gap | `reflection_positivity`, `transfer_gap_of_limit` (`Transfer.lean:1230-1250`; `reflection_positivity` `:825`), `gnsTransferLimit`, `transferLimit_zero` (`Gns.lean:591, 834`), `strongCouplingSpectralGap` (`LatticeSpectralGap.lean:89-100`) | none | **only ours** |
| `T ≥ 0` | `transferPositive`, `strongCouplingPositiveGap` (`Positive.lean:710, 724`; statements `PositiveSpec.lean:140-154`) | none | **only ours** |
| 2D | free-boundary box, every β: `exactRectangle`, `rhoBound`, `areaLawEveryCoupling` (`TwoDSpec.lean:100, 111`), continuum tuning (`TwoDCont.lean`), one exact blocking step (`TwoDRG.lean`) | `mass_gap_2d`, conditional on a correlation-bound hypothesis | **only ours** is unconditional |
| general d, arbitrary action support, U(n) instances, finite-volume DLR/Gibbs spec, tensor-RG bridge | no (d = 4 fixed by `Axis := Fin 4`) | yes (`Gibbs/`, `Bridge/`) | **only theirs** |

### 4.4 Could either help the other?

* **Their Dobrushin route for our chain.** Our `Volume`, `Gns` and spectral-gap chain needs exactly two inputs:
  clustering for general local observables, and convergence of torus expectations. Their range in our normalization
  (`β < 1/96`) is ~96× wider than ours (`1/9216`). Moving our chain to their range would need a Dobrushin COMPARISON
  theorem (finite-volume measures with different boundaries are close in the bulk), not the uniqueness theorem, and
  covariance bounds for general multi-link observables. markov-semigroups has multisite covariance bounds
  (`covariance_bound_gibbs_multisite_general_nn_dist_nocount`, cited at `MassGap3D.lean:243`), but not a comparison
  theorem for uncountable spins. Net: a real but modest gain (a constant factor in β₀), for a port plus new
  analysis. Low priority, because nothing at fixed small β approaches the continuum.
* **Our results for theirs.** The area law, the infinite-volume limit, reflection positivity, the transfer operator,
  the spectral gap and `T ≥ 0` would all be new to them. Their "mass gap" is decay of plaquette correlations; ours
  is an honest spectral gap of an infinite-volume transfer operator.
* **Cheap cross-check.** In `d = 4`, `n_LGT = N`, with `plaq = univ`, `haar` the same measure, and `p, q` read as
  sites, their bound is a special case of a "clustering for Re tr plaquette observables" statement over our types.
  A statement-level comparison file could check that the two finite-volume measures are the same (both are
  `Measure.pi haar` with the density `e^{−S}/Z` on the same plaquettes). That is an independent check of our
  `wilsonLaw` (`PublicWilson.lean:29-33`) against their `ymMeasure` (`YMMeasure.lean:235-238`). It requires a common
  toolchain, though.
* **Prior art.** `README.md:184` (ours, Phase 3 row) says "lattice mass gap and area law at strong coupling (known,
  never formalized)". **That is no longer accurate for clustering.** LGT formalized strong-coupling exponential
  decay of plaquette correlators (U(n), d ≥ 2) and had it comparator-checked (`LGT/README.md`, "Independent
  verification", commit `ec975bd`; status "complete as of PR #2 (2026-05-04)"). In these two libraries the area law,
  the infinite-volume limit, the transfer-operator spectral gap and `T ≥ 0` remain ours only. I did not check the
  wider literature.

---

## 5. Recommendations, in order

| # | action | why | rough cost |
|---|---|---|---|
| 1 | **Cite LGT** in `README.md` (Phase 3 row) and `lattice/PLAN.md`, and correct "never formalized" | prior art; done reading-only | minutes |
| 2 | **Keep Part A.** Do not replace it by OS + E0′ (section 1.4: scalar-only, a sub-sector gap, no PVM, E0′ strictly stronger) | faithfulness | — |
| 3 | Part A hygiene, prompted by the comparison: add integrability of the `boundary` integrand (M2); optionally add their compact-height polynomial bound to `analytic`; record in the docstring that Part C does not make `Θ` Hermitian or Lorentz-scalar | closes junk-integral room; makes the bridge hypotheses explicit | ~20–40 lines; human review (trusted-style statement) |
| 4 | **Bridge project at 4.33.0-rc1** (separate from `decouple`). Contents: copies of our public statement files; the coordinate map and lemmas of section 2; `massGapSupport` (1.5); and the STATEMENT `QFTAxioms` + (`ℓ` Hermitian, scalar, cyclic) ⟹ their `Wightman 3` record for `ℓ` + `wickPair schwinger W`, with `MassGap ⟹ massGapSupport`, as `Prop`s | an independent, comparator-checked reference for our Part A: if our definitions imply theirs, a reviewer can read ours through theirs | statements ~300–600 lines; low–medium risk; one OS build on a large VM (hours; short test first) |
| 5 | Prove the easy clauses of #4: normalization, linearity, translation and Lorentz invariance for scalar labels, Hermiticity, positive definiteness on product Borchers sequences, and the coordinate lemmas | cheap evidence that the conventions match (catches sign or axis slips) | ~800–1500 lines; low–medium risk |
| 6 | Prove the hard clauses of #4: the kernel-theorem extension to full Schwartz tests (try gaussian-field `NuclearExtension`), spectral support from the PVM, forward-tube analyticity with compact-height growth from the spectrum, locality on general tests, cluster from a unique vacuum | full implication | 6–12k lines; high risk; only if the bridge matters beyond the statement check |
| 7 | Inhabit `QFTAxioms` with a non-trivial theory (the free massive scalar) | the analogue of their inhabitation concern (1.6); rules out an unnoticed contradiction | 3–6k lines (Fock space); medium–high |
| 8 | Optional: SU(n)/general-`G` headline for LGT (in their repo, 4.30) | their generic lemmas already give it (4.1) | ~200–400 lines; low |
| 9 | Optional: a Dobrushin-based widening of our β₀ | constant factor ~96 | port + new comparison theorem; medium–high; low value |

Order: 1, 2, 3 now (reading and editing only; 3 needs the user's review). Then 4 and 5 together when a Lean VM is
next up. 6 and 7 only on request. 8 and 9 are not recommended for this audit.
