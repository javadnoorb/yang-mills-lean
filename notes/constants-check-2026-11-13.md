# Check of the physical constants in `IsYangMills.lean` (2026-11-13)

This is an independent check, done on paper with small SymPy/NumPy scripts. No Lean was run. The scripts are in the
session scratchpad (`ff.py`: Wick contraction and beta coefficients; `cas.py`: frame Casimir).

Files checked: `decouple/IsYangMills.lean` (`Candidate.StressAndInteraction`), `ChallengeSpec.lean`
(`Hierarchy.timePair`), `PublicWilson.lean`, `StrongSpec.lean` (`traceForm`, `OrthonormalFrame.casimir`,
`OneLoopRunning`), `StrongSpec2.lean` (`TwoLoopRunning`).

## Summary

| constant | where | verdict |
|---|---|---|
| `3 · dim g / π⁴` (limit of `r⁸ log²(1/r) ⟨ΘΘ⟩_c`) | `StressAndInteraction` | **correct**, for every compact simple g. It does not depend on N, on the representation, on the trace-form normalization, on the coupling normalization or on σ |
| `11 C_A / (24 π²)` (slope of β vs log(1/a)) | `OneLoopRunning` | **correct** with C_A = `OrthonormalFrame.casimir` in the trace form `-Re tr(XY)/(n+1)`. For SU(N): C_A = 2N² (checked numerically for N = 2..5), β = 2N/g² |
| `51/121 = b₁/(2b₀²)` (coefficient of s·log L) | `TwoLoopRunning` | **correct**, and the log-log form is right. The ratio does not change when the group or the coupling is normalized differently |

## 1. The short-distance amplitude of ⟨ΘΘ⟩

### Conventions

* Euclidean action `S = (1/4) ∫ F^a_{μν} F^a_{μν}`, with canonical fields:
  `F^a_{μν} = ∂_μ A^a_ν − ∂_ν A^a_μ + g f^{abc} A^b_μ A^c_ν`. Here `f` are the structure constants in a basis
  `{X_a}` that is orthonormal for some ad-invariant form, and C_A is defined by `f^{acd} f^{bcd} = C_A δ^{ab}`.
* `β(g) = μ dg/dμ = −b₀ g³ − b₁ g⁵ + …`, with `b₀ = 11 C_A/(48π²)` and `b₁ = 34 C_A²/(3(16π²)²)`. These are the
  standard values `β₀ = 11 C_A/3` and `β₁ = 34 C_A²/3` in the normalization `β = −β₀ g³/(16π²) − β₁ g⁵/(16π²)²`.
* Trace anomaly (Collins–Duncan–Joglekar 1977; Nielsen 1977): `Θ = T_μμ = (β(g)/(2g)) F^a_{μν}F^a_{μν}`, up to an
  overall sign that depends on the convention (Minkowski vs Euclidean, and the sign of T). Quick derivation: in the
  geometric normalization `S = (1/(4g²)) ∫ F_geo²`, the dilatation response is `Θ = β(g) ∂ℒ/∂g = −(β/(2g³)) F_geo²`.
  Since `F_geo = g F_can`, this gives `|Θ| = |β/(2g)| F_can²`. At one loop, `Θ = −(b₀ g²/2) F^aF^a`. For SU(3) this
  is `−(11 α_s/(8π)) G²`, the familiar `−(b α_s/(8π)) G²` with `b = 11N/3`. Jamin (below) writes it as
  `θ = −(β(a)/(4a)) G²` with `a = α_s/π` and `β(a) = −μ da/dμ = β₁ a² + …`, where his `β₁ = 11N/6` (his β₁ is not
  the β₁ above). That is the same expression.
* Signs: σ and the sign of the anomaly formula both enter Θ linearly, so they cancel in ⟨ΘΘ⟩.
* Coupling normalization: rescaling the basis `X → λX` gives `f → λf`, `C_A → λ²C_A` and `g → g/λ`. So `b₀g²` and
  hence Θ do not change. The coupling normalization drops out, as it should.
* Ward normalization: the clause fixes T through the translation Ward identity, so the normalization is the canonical
  one (P_μ = ∫T_{0μ}), up to σ. The canonical T is the one the formula above refers to.

### Free-field two-point function (Wick contraction)

Feynman-gauge propagator: `⟨A^a_μ(x)A^b_ν(0)⟩ = δ^{ab} δ_{μν} D(x)`, with `D = 1/(4π² x²)`. The result is gauge
invariant. Write `∂ = ∂/∂x`. Then

`⟨F_{μν}(x)F_{ρσ}(0)⟩ = −(∂_μ∂_ρ δ_{νσ} − ∂_μ∂_σ δ_{νρ} − ∂_ν∂_ρ δ_{μσ} + ∂_ν∂_σ δ_{μρ}) D(x)`

for each colour, and

`⟨F²(x) F²(0)⟩_c = 2 · dim g · Σ_{μνρσ} ⟨F_{μν}(x)F_{ρσ}(0)⟩² .`

SymPy contracts all 4⁴ index combinations explicitly (`ff.py`; scaling checked, ∝ |x|⁻⁸):

**`⟨F^aF^a(x) F^bF^b(0)⟩_c = 48 · dim g / (π⁴ x⁸)`** (each colour contributes 48/(π⁴x⁸)).

Cross-check in momentum space. Use `FT[1/x⁸] = −π² q⁴ ln q²/192 + polynomial`; this follows from `1/x⁸ = □²(1/x⁴)/192`
and `FT[1/x⁴] = −π² ln q²`. The Fourier transform of the result is then `−(dim g/(4π²)) q⁴ ln q²`. For SU(N_c)
this is `Π_{G²}^{LO} = −((N_c²−1)/(4π²)) s² ln(−s/μ²)`, which is exactly Jamin's eq. (2.2) with `c_{0,1} = 1`. For
SU(3) with the current `(α_s/π)G²` it is also the well-known `−(2/π²)(α_s/π)² Q⁴ ln Q²` (Novikov–Shifman–Vainshtein–Zakharov).

### Running coupling and the limit

`1/ḡ²(1/r) = 2b₀ ln(1/(rΛ)) + O(ln ln)`, so `b₀ ḡ² = 1/(2 ln(1/r)) · (1 + o(1))`, and therefore
`Θ ≈ −F²/(4 ln(1/r))`. Θ is renormalization-group invariant (no anomalous dimension), so to leading order

`⟨Θ(x)Θ(0)⟩_c = (b₀ḡ²/2)² · 48 dim g/(π⁴ r⁸) · (1 + O(1/ln)) = 3 dim g / (π⁴ r⁸ ln²(1/r)) · (1 + o(1)).`

So `r⁸ ln²(1/r) ⟨ΘΘ⟩_c → 3 dim g/π⁴`.

* The distance is right: `timePair r` puts the points at ∓r/2 on the time axis, so they are a distance r apart, and
  r is the distance in the formula above.
* The scale is right: the choice of μ ~ 1/r (or 2e^{−γ}/r, …) and the value of Λ change only the o(1) terms.
* The two-loop and O(ḡ²) corrections are o(1).
* The condensate terms in the OPE (∝ r⁻⁴ ⟨F²⟩) are subleading.
* The constant ⟨Θ⟩² is subtracted by `connectedTwo`.
* The value is positive, as reflection positivity requires for ⟨Θ(−t/2)Θ(t/2)⟩.
* `dim g = finrank ℝ g.lieAlgebra` (N²−1 for SU(N)).

**Verdict: correct.** It holds for every compact simple g. It is independent of N, of the representation in U(n+1),
of the trace-form normalization and of the coupling normalization (only C_A·g² appears, and it cancels against b₀).
It is also independent of σ.

### Unsure / for the reviewer

* *Improvement terms.* A symmetric T can be changed to `T_ij + (∂_i∂_j − δ_ij ∂²)φ` for any scalar field φ. This
  change is identically conserved, so it keeps the Ward identity at separated points, and it changes Θ by `−3∂²φ`.
  In pure Yang–Mills every gauge-invariant scalar has dimension ≥ 4 (the lowest is F²). For φ of dimension 4 the change
  makes the limit diverge (∝ r⁻¹² terms), so it cannot fit a *different* finite amplitude. A theory with a scalar of
  dimension near 2 could change the amplitude, but part B limits the fields to Wilson-loop polynomials. So the Ward
  identity fixes the normalization only together with this dimension argument, not by itself. I have not checked
  whether some field could be built to cancel the leading term.
* The step "Θ = (β/2g)F² in the renormalized theory, with no extra operator" uses pure YM (no quarks, θ = 0). Any
  c-number term is removed by the connected subtraction.

## 2. One-loop slope `11 C_A/(24π²)` in `OneLoopRunning`

Wilson energy `Σ_p (1 − Re tr U_p/d)` with `d = n+1`. Write `U_p = exp(a² F_{μν} + …)` with F skew-Hermitian (no
coupling inside). Then `1 − Re tr U_p/d ≈ −a⁴ tr(F_{μν}²)/(2d) = (a⁴/2) ⟨F_{μν},F_{μν}⟩`, where `⟨X,Y⟩ =` `traceForm`.
Summing over plaquettes (μ<ν, i.e. ½Σ_{μν}) gives `β · action ≈ (β/4) ∫ Σ_{μν} ⟨F,F⟩ = (β/4) ∫ F^aF^a`, with
F^a the components in a `traceForm`-orthonormal frame.

With `A = g A_can`, this is `1/g² = β`, where g is the coupling whose structure constants are those of that frame
(`f^{acd} = ⟨[X_a,X_c],X_d⟩`). Then `dim g · C_A = Σ f² = Σ_{a,c} ⟨[X_a,X_c],[X_a,X_c]⟩`, which is exactly
`OrthonormalFrame.casimir` (frame independent for simple g, because the invariant form is unique up to scale).

One loop gives `d(1/g²)/d ln(1/a) = 2b₀ = 11 C_A/(24π²)`. So `β/ln(1/a) → 11 C_A/(24π²)`, and the lattice-to-MS-bar
constant shift is O(1).

* SU(N) in its fundamental: an orthonormal frame is `X = √(2N) · iT^a` (`tr T^aT^b = δ/2`). This gives
  `f' = √(2N) f` and `C_A = 2N · N = 2N²`. Numerically, `cas.py` gives 8, 18, 32, 50 for N = 2..5. The slope is
  `11N²/(12π²)`, equal to the standard `β = 2N/g²` with `1/g² ≈ (11N/(24π²)) ln(1/a)`, as the docstring says.
* Representation check: SO(3) in its 3-dim representation in U(3) gives C_A = 3, compared with 8 for SU(2) in its
  fundamental. The ratio 8/3 is exactly the ratio of the two trace forms, (T_adj/3)/(T_F/2). So the slope correctly
  follows the representation used in the Wilson action.

**Verdict: correct.**

## 3. Two-loop ratio `51/121` in `TwoLoopRunning`

`d(1/g²)/dL = −(2/g³) β(g) = 2b₀ + 2b₁ g² + …`, and `g² ≈ 1/(2b₀L)`, so
`1/g² = 2b₀ L + (b₁/b₀) ln L + O(1)`.

With `β = 1/g²` (§2) and `s = 2b₀`, the coefficient of `s ln L` is `(b₁/b₀)/(2b₀) = b₁/(2b₀²)`. SymPy gives
`(34C²/(3·256π⁴)) / (2·121C²/(2304π⁴)) = 51/121`.

* The ratio is independent of C_A and of any rescaling of β (b₁/b₀² is invariant).
* The first two coefficients are the same in every mass-independent scheme, the lattice included.
* Changing the units of a (L → L + c) changes ln L only by O(1/L).
* The remaining error in the lattice scheme is a constant plus O(ln L/L), so the bound `|…| ≤ K` is the right form.

**Verdict: correct** (the docstring formulas for b₀, b₁ and `1/g²` are also correct).

## Sources

* M. Jamin, "The scalar gluonium correlator: large-β₀ and beyond", JHEP 04 (2012) 099, [arXiv:1202.1169](https://arxiv.org/abs/1202.1169).
  Eq. (2.2) with c₀,₁ = 1 gives `Π_{G²} = −((N_c²−1)/(4π²)) s² ln(−s/μ²)` at LO. Eqs. (2.6)–(2.8) give
  `θ_μμ = −(β(a)/(4a)) G²`.
* K.G. Chetyrkin, B.A. Kniehl, M. Steinhauser, three-loop scalar gluonic correlator (Nucl. Phys. B 510 (1998) 61, hep-ph/9708255), quoted by Jamin as ref. [19].
* A.L. Kataev, N.V. Krasnikov, A.A. Pivovarov, "Two-loop calculations for the propagators of gluonic currents", Nucl. Phys. B 198 (1982) 508; erratum [hep-ph/9612326](https://arxiv.org/abs/hep-ph/9612326).
* V.A. Novikov, M.A. Shifman, A.I. Vainshtein, V.I. Zakharov, "Are all hadrons alike?", Nucl. Phys. B 191 (1981) 301 (the scalar gluonium sum rule, `−(2/π²)(α_s/π)²Q⁴ ln Q²`). Quoted from memory, not re-fetched.
* J.C. Collins, A. Duncan, S.D. Joglekar, Phys. Rev. D 16 (1977) 438; N.K. Nielsen, Nucl. Phys. B 120 (1977) 212 (the trace anomaly). Quoted from memory.
* Two-loop β-function: Caswell (1974), Jones (1974). Universality on the lattice and `β = 2N/g²`: standard texts (Montvay–Münster, *Quantum Fields on a Lattice*; Rothe, *Lattice Gauge Theories*). Quoted from memory.

What I did not verify online: the exact equation numbers in NSVZ, Collins–Duncan–Joglekar and the textbooks. The two
numbers that matter (the LO correlator normalization and the anomaly coefficient) are confirmed by Jamin's paper,
which I read, and by the independent SymPy computation.
