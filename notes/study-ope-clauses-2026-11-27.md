# Q28: short-distance (OPE-type) laws for the Target (2026-11-27)

ROADMAP row Q28 (user 2026-11-27: "go ahead with a and figure out if b is feasible"). Target track.
**This study changes no reviewed statement.** The Lean drafts are in a separate proposal file,
`decouple/OPEProposal.lean`, that imports the Target and that nothing imports. Any change to `IsYangMills` goes to
the user with the diff (Statement Gate). §7 gives the recommended diff as text.

Conventions throughout (as in `notes/constants-check-2026-11-13.md`): Euclidean signature; canonical fields with
$S=\tfrac14\int F^a_{\mu\nu}F^a_{\mu\nu}$; a basis orthonormal for an ad-invariant form, $f^{acd}f^{bcd}=C_A\delta^{ab}$;
$b_0=11C_A/(48\pi^2)$, $b_1=34C_A^2/(3(16\pi^2)^2)$; $L=\log(1/r)$ (the scale $\Lambda$ and the choice $\mu\sim1/r$
change only terms that vanish in the limits below); connected correlators; the points on the time axis
(`Hierarchy.timePair r` = $\mp\tfrac r2 e_t$). The stress tensor is the Target's Ward-normalized `Tij` with sign
$\sigma$; for the free field, $T_{\mu\nu}=F_{\mu\alpha}F_{\nu\alpha}-\tfrac14\delta_{\mu\nu}F^2$ has $\sigma=+1$ and
$T_{44}=-H$ (checked numerically, §2.3).

## Summary

| rank | law | exact constant | checks | stateable with the Target's objects? | verdict |
|---|---|---|---|---|---|
| 1 | $\displaystyle\lim_{r\to0} r^8\langle T_{ij}T_{kl}\rangle_c = \frac{4\dim G}{\pi^4}\,I_{ij,kl}(e_t)$ (no log) | $C_T=4/\pi^4$ per gluon | A (Euclidean Wick, all 256 components, also off-axis), B (Minkowski mode sums), C (absolute, Zoller–Chetyrkin eq. 4.1, full tensor structure in momentum space) | **yes** (same `Tij`) | **recommend** |
| 2 | $\displaystyle\lim_{r\to0}\frac{L}{\log L}\Big(r^8L^2\langle\Theta\Theta\rangle_c-A\Big)=-\frac{102}{121}A$, $A=\frac{3\dim G}{\pi^4}$ | $-b_1/b_0^2=-102/121$ | symbolic expansion (scheme constants drop out); numerical RG flow with arbitrary 3-loop and NLO coefficients | **yes** (Θ) | optional (cheap, low risk, slow convergence) |
| 3 | $\displaystyle\lim_{r\to0} r^{12}\langle T_{tt}(-re_t)T_{tt}(0)T_{tt}(re_t)\rangle_c=-\sigma\frac{3\dim G}{8\pi^6}$ | $-3/8$ per gluon ($\sigma=1$) | A, B; Ward sign numerically | **yes** | optional (sign convention; expert review first) |
| 4 | $\displaystyle\lim_{r\to0} r^8L^2\langle q(x)q(0)\rangle_c=-\frac{27\dim G}{121\,\pi^4 (h^\vee)^2}$; SU(N): $-\frac{27(N^2-1)}{121\pi^4N^2}$ | free part $-192\dim G/\pi^4$ for $\epsilon FF$ | A, B, C (Laine et al. 2022 spectral function) | **no** (no topological density, no parity, no integer-charge normalization in the Target) | document; expert question |
| 5 | $\Theta\times\Theta\to\Theta$ OPE coefficient | **zero at leading order** | A, B: $\langle F^2F^2F^2\rangle_{\rm free}=0$ | — | not recommended (leading value is a two-loop quantity) |

(b) General OPE clause: **feasible only in a weakened form, and not recommended now** (§5). The weakened form
(existence of a short-distance expansion with an $O(r^N)$ remainder, coefficients not prescribed) excludes no known
non-YM witness (generalized free fields satisfy it) and adds a proof burden no 4D result supports; the faithful form
("prescribed local singularities") needs renormalized perturbation theory as a formal object and an identification of
the Target's fields with classical polynomials in $F$: **not yet**.

Lean: `decouple/OPEProposal.lean` drafted (laws 1–3, the strengthened Part C with laws 1 + 2, controls).
**Not compiled**: the Codespace refused to start (HTTP 402: the free November compute quota is used up;
SESSION.md item 6). Nothing was charged.

## 0. Literature refresh (2024–2026)

Searches 2026-11-27 (web; PDFs read as data only).

* No rigorous OPE (or any short-distance law) for 4D Yang–Mills, perturbative-to-nonperturbative, appeared in
  2024–2026 as far as the searches show. The 2025 SU(3) "constructive proof" with an OPE section (Jacobsen,
  arXiv:2506.00284) is already in the Routes table: REFUTED, withdrawn (GW#1).
* Karrila–Virtanen–Webb, "Operator product expansions of derivative fields in the sine-Gordon model",
  arXiv:2503.21326 (J. Stat. Phys. 193 (2026) 38): the first constructive OPE results for an interacting 2D model (below the first collapse
  threshold $\beta<4\pi$), singular terms of $\partial\phi$, $\bar\partial\phi$ OPEs, with logarithmic singularities
  and Wick-ordered exponentials. 2D, super-renormalizable, not asymptotically free.
* Bochicchio–Papinutto–Scardino, "On the structure of the large-N expansion in SU(N) Yang–Mills theory", arXiv:2401.09312, Nucl. Phys. B 1015 (2025) 116887: short-distance asymptotics of
  twist-2 correlators in large-N YM, from RG-improved perturbation theory; physics, not rigorous. Not read in full.
* Older rigorous base (re-confirmed, abstracts read): Hollands–Kopper, "The operator product expansion converges
  in perturbative field theory", arXiv:1105.3375 (CMP 313 (2012) 257): massive Euclidean $\varphi^4_4$, convergence
  at finite distance at every loop order, remainder bounds. Holland–Hollands–Kopper, arXiv:1411.1785: massless
  $\varphi^4_4$. Holland–Hollands, "Associativity of the OPE", arXiv:1507.07730. Fröb–Holland, "All-order existence
  of and recursion relations for the operator product expansion in Yang–Mills theory", arXiv:1603.08012: Euclidean
  YM, OPE as a short-distance expansion to all orders of perturbation theory, closing on gauge-invariant operators.
  Fröb–Holland–Hollands, "All-order bounds for correlation functions of gauge-invariant operators in Yang–Mills
  theory" (cited there; arXiv:1511.09425, J. Math. Phys. 57 (2016) 122301; abstract not read). Hollands, "Renormalized quantum Yang–Mills fields in curved
  spacetime", arXiv:0705.3340. Bostelmann, "Operator product expansions as a consequence of phase space properties",
  math-ph/0502004 (axiomatic: an OPE as an asymptotic expansion follows from a microscopic phase-space condition).
* Unrefereed 2025–2026 claims in the search results (an "incompatibility" of OS axioms + gap + AF; "Scale
  Factorized QFT"; a Wightman construction on the null cone): not screened, no Target relevance; if any is to be
  taken up, run the Gauntlet first.

Routes table: no earlier OPE study. Prior OPE discussion: isym-attack M9 (minor; B pins the theory, so the missing OPE
is a faithfulness gap, not an escape), pre-publication review §4 (JW comparison: "weaker: no OPE") and §5 item 8.

## 1. Candidates (task 1)

### 1.1 Stress-tensor two-point function (rank 1)

**Statement.** For all $i,j,k,l\in\{1,2,3,t\}$,
$$\lim_{r\to0^+} r^8\,\langle T_{ij}(-\tfrac r2e_t)\,T_{kl}(\tfrac r2e_t)\rangle_c=\frac{4\dim G}{\pi^4}\,I_{ij,kl}(e_t),$$
$$I_{ij,kl}(\hat x)=\tfrac12\big(I_{ik}I_{jl}+I_{il}I_{jk}\big)-\tfrac14\delta_{ij}\delta_{kl},\qquad I_{ij}(\hat x)=\delta_{ij}-2\hat x_i\hat x_j .$$
On the time axis: $(tt,tt)=\tfrac34$, $(12,12)=\tfrac12$, $(t1,t1)=-\tfrac12$, $(11,11)=\tfrac34$, $(11,22)=-\tfrac14$,
$(tt,11)=-\tfrac14$ (times $4\dim G/\pi^4$). Signs: $T_{tt}$ and $T_{12}$ are reflection-even Hermitian, so positive;
the Euclidean $T_{t1}$ is $i$ times a Hermitian field, so negative. This matches reflection positivity.

**Leading-order derivation.** The stress tensor is a finite operator with no anomalous dimension (Zoller–Chetyrkin
§2, citing [16] of theirs: Collins–Duncan–Joglekar). So $\langle TT\rangle(x)=x^{-8}\Psi(\bar g(1/|x|))$ with
$\Psi(0)$ the free value. At $g=0$ the theory is $\dim G$ free Maxwell fields, a conformal theory with
$\langle T_{\mu\nu}(x)T_{\rho\sigma}(0)\rangle=C_T I_{\mu\nu,\rho\sigma}(x)/x^8$; $C_T=4/\pi^4$ per Maxwell field
(computed, §2). Corrections are $O(\bar g^2)=O(1/L)$. **There is no log suppression**: the limit is a pure number
times the tensor. This is a cleaner exact law than the trace law. It is the "$T\times T\to1$" OPE coefficient.

**Conventions.** Independent of the representation, trace form and coupling normalization (no coupling appears),
of $\sigma$ (quadratic in T), of $\Lambda$. Depends on: Ward normalization (fixed), the distance being $r$ (it is:
`timePair`), Euclidean components (the Target's Ward identity is Euclidean, so its `Tij` are the Euclidean components).

**Scheme, contact, improvement risk.** Contact terms live at $x=0$ and are invisible at separated points. The Ward
identity fixes T up to identically conserved terms $\partial\partial Y$; in pure YM every gauge-invariant local field
has dimension $\ge4$, so any such term has dimension $\ge6$ and makes $r^8\langle TT\rangle$ diverge; the prover
uses the same `Tij` as for the trace law, which already excludes improvements (constants note §1). Nonperturbative
(condensate) corrections are relatively $O(r^4)$. Risk of the law being false for real YM: **very low** (it needs only
that the UV limit is free gluons, a weaker input than the trace law, which also needs the running-coupling factor).

**Power.** Excludes on its own every theory with vanishing connected two-point functions (trivial, gauge-blind),
proved in the proposal file. It counts the UV degrees of freedom ($2\dim G$ polarizations) and checks conformal
structure at short distance. It does NOT test interaction: $\dim G$ free photons pass it (and fail the trace law,
$\Theta=0$). So it complements the trace law: the trace law fixes the interaction strength, the TT law the field
content. It cannot tell $\mathfrak{so}(2n+1)$ from $\mathfrak{sp}(2n)$ (same dimension); neither can the trace law.
Part B fixes the group anyway.

### 1.2 Next-to-leading trace law (rank 2)

**Statement.** $\displaystyle\lim_{r\to0^+}\frac{L}{\log L}\Big(r^8L^2\langle\Theta(x)\Theta(0)\rangle_c-A\Big)=-\frac{102}{121}A$,
$A=3\dim G/\pi^4$, $L=\log(1/r)$.

**Derivation.** $\Theta$ is RG-invariant, so $\langle\Theta\Theta\rangle=r^{-8}\Phi(\bar g(1/r))$ with
$\Phi(g)=(\beta(g)/2g)^2\,\tfrac{48\dim G}{\pi^4}(1+k_1g^2+\dots)$ (ZC eq. 4.4: $\langle T^\mu_\mu T^\nu_\nu\rangle
=4\beta^2 Q^4\Pi_{GG}$). Two-loop running: $1/\bar g^2=2b_0L+(b_1/b_0)\log L+O(1)$, so
$\bar g^4=(2b_0L)^{-2}\big(1-(b_1/b_0^2)\log L/L+O(1/L)\big)$. The two-loop term of $\beta/2g$ and $k_1$ give only
$O(1/L)$. Hence the coefficient of $\log L/L$ is $-b_1/b_0^2=-2\cdot\tfrac{51}{121}=-\tfrac{102}{121}$, universal
(the first two β coefficients are scheme-independent; $\Lambda$, $\mu=c/r$, $k_1$, $b_2$ drop out).

**Risk.** Low: it uses only the RG structure and the two universal coefficients, the same inputs as the Target's
`TwoLoopRunning`. It needs the perturbative asymptotic expansion of $\Phi$ to relative order $\bar g^2$ with an
$o(\log L/L)$ remainder, which is the standard expectation. Convergence is like $1/\log L$ (very slow, but a limit is a
limit). **Power:** ties the continuum correlator to the two-loop β-function (today only the bare lattice coupling is
tied to it). Excludes nothing new given Part B; a faithfulness gain. Proved in the proposal: it implies the leading law.

### 1.3 Collinear three-point function of $T_{tt}$ (rank 3)

**Statement.** $\displaystyle\lim_{r\to0^+} r^{12}\langle T_{tt}(-re_t)\,T_{tt}(0)\,T_{tt}(re_t)\rangle_c=-\sigma\,\frac{3\dim G}{8\pi^6}.$

**Derivation.** Leading order = free Maxwell, $T_{tt}=\tfrac12(E_E^2-B^2)=-H$ for $\sigma=1$; on the time axis
$\langle E_iE_j\rangle=\langle B_iB_j\rangle=\delta_{ij}/(\pi^2\tau^4)$ (Minkowski), $\langle E_iB_j\rangle=0$, so
$\langle HHH\rangle_c=\tfrac18\cdot8\cdot6\,/(\pi^6 r^4r^4(2r)^4)=3/(8\pi^6r^{12})$ per gluon. Odd in T, so the sign
follows $\sigma$. Also $\langle T_{12}T_{12}T_{tt}\rangle_c=-\sigma/(4\pi^6)$ per gluon (collinear).

**Power.** Sees more than $C_T$: 12 conformal scalars have the same $C_T$ but give $-17/12$ instead of $-3/8$
(`q28_scalar_control.py`). In CFT language, $\langle TTT\rangle$ fixes the free-field content $(n_s,n_f,n_v)$
(Osborn–Petkou, general knowledge), the TT law only $C_T$. **Risk:** moderate, only from conventions (the sign tie to
σ, checked numerically for the free field; a three-point function in Lean has more places for a slip). Recommend only
after an outside check.

### 1.4 Topological density (rank 4, not stateable)

$q=\frac{g^2}{64\pi^2}\epsilon_{\mu\nu\rho\sigma}F^a_{\mu\nu}F^a_{\rho\sigma}=\frac{1}{32\pi^2}\epsilon\,\mathrm{tr}(F_{\rm geo}F_{\rm geo})$
(SU(N), $\mathrm{tr}\,T^aT^b=\tfrac12\delta$; integer charge). Free: $\langle\epsilon FF(x)\,\epsilon FF(0)\rangle_c=-192\dim G/(\pi^4x^8)$,
i.e. exactly $-4$ times $\langle F^2F^2\rangle$ (in Euclidean signature the self-dual and anti-self-dual parts pair
with each other only). With $\bar g^2=24\pi^2/(11C_AL)$:
$$\lim_{r\to0}r^8L^2\langle q(x)q(0)\rangle_c=-\frac{27\dim G}{121\pi^4C_A^2}\quad\Big(\text{SU(2)}: -\tfrac{81}{484\pi^4};\ \text{SU(3)}: -\tfrac{24}{121\pi^4}\Big),$$
with $C_A=h^\vee$ in the normalization where $q$ integrates to integers (for general G this normalization, long roots of
length² 2, is general knowledge, not re-derived). Negative, as reflection positivity requires for a reflection-odd
field (Seiler–Stamatescu; Vicari–Panagopoulos Phys. Rep. 470 (2009) 93, general knowledge). Unlike the trace law, it
depends on $h^\vee$, so it would tell $\mathfrak{so}(2n+1)$ from $\mathfrak{sp}(2n)$.

**Why not stateable:** the Target names no topological density; its normalization is fixed only by the integrality
of $\int q$ (not a local condition, and the lattice $q_L$ needs a multiplicative renormalization); the Target's
symmetry group has no parity to single out pseudoscalars. Any "∃ field Q with this law" would let Q be rescaled to
any constant. Keep as documentation and an expert question (would the Target gain from a θ-structure?).

### 1.5 $\Theta\times\Theta\to\Theta$ (rank 5) and others

$\langle F^2F^2F^2\rangle_c=0$ in the free theory at every configuration (A: non-collinear triangle and collinear;
B: collinear). Reason: in Euclidean signature the free propagator pairs $F^+$ only with $F^-$, and a three-cycle cannot
alternate. So the leading $\Theta\Theta\Theta$ and the $\Theta\times\Theta\to\Theta$ coefficient start one order higher
(an interaction vertex), and their constant needs a genuine two-loop computation: **not recommended**. Likewise
$\langle qq\Theta\rangle$ vanishes at this order. A squeezed-limit OPE coefficient would in any case need angular
averaging to remove the spin-2 channel (T appears in $\Theta\times\Theta$ at the same order).

Other natural laws considered: $\langle\Theta T_{kl}\rangle$ (implied: $r^8\langle\Theta T\rangle\to0$, the trace of
law 1, proved consistent in Lean as `ttStructure_trace`); $\langle F^2F^2\rangle$ alone (F² unnormalized: not
stateable; Θ is the normalized version).

## 2. Two independent checks of each constant (task 2)

Scripts in `notes/scripts/`, all run 2026-11-27 on the maintainer's computer (nice 19, one core, under 2 min total):

| script | method | result |
|---|---|---|
| `q28_free_correlators.py` | A: Euclidean position-space Wick contraction, exact SymPy, $F$-propagator from $D=1/(4\pi^2x^2)$ | $\langle F^2F^2\rangle=48/\pi^4$ (calibration = constants note); all 256 components $\langle T_{mn}T_{ps}\rangle(e_t)=(4/\pi^4)I(e_t)$, 0 mismatches; generic direction $(1,2,-2,0)/3$: 0 mismatches; scaling $2^{-8}$; $\sum_iT_{ii}\equiv0$; $\langle\epsilon FF\,\epsilon FF\rangle=-192/\pi^4$ (also off-axis); $\langle F^2\epsilon FF\rangle=0$; $\langle T_{tt}T_{tt}T_{tt}\rangle_{\rm coll}=-3/(8\pi^6)$; $\langle F^2F^2F^2\rangle=0$ (triangle and collinear); $\langle\epsilon FF\epsilon FF F^2\rangle=0$; $\langle T_{12}T_{12}T_{tt}\rangle=-1/(4\pi^6)$ |
| `q28_modesum.py` | B: Minkowski Hilbert space, photon mode sums (angular and radial integrals by SymPy), Hermitian $H$, $T^M_{ij}$, $E\times B$, $E\cdot B$, then the Euclidean map | every time-axis number of A reproduced: 48, 3, 2, −2, 3, −1, −1, −192, −3/8, −1/4, 0 |
| `q28_ward_sign.py` | numerical flux of $\langle T_{ij}F_{ab}F_{cd}\rangle$ through 3-spheres (24×24×48 Gauss–Legendre) vs $\partial_j\langle FF\rangle$ | $\sigma=+1.00000000$ for $T=FF-\tfrac14\delta F^2$ (two nonzero components; same flux at $R=0.5$ and $0.9$: conservation); the third test component is identically 0 (uninformative) |
| `q28_ft_check.py` | C: Fourier transform of $(4/\pi^4)I_{\mu\nu,\rho\sigma}(x)/x^8$ (log part, exact) vs Zoller–Chetyrkin | matches $-\frac{1}{160\pi^2}t_T^{\mu\nu;\rho\sigma}(q)\ln q^2$ per gluon on 9 components (two momentum directions), i.e. ZC eq. (4.1) $Q^2\frac{d}{dQ^2}C_0^{(T)}=-\frac{1}{16\pi^2}\frac{n_g}{10}$ at $n_f=0$, with their $t_T$ of eq. (3.4); calibration $\langle F^2F^2\rangle\leftrightarrow$ ZC eq. (4.6) |
| `q28_running.py` | symbolic series + numerical RG flow (3 schemes: $b_2$, start value, $k_1$ varied) | $\log L/L$ coefficient $-102/121$ symbolically; numerically $-0.84302, -0.84299, -0.84306$ at $L=10^9$ vs $-0.84298$; $\langle qq\rangle$ law $-27\dim G/(121\pi^4C_A^2)$; free $\langle qq\rangle$ agrees exactly with the $T=0$ spectral function of Laine et al. |
| `q28_scalar_control.py` | 12 conformal scalars (improved T) | same $C_T$ ($\langle T_{tt}T_{tt}\rangle\pi^4=3$), different three-point ($-17/12$ vs $-3/8$) |

Literature cross-checks (read, PDFs as data):
* **$C_T$**: M.F. Zoller, K.G. Chetyrkin, "OPE of the energy-momentum tensor correlator in massless QCD",
  JHEP 12 (2012) 119, arXiv:1209.1516, eqs. (1.1), (2.4), (3.4), (3.5), (4.1): LO $Q^2\,dC_0^{(T)}/dQ^2=-n_g/(160\pi^2)$
  ($n_f=0$); matched exactly by C including the tensor structure. Their ratio gluon : Dirac quark $=\tfrac1{10}:\tfrac1{20}$
  agrees with the free-field $C_T$ ratios vector : Dirac : real scalar $=12:6:1$ (Osborn–Petkou, Ann. Phys. 231
  (1994) 311; general knowledge, not re-fetched), and with $c=\pi^4C_T/40$, $c_{\rm vector}=1/10$ (Duff; general
  knowledge).
* **$\langle qq\rangle$ free part**: M. Laine, L. Niemi, S. Procacci, K. Rummukainen, "Shape of the hot topological
  charge density spectral function", JHEP 11 (2022) 126, arXiv:2209.13804: their eq. (2.1)
  $\chi=c_\chi\epsilon g^2F^aF^a$, $c_\chi=1/(64\pi^2)$, and the continuum vacuum spectral function in the footnote to
  eq. (A.21), $\rho=d_Ac_\chi^2g^4\omega^4/\pi$ (at $T=0$). The zero-momentum Euclidean correlator from it equals
  the space integral of our position-space result exactly ($3d_Ag^4/(512\pi^6\tau^5)$). Sign: Euclidean negativity
  (Seiler–Stamatescu 1987; Seiler, PLB 525 (2002) 355; Vicari–Panagopoulos, Phys. Rep. 470 (2009) 93; general knowledge, not re-read; hep-lat/0505004 treats the 2D O(3) model, not 4D YM).
* **Trace structure**: ZC eqs. (4.2)–(4.6) (the scalar part is $\beta^2$ times the $G^2$ correlator at leading order)
  confirm the form used in 1.2.

## 3. Lean drafts (task 3)

File `decouple/OPEProposal.lean` (268 lines; imports `IsYangMills`, `IsYangMillsControls`; NOT in the lakefile
roots, imported by nothing). Contents:

* Definitions: `OPE.inversionTime`, `OPE.kron`, `OPE.ttStructure`, `OPE.timePoint`; `Candidate.connectedPair`
  (two fields at `timePair r`), `connectedThreeCollinear` (cumulant of one field at $-r,0,r$);
  `StressTwoPointLawWith Tij c` / `StressTwoPointLaw g Tij` (law 1); `TraceNLOLawWith Θ A a` / `TraceNLOLaw g Θ`
  (law 2); `StressThreePointLawWith` / `StressThreePointLaw g Tij σ` (law 3);
  `StressAndInteractionOPE g` (reviewed Part C ∧ law 1 ∧ law 2), `IsYangMillsOPE`, `MillenniumYangMillsOPE`.
* Controls (proofs written, not compiled):
  - sanity instances `ttStructure_tt = 3/4`, `_shear (01,01) = 1/2`, `_mixed (t0,t0) = −1/2`, `_offdiag (00,11) = −1/4`;
    `ttStructure_trace`: $\sum_i I_{ii,kl}=0$ (law 1's trace is 0, consistent with the trace law);
  - mutants: `stressTwoPoint_amplitude_unique`, `not_stressTwoPoint_mutant` (any $c\ne4\dim G/\pi^4$ incompatible),
    `stressTwoPoint_half_mutant` ($2\dim G/\pi^4$, the misremembered Osborn–Petkou value, is false given law 1);
    `traceNLO_coeff_unique` (e.g. $+102/121$ or the one-loop-only $0$ excluded); `not_stressThree_sign_mutant`
    (flipping σ is incompatible);
  - witnesses: `not_stressTwoPoint_of_connected_zero` (trivial/blind theories fail law 1 alone);
    `IsYangMillsOPE.toIsYangMills`, `millenniumOPE_imp` (the strengthened clause implies the reviewed one: it can
    admit NO new witness, so free fields, generalized free fields and Wick polynomials stay excluded by
    `NotWickOfFree` and the trace law exactly as before); `traceNLO_imp_trace` (law 2 implies the trace law);
    `connectedPair_self` (agrees with `connectedTwo`).
* **Compile status: NOT REACHED.** `gh codespace ssh` → HTTP 402 [free compute quota used up; message redacted:
  codespace" (November free quota exhausted; SESSION.md item 6 predicted it). Nothing charged; no other compute
  route tried (the brief named only the Codespace). Uncertain spots to watch when compiling: the Mathlib names
  `tendsto_inv_nhdsGT_zero` and `Real.isLittleO_log_id_atTop` at rev 81a5d257; `norm_num [.., Fin.ext_iff]` closing
  the `ttStructure` evaluations (fallback: `simp [..]; norm_num` or `decide`-style `fin_cases`); the `field_simp` step
  in `traceNLO_imp_trace`. Source scan: no `sorry`, `axiom`, `native_decide`.

Witness check beyond Lean: free Maxwell ($\dim G$ copies) passes law 1 and law 3 but fails the trace law ($\Theta=0$)
and `NotWickOfFree`; GFFs and Wick polynomials are excluded as before (conjunction). No candidate law can admit a new
witness, since each is an added conjunct.

## 4. Risk table

| law | false-for-YM risk | main convention risk | proof-burden added |
|---|---|---|---|
| 1 TT | very low (needs only free UV) | Euclidean components of T (fixed by the Ward identity) | small relative to the trace law (same machinery, no log) |
| 2 NLO | low | none beyond the trace law ($102/121=2\cdot51/121$) | needs the $\bar g^2$-correction control of $\Phi$; slow $1/\log L$ convergence |
| 3 TTT | low physically | sign tie to σ (checked for the free field) | three-point control |
| 4 qq | low physically | integer-charge normalization for general G | not stateable |

## 5. (b) Feasibility of a general OPE clause (task 4)

**What is rigorously known.**
* Perturbation theory, order by order: Zimmermann (normal products, OPE as an asymptotic expansion to all orders,
  1970–73; general knowledge); Hollands–Kopper 2012 and Holland–Hollands–Kopper 2016 for $\varphi^4_4$: at each loop
  order the OPE even **converges** at finite distance, with explicit remainder bounds; Holland–Hollands 2015:
  associativity and a recursion for the coefficients; **Fröb–Holland 2016: Euclidean Yang–Mills, all-order existence
  of the OPE as a short-distance expansion, closing on gauge-invariant operators**, with Fröb–Holland–Hollands bounds.
  All are formal power series in $g$: nothing is said about the nonperturbative theory.
* Axiomatic: Bostelmann 2005: in algebraic QFT, a microscopic phase-space condition implies an OPE as an asymptotic
  expansion (existence, coefficients not computed).
* Constructive: 2D conformal theories (vertex-operator algebras; Liouville via the probabilistic DOZZ/bootstrap
  program; general knowledge); 2D sine-Gordon below $4\pi$, derivative fields, Karrila–Virtanen–Webb 2025. No
  constructive OPE known to me in $\varphi^4_3$, 2D Gross–Neveu or any 4D interacting theory (not searched
  exhaustively; mark as unknown).
* 4D YM nonperturbatively: nothing; not even the trace law is proved.

**Possible forms of a clause.**
1. *Existential OPE* (Wilson/Bostelmann form): for all fields $A,B$ and every $N$, finitely many fields $C_k$ of the
   theory and coefficient functions $c_k$ such that for all other fields at fixed separated points $y$ (in compacts
   away from 0)
   $$\Big|\langle A(x)B(0)\,\Phi(y)\rangle-\sum_k c_k(x)\langle C_k(0)\Phi(y)\rangle\Big|\le K_{\Phi,y}\,|x|^N\quad(|x|\to0).$$
   Expected true for YM: yes (perturbatively Fröb–Holland; nonperturbatively the standard belief; the remainder is a
   power because nonperturbative effects enter only through the condensates, i.e. through $\langle C_k\Phi\rangle$,
   and the coefficients may carry any logs). Renormalons are no obstacle to existence (they obstruct only the
   perturbative computation of $c_k$). A caveat from the literature (Novikov–Shifman–Vainshtein–Zakharov, "Wilson's
   OPE: can it fail?", Nucl. Phys. B249 (1985) 445; general knowledge, not re-read): the OPE holds when the condensates
   are defined with a separation scale; small-size instanton effects are regular in pure YM.
   **Value:** low. A generalized free field and Wick polynomials of GFFs satisfy it (Taylor expansion of Wick
   products), so it excludes none of the known non-YM witnesses; Part B already pins the theory. **Burden:** large;
   no interacting 4D theory has a nonperturbative OPE theorem.
   **Risk of falsity:** low-moderate, from details: uniformity in $y$, the requirement that the $C_k$ be fields of
   the theory (needs `closed` to contain all composite operators, expert Q3), and whether $N$ arbitrary is right in
   the presence of $\log$s (it is, if $c_k$ may be arbitrary functions).
2. *Prescribed singularities* (JW's wording): the $c_k$ equal free-field coefficients times the RG factors
   $(\bar g^2)^{\gamma_k/(2b_0)}$ to leading log. Needs (i) a correspondence between the Target's fields (lattice
   limits) and classical polynomials in $F$ and covariant derivatives, dimension by dimension (JW's own footnote
   says it is only dimension-by-dimension), (ii) one-loop anomalous dimension matrices for every operator, (iii)
   renormalized perturbation theory as a formal object in Lean. **Not yet.**
3. *Specific leading laws* (this study, part a): the stress tensor sector only, where normalization is fixed by the
   Ward identity and no operator identification is needed. **Feasible now.**

**Verdict (b): feasible in a weakened form (form 1), but not recommended now; the faithful form (2) is not yet
feasible.** Recommendation: adopt part (a) laws (law 1, optionally law 2) as the Target's "stress tensor with prescribed
local singularities", document form 1 and form 2 as the remaining gap, and ask the expert (Q5 below).

## 6. Open questions for an outside expert

1. Is $\lim r^8\langle T_{ij}(x)T_{kl}(0)\rangle_c=(4\dim G/\pi^4)I_{ij,kl}(\hat x)$ (Euclidean, Ward-normalized,
   connected) the exact UV law of pure YM, with corrections $O(1/\log)$? Any subtlety from the Euclidean
   $T_{4j}$ components, improvement terms, or the non-renormalization of T in the lattice-defined theory?
2. Is the $\log L/L$ coefficient $-b_1/b_0^2=-102/121$ of $r^8L^2\langle\Theta\Theta\rangle/A$ robust (no other
   source of $\log L/L$)? Is a clause that converges like $1/\log L$ acceptable in a formal target?
3. Would you include a three-point law ($\langle TTT\rangle$) to fix the UV field content beyond $C_T$? Is the sign
   convention $-\sigma\cdot3\dim G/(8\pi^6)$ for the collinear $T_{tt}$ cumulant right?
4. $\langle qq\rangle$: is $-27\dim G/(121\pi^4h^{\vee2})$ right for general G (integer-charge normalization)? Should a
   formal YM target name the topological density (it distinguishes $B_n$ from $C_n$, which the trace law cannot)?
5. General OPE: which form do you expect to be TRUE nonperturbatively for 4D YM (existential, with $O(|x|^N)$
   remainder; convergent?), and would you require it in a Millennium-problem statement?
6. Is the vanishing of $\langle F^2F^2F^2\rangle$ in free Maxwell theory (hence $\Theta\times\Theta\to\Theta$ starting at
   two loops) standard? (We believe so: $F^\pm$ selection rule.)

## 7. Recommended diff to the statement (for the user; NOT applied)

In `decouple/IsYangMills.lean`, Part C (`Candidate` namespace), add the definitions `OPE.inversionTime`, `OPE.kron`,
`OPE.ttStructure`, `Candidate.connectedPair` (and, if law 2 is taken, `TraceNLOLawWith`) verbatim from
`decouple/OPEProposal.lean`, and change `StressAndInteraction` as follows:

```diff
 def StressAndInteraction (g : GaugeGroup) : Prop :=
   ∃ (Tij : Axis → Axis → T.labels.carrier) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
     T.WardTranslation Tij σ ∧
     Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedTwo (∑ i, Tij i i) r) (𝓝[>] 0)
       (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) ∧
+    -- the full stress-tensor two-point function at short distance: dim g free gluons, C_T = 4/π⁴ each (no log)
+    (∀ i j k l : Axis, Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij i j) (Tij k l) r) (𝓝[>] 0)
+      (𝓝 ((4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * OPE.ttStructure i j k l : ℝ) : ℂ))) ∧
+    -- (optional) the next term of the trace law, fixed by the two-loop β-function: −b₁/b₀² = −102/121
+    T.TraceNLOLawWith (∑ i, Tij i i) (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121)) ∧
     T.NotWickOfFree (∑ i, Tij i i) ∧
```

plus docstring lines: "C: … the stress-tensor two-point function has the free-gluon law $(4\dim g/\pi^4)I_{ij,kl}$
(Jaffe–Witten's 'stress tensor … with prescribed local singularities' for T×T→1); the OPE in general is not
stated (study-ope-clauses-2026-11-27 §5)", and a row in the JW comparison: "weaker: no general OPE; the stress-tensor
two-point law and the trace law (LO + NLO) are stated". Process if approved: copy into `IsYangMills.lean` (and the
byte-identical copies listed in `copies.json`), update `IsYangMillsControls` (the `rintro` patterns gain two
conjuncts), compile, adversarial review of the new clause, Recheck.

## 8. What was not done or not verified

* Lean not compiled (Codespace 402); no `#print axioms`, no leanchecker. The file is a draft.
* No adversarial review of the new clauses (ROADMAP lists it; not in this brief's tasks).
* The general-G integer-charge normalization of q ($C_A=h^\vee$), Osborn–Petkou's $C_T$ table, Duff's $c$,
  NSVZ 1985 and the Seiler–Stamatescu negativity: general knowledge, not re-read.
* Bochicchio et al. 2025 and the 2025–2026 unrefereed claims: snippets only.
* The NLO law's premise (perturbative asymptotic expansion of Φ with an $o(\log L/L)$ remainder) is the standard
  expectation, not a theorem anywhere.
