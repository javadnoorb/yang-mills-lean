"""Q28, method B: the same constants from the MINKOWSKI Hilbert space (photon mode sums), independent of method A.

Free Maxwell field (one colour), Coulomb gauge mode expansion; vacuum Wightman functions at imaginary time
separation tau > 0 and zero spatial separation:
  <E_i(tau) E_j(0)> = int d^3k/((2pi)^3 2k) k^2 (delta_ij - khat_i khat_j) e^{-k tau}
  <B_i(tau) B_j(0)> = the same,      <E_i(tau) B_j(0)> ∝ int dOmega eps_ijl khat_l = 0.
The angular and radial integrals are done below by SymPy.  The Hermitian Minkowski operators are
  H = (E^2 + B^2)/2,  T^M_ij = -(E_i E_j + B_i B_j) + delta_ij H,  P_i = (E x B)_i,  E.B,  G2 = 2 (B^2 - E^2).
Map to the Euclidean Ward-normalized fields (sigma = +1, T_44 = -H; Euclidean E_E = i E_M up to sign):
  T^E_44 = -H,  T^E_ij = T^M_ij,  T^E_4j = (±i) P_j,  F2_E = G2,  epsFF_E = 8 E_E.B = (±8i) E.B.
Wick with a 6x6 covariance W(tau) for the components (E_1..3, B_1..3):
  <O1 O2>_c = 2 tr(K1 W K2 W),   <O1 O2 O3>_c = 8 tr(K1 W12 K2 W23 K3 W13)  (all W symmetric here).
"""
import sympy as sp

k, tau, th, ph = sp.symbols('k tau theta phi', positive=True)
khat = [sp.sin(th) * sp.cos(ph), sp.sin(th) * sp.sin(ph), sp.cos(th)]


def ang(f):
    return sp.integrate(sp.integrate(f * sp.sin(th), (th, 0, sp.pi)), (ph, 0, 2 * sp.pi))


rad = sp.integrate(k**3 * sp.exp(-k * tau), (k, 0, sp.oo)) / (2 * (2 * sp.pi)**3)
WEE = sp.Matrix(3, 3, lambda i, j: sp.simplify(rad * ang((1 if i == j else 0) - khat[i] * khat[j])))
eps3 = lambda i, j, l: sp.LeviCivita(i, j, l)
WEB = sp.Matrix(3, 3, lambda i, j: sp.simplify(rad * ang(sum(eps3(i, j, l) * khat[l] for l in range(3)))))
print("<E_i E_j>(tau) =", WEE[0, 0], "* delta_ij ; off-diagonal", WEE[0, 1], "; <E_i B_j> =", WEB)

W = lambda t: sp.diag(*([WEE[0, 0].subs(tau, t)] * 6))  # EB block vanishes on the time axis


def K(f):
    """quadratic form on (E1,E2,E3,B1,B2,B3) from a function of symbols."""
    v = sp.symbols('e1 e2 e3 b1 b2 b3')
    expr = sp.expand(f(v[:3], v[3:]))
    return sp.Matrix(6, 6, lambda i, j: sp.Rational(1, 2) * sp.diff(expr, v[i], v[j])), v


dot = lambda a, b: sum(ai * bi for ai, bi in zip(a, b))
KH, _ = K(lambda E, B: (dot(E, E) + dot(B, B)) / 2)
KT12, _ = K(lambda E, B: -(E[0] * E[1] + B[0] * B[1]))
KT11, _ = K(lambda E, B: -(E[0] * E[0] + B[0] * B[0]) + (dot(E, E) + dot(B, B)) / 2)
KT22, _ = K(lambda E, B: -(E[1] * E[1] + B[1] * B[1]) + (dot(E, E) + dot(B, B)) / 2)
KP1, _ = K(lambda E, B: E[1] * B[2] - E[2] * B[1])
KEB, _ = K(lambda E, B: dot(E, B))
KG2, _ = K(lambda E, B: 2 * (dot(B, B) - dot(E, E)))

two = lambda A, B_, t=1: sp.nsimplify(sp.simplify(2 * (A * W(t) * B_ * W(t)).trace()))
pi4 = sp.pi**4
print("calibration <G2 G2> * pi^4 (expect 48):", two(KG2, KG2) * pi4)
print("Euclidean <T44 T44> =  <H H>    * pi^4:", two(KH, KH) * pi4, " (method A: 3)")
print("Euclidean <T12 T12> = <T12 T12> * pi^4:", two(KT12, KT12) * pi4, " (method A: 2)")
print("Euclidean <T41 T41> = -<P1 P1>  * pi^4:", -two(KP1, KP1) * pi4, " (method A: -2)")
print("Euclidean <T11 T11>             * pi^4:", two(KT11, KT11) * pi4, " (method A: 3)")
print("Euclidean <T11 T22>             * pi^4:", two(KT11, KT22) * pi4, " (method A: -1)")
print("Euclidean <T44 T11> = -<H T11>  * pi^4:", -two(KH, KT11) * pi4, " (method A: -1)")
print("Euclidean <epsFF epsFF> = -64 <E.B E.B> * pi^4:", -64 * two(KEB, KEB) * pi4, " (method A: -192)")
# three-point, collinear at Euclidean times -1, 0, 1 (ordered; Wightman = Schwinger at ordered imaginary times)
three = lambda A, B_, C: sp.nsimplify(sp.simplify(8 * (A * W(1) * B_ * W(1) * C * W(2)).trace()))
print("Euclidean <T44 T44 T44> = -<H H H> * pi^6:", -three(KH, KH, KH) * sp.pi**6, " (method A: -3/8)")
print("Euclidean <T12 T12 T44> = -<T12 T12 H> * pi^6:", -three(KT12, KT12, KH) * sp.pi**6, " (method A: -1/4)")
print("<G2 G2 G2> * pi^6 (expect 0):", three(KG2, KG2, KG2))
