"""Q28, method A: free-gluon Wick contractions in EUCLIDEAN position space (exact, SymPy).

One colour of the free Maxwell field (Feynman gauge; the results are gauge invariant), propagator
  <A_m(x) A_n(0)> = delta_mn D(x),  D = 1/(4 pi^2 x^2),
  <F_mn(x) F_ps(0)> = -(d_m d_p delta_ns - d_m d_s delta_np - d_n d_p delta_ms + d_n d_s delta_mp) D(x).
A local quadratic operator is O = sum_{a,b} K_ab F_a F_b over the 16 ordered pairs a = (m,n) (K symmetric).
Connected functions (Wick, one colour):
  <O1(x1) O2(x2)>_c       = 2 tr(K1 P12 K2 P21)
  <O1(x1) O2(x2) O3(x3)>_c = 8 tr(K1 P12 K2 P23 K3 P31)
with (P_ij)_ab = <F_a(x_i) F_b(x_j)>.  For the gauge group the result is multiplied by dim G (one free copy
per colour at leading order).

Operators (Euclidean, sigma = +1 convention, see q28_ward_sign.py):
  F2   = F_ab F_ab                                  (sum over all a,b)
  T_mn = F_ma F_na - (1/4) delta_mn F2              (Ward-normalized, T_44 = -H)
  EFF  = eps_abcd F_ab F_cd                          (= 2 F.Ftilde with Ftilde = (1/2) eps F)

Run: python3 notes/scripts/q28_free_correlators.py
"""
import itertools
import sympy as sp

x = sp.symbols('x0:4', real=True)
r2 = sum(xi**2 for xi in x)
D = 1 / (4 * sp.pi**2 * r2)
dl = lambda m, n: 1 if m == n else 0
TIME = 3  # the time axis is the last index, as in the Target (timeAxis = Fin.last 3)

dd = [[sp.diff(D, x[m], x[n]) for n in range(4)] for m in range(4)]
FF_expr = {}
for m, n, p, s in itertools.product(range(4), repeat=4):
    FF_expr[(m, n, p, s)] = -(dd[m][p] * dl(n, s) - dd[m][s] * dl(n, p) - dd[n][p] * dl(m, s) + dd[n][s] * dl(m, p))
pairs = [(m, n) for m in range(4) for n in range(4)]


def P(y):
    """16x16 matrix <F_a(y) F_b(0)> at the point y (tuple of 4 sympy numbers)."""
    sub = dict(zip(x, y))
    return sp.Matrix(16, 16, lambda i, j: sp.nsimplify(FF_expr[pairs[i] + pairs[j]].subs(sub)))


def K_from(coeff):
    """coeff(a,b) -> symmetric 16x16 matrix."""
    K = sp.zeros(16, 16)
    for i, a in enumerate(pairs):
        for j, b in enumerate(pairs):
            K[i, j] += sp.Rational(1, 2) * (coeff(a, b) + coeff(b, a))
    return K


K_F2 = K_from(lambda a, b: 1 if a == b else 0)


def K_T(m, n):
    def c(a, b):
        val = 0
        # F_{m al} F_{n al}: a = (m, al), b = (n, al); symmetrized in (m,n) below
        if a[0] == m and b[0] == n and a[1] == b[1]:
            val += sp.Rational(1, 2)
        if a[0] == n and b[0] == m and a[1] == b[1]:
            val += sp.Rational(1, 2)
        if m == n and a == b:
            val -= sp.Rational(1, 4)
        return val
    return K_from(c)


def K_eps():
    return K_from(lambda a, b: sp.LeviCivita(a[0], a[1], b[0], b[1]))


def two(K1, K2, y):
    """<O1(y) O2(0)>_c, one colour."""
    Pm = P(y)
    Pt = Pm.T  # <F(0) F(y)>_ab = <F_b(y) F_a(0)> = P(y)_ba
    return sp.nsimplify(sp.simplify(2 * (K1 * Pm * K2 * Pt).trace()))


def three(K1, K2, K3, y1, y2, y3):
    def Pij(a, b):
        return P(tuple(ai - bi for ai, bi in zip(a, b)))
    return sp.nsimplify(sp.simplify(8 * (K1 * Pij(y1, y2) * K2 * Pij(y2, y3) * K3 * Pij(y3, y1)).trace()))


def Iten(xhat):
    I = lambda m, n: dl(m, n) - 2 * xhat[m] * xhat[n]
    return lambda m, n, p, s: sp.Rational(1, 2) * (I(m, p) * I(n, s) + I(m, s) * I(n, p)) - sp.Rational(1, 4) * dl(m, n) * dl(p, s)


pi4 = sp.pi**4
et = tuple(1 if i == TIME else 0 for i in range(4))
print("== calibration: <F2(x) F2(0)>_c at |x| = 1 (expect 48/pi^4):", two(K_F2, K_F2, et) * pi4, "/ pi^4")

KT = {(m, n): K_T(m, n) for m in range(4) for n in range(4)}

# (ii) stress tensor two-point function on the time axis: all 256 components vs C_T I(e_t)
CT = sp.Rational(4) / pi4
bad = 0
vals = {}
for m, n, p, s in itertools.product(range(4), repeat=4):
    v = two(KT[(m, n)], KT[(p, s)], et)
    vals[(m, n, p, s)] = v
    if sp.simplify(v - CT * Iten(et)(m, n, p, s)) != 0:
        bad += 1
print("== <T_mn(e_t) T_ps(0)>_c = (4/pi^4) I_{mn,ps}(e_t) for all 256 components? mismatches:", bad)
for lab, c in [("tt,tt", (3, 3, 3, 3)), ("12,12", (0, 1, 0, 1)), ("t1,t1", (3, 0, 3, 0)), ("11,11", (0, 0, 0, 0)),
               ("11,22", (0, 0, 1, 1)), ("tt,11", (3, 3, 0, 0))]:
    print(f"   <T_{lab}> * pi^4 =", vals[c] * pi4)

# same law in a generic direction (conformal structure, not only the time axis)
yg = (sp.Rational(1, 3), sp.Rational(2, 3), sp.Rational(-2, 3), 0)  # |y| = 1
bad = 0
for m, n, p, s in [(0, 1, 0, 1), (3, 3, 3, 3), (0, 3, 1, 2), (0, 0, 1, 1), (1, 2, 1, 2), (0, 1, 2, 3)]:
    v = two(KT[(m, n)], KT[(p, s)], yg)
    if sp.simplify(v - CT * Iten(yg)(m, n, p, s)) != 0:
        bad += 1
print("== generic direction y = (1,2,-2,0)/3: mismatches with (4/pi^4) I(y) on 6 components:", bad)

# scaling: |y| = 2 should give 2^-8
print("== scaling <T_12 T_12> at 2 e_t / at e_t (expect 1/256):",
      sp.simplify(two(KT[(0, 1)], KT[(0, 1)], tuple(2 * c for c in et)) / vals[(0, 1, 0, 1)]))

# trace: free T is traceless (operator identity), so <Theta ...> = 0 at leading order
Ktr = sum((KT[(i, i)] for i in range(4)), sp.zeros(16, 16))
print("== free trace sum_i K_T(i,i) == 0 (operator identity):", Ktr == sp.zeros(16, 16))

# (i) topological density: <eps FF(x) eps FF(0)>_c, expect -192/pi^4 (= -4 * 48)
Ke = K_eps()
print("== <epsFF(e_t) epsFF(0)>_c * pi^4 =", two(Ke, Ke, et) * pi4, " ; generic dir:", two(Ke, Ke, yg) * pi4)
print("   mixed <F2 epsFF>_c (expect 0):", two(K_F2, Ke, et))

# (iii) three-point functions
y1, y2, y3 = (0, 0, 0, -1), (0, 0, 0, 0), (0, 0, 0, 1)
v3 = three(KT[(3, 3)], KT[(3, 3)], KT[(3, 3)], y1, y2, y3)
print("== <T_tt(-e_t) T_tt(0) T_tt(e_t)>_c * pi^6 (expect -3/8, sigma = +1):", sp.nsimplify(v3 * sp.pi**6))
g1, g2, g3 = (0, 0, 0, 0), (1, 0, 0, 0), (0, 2, 0, 1)
print("== <F2 F2 F2>_c at a non-collinear triangle (expect 0, free selection rule):",
      three(K_F2, K_F2, K_F2, g1, g2, g3), "; collinear:", three(K_F2, K_F2, K_F2, y1, y2, y3))
print("== <epsFF epsFF F2>_c at the triangle (expect 0 as well):", three(Ke, Ke, K_F2, g1, g2, g3))
v12 = three(KT[(0, 1)], KT[(0, 1)], KT[(3, 3)], y1, y2, y3)
print("   (extra) <T_12 T_12 T_tt>_c collinear * pi^6 =", sp.nsimplify(v12 * sp.pi**6))
