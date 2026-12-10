"""Q28 control: does the three-point law see more than C_T?  12 free conformally coupled real scalars have the
same C_T as one free Maxwell field (12 * 1/(3 pi^4) = 4/pi^4).  Compare <T_tt T_tt> and the collinear
<T_tt(-e_t) T_tt(0) T_tt(e_t)> (Euclidean, Ward-normalized, sigma = +1 sign as for the Maxwell tensor).

Improved Euclidean scalar tensor: T_mn = d_m phi d_n phi - (1/2) delta_mn (d phi)^2 - (1/6)(d_m d_n - delta_mn box) phi^2.
Wick on the jet (phi, d_a phi, d_a d_b phi) at each point; covariances are derivatives of D = 1/(4 pi^2 x^2).
"""
import itertools
import sympy as sp

x = sp.symbols('x0:4', real=True)
D = 1 / (4 * sp.pi**2 * sum(xi**2 for xi in x))
jet = [()] + [(a,) for a in range(4)] + [(a, b) for a in range(4) for b in range(4)]
J = len(jet)
TIME = 3

def cov(y):
    """<J_A(y) J_B(0)> = d^A_y d^B_0 D(y - 0) = (-1)^{|B|} d^{A+B} D (y)."""
    sub = dict(zip(x, y))
    M = sp.zeros(J, J)
    for i, A in enumerate(jet):
        for j, B in enumerate(jet):
            e = D
            for a in A + B:
                e = sp.diff(e, x[a])
            M[i, j] = (-1)**len(B) * e.subs(sub)
    return M

idx = {A: i for i, A in enumerate(jet)}
def K_T(m, n):
    K = sp.zeros(J, J)
    def add(A, B, c):
        K[idx[A], idx[B]] += sp.Rational(1, 2) * c
        K[idx[B], idx[A]] += sp.Rational(1, 2) * c
    dl = lambda a, b: 1 if a == b else 0
    add((m,), (n,), 1)
    for a in range(4):
        add((a,), (a,), -sp.Rational(1, 2) * dl(m, n))
    # -(1/6)(d_m d_n - delta box) phi^2 = -(1/3)(d_m phi d_n phi + phi d_m d_n phi) + (1/3) delta ((d phi)^2 + phi box phi)
    add((m,), (n,), -sp.Rational(1, 3))
    add((), (m, n), -sp.Rational(1, 3))
    if m == n:
        for a in range(4):
            add((a,), (a,), sp.Rational(1, 3))
            add((), (a, a), sp.Rational(1, 3))
    return K

Ktt = K_T(TIME, TIME)
et = (0, 0, 0, 1)
P1 = cov(et)
two = sp.nsimplify(sp.simplify(2 * (Ktt * P1 * Ktt * P1.T).trace()))
y1, y2, y3 = (0, 0, 0, -1), (0, 0, 0, 0), (0, 0, 0, 1)
Pd = lambda a, b: cov(tuple(ai - bi for ai, bi in zip(a, b)))
three = sp.nsimplify(sp.simplify(8 * (Ktt * Pd(y1, y2) * Ktt * Pd(y2, y3) * Ktt * Pd(y3, y1)).trace()))
print("one conformal scalar: <T_tt T_tt>(e_t) * pi^4 =", two * sp.pi**4, " (expect C_T I_tt,tt = (1/3)(3/4) = 1/4)")
print("one conformal scalar: <T_tt T_tt T_tt>_c collinear * pi^6 =", three * sp.pi**6)
print("12 scalars: <TT> * pi^4 =", 12 * two * sp.pi**4, " vs one Maxwell field 3 ;  <TTT> * pi^6 =",
      12 * three * sp.pi**6, " vs one Maxwell field -3/8")
