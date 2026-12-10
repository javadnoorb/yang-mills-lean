"""Q29 review (independent of q28_*): free Maxwell <T T> on the time axis, Euclidean Wick contraction.
Conventions: Euclidean, S = 1/4 int F^2, Feynman gauge <A_m(x) A_n(0)> = delta_mn/(4 pi^2 x^2).
T_mn = F_ma F_na - 1/4 delta_mn F_ab F_ab.  Points -r/2 e_t, +r/2 e_t, e_t = axis 3 (Lean timeAxis = Fin.last 3).
Compares all 256 components of r^8 <T_ij T_kl>_c with (4/pi^4) * ttStructure as coded in Lean."""
import sympy as sp, itertools as it
x = sp.symbols('x0:4', real=True)
r2 = sum(xi**2 for xi in x)
D = 1/(4*sp.pi**2*r2)
dd = [[sp.diff(D, x[m], x[p]) for p in range(4)] for m in range(4)]
d = lambda a, b: 1 if a == b else 0
# <F_mn(z) F_ps(0)> = -( d_ns D_mp - d_np D_ms - d_ms D_np + d_mp D_ns ),  D_mp = d_m d_p D(z)
def G(m, n, p, s):
    return -(d(n, s)*dd[m][p] - d(n, p)*dd[m][s] - d(m, s)*dd[n][p] + d(m, p)*dd[n][s])
pt = {x[0]: 0, x[1]: 0, x[2]: 0, x[3]: 1}   # separation r = 1 along time axis
Gv = {}
for m, n, p, s in it.product(range(4), repeat=4):
    Gv[(m, n, p, s)] = sp.nsimplify(sp.simplify(G(m, n, p, s).subs(pt)))
# T_mn as quadratic form sum c[(A,B)] F_A F_B, A=(a,b) ordered pairs
def Tcoef(m, n):
    c = {}
    for a in range(4):
        c[((m, a), (n, a))] = c.get(((m, a), (n, a)), 0) + 1
    for a, b in it.product(range(4), repeat=2):
        c[((a, b), (a, b))] = c.get(((a, b), (a, b)), 0) - sp.Rational(d(m, n), 4)
    return c
def corr(c1, c2):
    tot = 0
    for (A, B), u in c1.items():
        for (C, Dd), v in c2.items():
            tot += u*v*(Gv[A + C]*Gv[B + Dd] + Gv[A + Dd]*Gv[B + C])
    return sp.nsimplify(sp.simplify(tot))
# Lean definitions, literally
tA = 3
inv = lambda i, j: (-1 if i == tA else 1) if i == j else 0
kron = lambda i, j: 1 if i == j else 0
tt = lambda i, j, k, l: sp.Rational(inv(i, k)*inv(j, l) + inv(i, l)*inv(j, k), 2) - sp.Rational(kron(i, j)*kron(k, l), 4)
Tc = {(m, n): Tcoef(m, n) for m in range(4) for n in range(4)}
# calibration: <F^2 F^2>
F2 = {((a, b), (a, b)): 1 for a in range(4) for b in range(4)}
print("<F2 F2> * pi^4 =", sp.simplify(corr(F2, F2)*sp.pi**4), "(expect 48)")
bad = 0
for i, j, k, l in it.product(range(4), repeat=4):
    val = corr(Tc[(i, j)], Tc[(k, l)])
    want = 4/sp.pi**4*tt(i, j, k, l)
    if sp.simplify(val - want) != 0:
        bad += 1; print("MISMATCH", i, j, k, l, val, want)
print("256 components vs (4/pi^4) ttStructure: mismatches =", bad)
for lab, idx in [("(tt,tt)", (3, 3, 3, 3)), ("(t0,t0)", (3, 0, 3, 0)), ("(01,01)", (0, 1, 0, 1)), ("(00,00)", (0, 0, 0, 0)),
                 ("(00,11)", (0, 0, 1, 1)), ("(tt,00)", (3, 3, 0, 0)), ("(tt,t0)", (3, 3, 3, 0)), ("(01,02)", (0, 1, 0, 2))]:
    print(lab, "pi^4 r^8 <..> =", sp.simplify(corr(Tc[idx[:2]], Tc[idx[2:]])*sp.pi**4), " ttStructure =", tt(*idx))
print("trace sum_i tt(i,i,k,l) all zero:", all(sum(tt(i, i, k, l) for i in range(4)) == 0 for k in range(4) for l in range(4)))
print("sum_i T_ii identically zero (free):", all(sum(Tc[(i, i)].get(K, 0) for i in range(4)) == 0 for K in set().union(*[Tc[(i, i)].keys() for i in range(4)])))
