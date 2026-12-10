"""Q32 review checks (independent code; no reuse of q28/q29 scripts).

1. Free Maxwell: r^8 <T_ij(x) T_kl(0)>_c at x = r e_t (time axis = index 3, as Lean's Fin.last 3),
   from the field-strength propagator obtained by differentiating D = 1/(4 pi^2 x^2); compared with
   (4/pi^4) * ttStructure(i,j,k,l) transcribed from Statement.lean; and <F^2 F^2> pi^4 r^8 = 48.
2. Constants: b1/b0^2 = 102/121, b1/(2 b0^2) = 51/121, A = 3 dim/pi^4 (b0-free).
3. TwoLoopRunning slope covariance for reducible faithful representations of SU(2):
   the Casimir computed in the trace form -Re tr(XY)/(n+1) scales exactly like the beta needed to keep the
   classical continuum action fixed.
4. Centre-flip suppression exponent for SU(2) in fund + m*adj (connected image, reducible rep).
"""
import itertools, math
import sympy as sp
import numpy as np
from fractions import Fraction as Fr

# ---------- 1. free Maxwell <TT> ----------
x = sp.symbols('x0:4', real=True)
r2 = sum(xi**2 for xi in x)
D = 1/(4*sp.pi**2*r2)
# <A_m(x) A_n(0)> = delta_mn D(x); <d_a A_b(x) d'_c A_d(0)> = -d_a d_c D delta_bd
dd = [[sp.diff(D, x[a], x[c]) for c in range(4)] for a in range(4)]
pt = {x[0]: 0, x[1]: 0, x[2]: 0, x[3]: 1}
ddv = [[sp.nsimplify(sp.simplify(dd[a][c].subs(pt))) for c in range(4)] for a in range(4)]
def dlt(a, b): return 1 if a == b else 0
# F_ab = d_a A_b - d_b A_a ; <F_ab(x) F_cd(0)>
G = {}
for a, b, c, d in itertools.product(range(4), repeat=4):
    val = (-ddv[a][c]*dlt(b, d) + ddv[a][d]*dlt(b, c) + ddv[b][c]*dlt(a, d) - ddv[b][d]*dlt(a, c))
    G[(a, b, c, d)] = sp.nsimplify(val)
# T_ij = F_ia F_ja - 1/4 delta_ij F_ab F_ab  (normal ordered); connected 2-pt = sum of the two cross contractions
def TT(i, j, k, l):
    tot = 0
    # quadratic forms: T_ij = sum_{(p,q),(s,t)} M^{ij}_{pq,st} F_pq F_st
    def M(i, j):
        m = {}
        for a in range(4):
            m[((i, a), (j, a))] = m.get(((i, a), (j, a)), 0) + 1
        if i == j:
            for a, b in itertools.product(range(4), repeat=2):
                m[((a, b), (a, b))] = m.get(((a, b), (a, b)), 0) - sp.Rational(1, 4)
        return m
    A, B = M(i, j), M(k, l)
    for (p, q), ca in A.items():
        for (s, t), cb in B.items():
            tot += ca*cb*(G[p+s]*G[q+t] + G[p+t]*G[q+s])
    return sp.nsimplify(sp.simplify(tot))
def inv(i, j): return (-1 if i == 3 else 1) if i == j else 0
def tts(i, j, k, l):
    return Fr(inv(i, k)*inv(j, l) + inv(i, l)*inv(j, k), 2) - Fr(dlt(i, j)*dlt(k, l), 4)
mism = 0
samples = {}
for i, j, k, l in itertools.product(range(4), repeat=4):
    v = TT(i, j, k, l)*sp.pi**4
    want = 4*sp.Rational(tts(i, j, k, l).numerator, tts(i, j, k, l).denominator)
    if sp.simplify(v - want) != 0:
        mism += 1
    if (i, j, k, l) in [(3,3,3,3),(3,0,3,0),(0,1,0,1),(0,0,1,1),(3,3,0,0),(3,3,3,0)]:
        samples[(i, j, k, l)] = v
print("1. Maxwell <TT>: mismatches vs (4/pi^4) ttStructure over 256 components:", mism)
print("   samples (x pi^4):", {k: str(v) for k, v in samples.items()})
F2F2 = 0
for (a, b), (c, d) in itertools.product(itertools.product(range(4), repeat=2), repeat=2):
    F2F2 += 2*G[(a, b, c, d)]**2
print("   <F^2 F^2>_c pi^4 r^8 =", sp.nsimplify(sp.simplify(F2F2*sp.pi**4)))
trace_tt = [sum(tts(i, i, k, l) for i in range(4)) for k, l in itertools.product(range(4), repeat=2)]
print("   sum_i ttStructure(i,i,k,l) all zero:", all(t == 0 for t in trace_tt))

# ---------- 2. constants ----------
CA, pi = sp.symbols('C_A pi', positive=True)
b0 = 11*CA/(48*pi**2); b1 = 34*CA**2/(3*(16*pi**2)**2)
print("2. b1/b0^2 =", sp.simplify(b1/b0**2), " b1/(2 b0^2) =", sp.simplify(b1/(2*b0**2)))
g2 = 1/(2*b0*sp.Symbol('L', positive=True))
A = (b0*g2/2)**2*48*sp.Symbol('dim')/pi**4*sp.Symbol('L')**2
print("   A = r^8 L^2 <Theta Theta> leading =", sp.simplify(A))

# ---------- 3. reducible representations ----------
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.array([[1, 0], [0, -1]], complex)
tf = [1j*s/2 for s in (s1, s2, s3)]                  # su(2), fundamental
def adj(X):  # adjoint action matrix in basis tf (real 3x3, as complex)
    M = np.zeros((3, 3), complex)
    for b in range(3):
        C = X@tf[b] - tf[b]@X
        # coefficients of C in basis tf: tr(tf_a^dag C)/tr(tf_a^dag tf_a)
        for a in range(3):
            M[a, b] = np.trace(tf[a].conj().T@C)/np.trace(tf[a].conj().T@tf[a])
    return M
def rep(X, m_adj, m_triv):
    blocks = [X] + [adj(X)]*m_adj + [np.zeros((1, 1), complex)]*m_triv
    n = sum(b.shape[0] for b in blocks); out = np.zeros((n, n), complex); o = 0
    for b in blocks:
        k = b.shape[0]; out[o:o+k, o:o+k] = b; o += k
    return out
def casimir_and_quadratic(m_adj, m_triv):
    gens = [rep(X, m_adj, m_triv) for X in tf]
    d = gens[0].shape[0]
    form = lambda X, Y: -np.trace(X@Y).real/d
    Gm = np.array([[form(a, b) for b in gens] for a in gens])
    w, V = np.linalg.eigh(Gm)
    ortho = [sum(V[i, k]*gens[i] for i in range(3))/math.sqrt(w[k]) for k in range(3)]
    cas = sum(form(a@c - c@a, a@c - c@a) for a in ortho for c in ortho)/3
    # quadratic coefficient of 1 - Re tr R(exp(eps X))/d for X = tf[0]:  (eps^2/2) * form(X,X)
    q = form(gens[0], gens[0])
    return cas, q, d
cf, qf, _ = casimir_and_quadratic(0, 0)
print("3. fundamental: Casimir", round(cf, 10), "(expected 2N^2 = 8)")
for (ma, mt) in [(0, 1), (0, 3), (1, 0), (2, 0), (1, 2)]:
    c, q, d = casimir_and_quadratic(ma, mt)
    # beta_R * q_R = beta_f * q_f keeps the classical action; slope ratio s_R/s_f = c/cf must equal q_f/q_R
    print(f"   fund+{ma}adj+{mt}triv (dim {d}): s_R/s_f = {c/cf:.10f}, needed beta ratio q_f/q_R = {qf/q:.10f}")

# ---------- 4. centre flips in fund + m adj ----------
print("4. SU(2) in fund + m adj: a link flipped by the centre -1 changes 6 plaquettes; fugacity a^E with")
for m in range(0, 6):
    c, q, d = casimir_and_quadratic(m, 0)
    s = 11*c/(24*math.pi**2)
    cost = 1 - (-2 + 3*m)/d          # 1 - Re tr_R(-1)/d
    E = 6*cost*s
    print(f"   m={m}: d={d}, s={s:.4f}, E = 6 s (1 - tr(-1)/d) = {E:.3f}  (local minimum of the action: {m >= 1}); "
          f"flipped links per physical volume ~ a^({E-4:.2f})")
