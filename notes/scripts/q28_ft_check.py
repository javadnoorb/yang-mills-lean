"""Q28, literature check of C_T = 4/pi^4 per gluon against Zoller-Chetyrkin, JHEP 12 (2012) 119, arXiv:1209.1516.

ZC eq. (4.1), n_f = 0, leading order:  Q^2 d/dQ^2 C0^(T) = -(1/(16 pi^2)) n_g/10, with the correlator
i int d^4x e^{iqx} <T T(x) T(0)> = t_T^{mn;rs}(q) C0^(T)(Q^2) + (scalar part) + contact terms, eqs. (1.1), (3.4), (3.5),
t_T = eta_mr eta_ns + eta_ms eta_nr - (2/3) eta_mn eta_rs, eta_mn = q^2 g_mn - q_m q_n.
Euclidean: i d^4x_M = d^4x_E, so the Euclidean Fourier transform of our position-space law must have the
non-local part  -(1/(160 pi^2)) t_T(q) ln q^2  per colour (t_T with eta = q^2 delta - q q).

Position space (method A/B): G_mnrs(x) = (4/pi^4) I_mn,rs(x)/x^8.
Fourier transforms of the non-local (ln q^2) parts, from FT[1/x^4] = -pi^2 ln q^2 (+ const) and box(1/x^{2m}) =
4m(m-1)/x^{2m+2}, FT[box f] = -q^2 FT[f], x_a -> -i d/dq_a.  Polynomials in q (contact terms) are dropped.
"""
import itertools
import sympy as sp

q = sp.symbols('q0:4', real=True)
L = sp.Symbol('L')  # stands for ln q^2
q2 = sum(qi**2 for qi in q)

def ft_inv_power(m):
    """ln-part of FT[1/x^{2m}] as an expression in q and L (m >= 2)."""
    f = -sp.pi**2 * L
    c = 1
    for j in range(2, m):
        c *= 4 * j * (j - 1)
        f = -q2 * f
    return f / c

def dq(expr, a):
    """d/dq_a acting on an expression containing L = ln q^2 (dL/dq_a = 2 q_a / q^2)."""
    return sp.diff(expr, q[a]) + sp.diff(expr, L) * 2 * q[a] / q2

def ft_monomial(idx, m):
    """ln-part of FT[x_{idx...} / x^{2m}]: (-i d)^n."""
    e = ft_inv_power(m)
    for a in idx:
        e = dq(e, a)
    return sp.expand((-sp.I)**len(idx) * e)

def lnpart(e):
    return sp.simplify(sp.expand(e).coeff(L, 1))

d = lambda a, b: 1 if a == b else 0

def ft_G(m_, n_, r_, s_):
    """ln-part of FT of (4/pi^4) I_{mn,rs}(x)/x^8, I_mn = delta - 2 x_m x_n / x^2."""
    # I_mn,rs = 1/2 (I_mr I_ns + I_ms I_nr) - 1/4 delta_mn delta_rs, expand in monomials
    terms = []  # (coeff, index tuple, m) for x^idx / x^{2m}
    def Iprod(a, b, c, e):
        # (d_ab - 2 x_a x_b/x^2)(d_ce - 2 x_c x_e/x^2) / x^8
        return [(d(a, b) * d(c, e), (), 4), (-2 * d(c, e), (a, b), 5), (-2 * d(a, b), (c, e), 5), (4, (a, b, c, e), 6)]
    for cf, idx, m in Iprod(m_, r_, n_, s_) + Iprod(m_, s_, n_, r_):
        terms.append((sp.Rational(1, 2) * cf, idx, m))
    terms.append((-sp.Rational(1, 4) * d(m_, n_) * d(r_, s_), (), 4))
    tot = sum(cf * ft_monomial(idx, m) for cf, idx, m in terms if cf != 0)
    return sp.Rational(4) / sp.pi**4 * tot

Qs = sp.Symbol('Q', positive=True)
sub = {q[0]: 0, q[1]: 0, q[2]: 0, q[3]: Qs}
eta = lambda a, b: q2 * d(a, b) - q[a] * q[b]
tT = lambda a, b, c, e: eta(a, c) * eta(b, e) + eta(a, e) * eta(b, c) - sp.Rational(2, 3) * eta(a, b) * eta(c, e)
print("calibration: ln-part of FT[48/(pi^4 x^8)] =", sp.simplify(lnpart(48 / sp.pi**4 * ft_inv_power(4))),
      " (expect -q^4/(4 pi^2): ZC eq. 4.6 gives -q^4/(64 pi^2) for O1 = -F^2/4, times 16)")
bad = 0
for comp in [(0, 1, 0, 1), (0, 0, 0, 0), (3, 3, 3, 3), (0, 0, 1, 1), (0, 3, 0, 3), (1, 2, 1, 2)]:
    lhs = lnpart(ft_G(*comp)).subs(sub)
    rhs = sp.simplify((-1 / (160 * sp.pi**2) * tT(*comp)).subs(sub))
    ok = sp.simplify(lhs - rhs) == 0
    bad += (not ok)
    print(f"  component {comp}: FT ln-coefficient = {sp.simplify(lhs)} ; ZC -t_T/(160 pi^2) = {rhs} ; match = {ok}")
# also a generic momentum direction
subg = {q[0]: 1, q[1]: 2, q[2]: 2, q[3]: 0}
for comp in [(0, 1, 0, 1), (0, 3, 1, 2), (2, 2, 3, 3)]:
    lhs = lnpart(ft_G(*comp)).subs(subg)
    rhs = sp.simplify((-1 / (160 * sp.pi**2) * tT(*comp)).subs(subg))
    ok = sp.simplify(lhs - rhs) == 0
    bad += (not ok)
    print(f"  generic q=(1,2,2,0), component {comp}: {sp.simplify(lhs)} vs {rhs} ; match = {ok}")
print("mismatches:", bad)
