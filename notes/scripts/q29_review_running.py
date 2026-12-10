"""Q29 review (independent of q28_*): the log L / L coefficient of r^8 L^2 <Theta Theta>_c / A.
RG: <Theta(x)Theta(0)>_c = x^-8 Phi(a(mu = c/x)),  a = g^2,
Phi(a) = (beta(g)/(2g))^2 * 48 dim/pi^4 * (1 + k1 a),  beta(g) = -b0 g^3 - b1 g^5 - b2 g^7,  mu dg/dmu = beta,
b0 = 11 CA/(48 pi^2), b1 = 34 CA^2/(3 (16 pi^2)^2).  L = log(1/x).
Claim: (L/log L)(x^8 L^2 <..> - A) -> -(b1/b0^2) A,  A = 3 dim/pi^4,  b1/b0^2 = 102/121 for every group."""
import sympy as sp, mpmath as mp
CA, lam, dim, Ls = sp.symbols('C_A lambda dim L', positive=True)
b0 = 11*CA/(48*sp.pi**2); b1 = sp.Rational(34, 3)*CA**2/(16*sp.pi**2)**2
print("b1/b0^2 =", sp.simplify(b1/b0**2), "   b1/(2 b0^2) =", sp.simplify(b1/(2*b0**2)), "(TwoLoopRunning's 51/121)")
print("b1/b0^2 after g -> lam g (any trace form / C_A normalization):", sp.simplify((b1/lam**4)/(b0/lam**2)**2))
A = sp.simplify((b0/2)**2*(1/(2*b0*Ls))**2*48*dim/sp.pi**4*Ls**2)
print("leading amplitude A (Theta = -(b0 g^2/2) F^2, g^2 = 1/(2 b0 L), <F2F2> = 48 dim/pi^4) =", A, "(b0-free)")
# symbolic: eps = 1/L, lg = log L treated as independent (lg >> 1, eps*lg -> 0)
B0, B1, C, c, k1, eps, lg = sp.symbols('B0 B1 C c k1 epsilon lg', positive=True)
inva = 2*B0*(1/eps + sp.log(c)) + (B1/B0)*(lg + sp.log(1 + eps*sp.log(c))) + C   # 1/a, l = L + log c
a = 1/inva
ratio = ((B0*a + B1*a**2)/2)**2*(1 + k1*a)*48/eps**2/3    # x^8 L^2 <>/A (dim cancels)
ser = sp.expand(sp.series(ratio, eps, 0, 2).removeO())
print("coefficient of eps^0:", sp.simplify(ser.coeff(eps, 0)))
e1 = sp.expand(ser.coeff(eps, 1))
print("coefficient of eps*lg (log L/L):", sp.simplify(e1.coeff(lg, 1)), "  rest of eps^1 (no lg):", sp.simplify(e1.coeff(lg, 0)))
# numerics, arbitrary b2, k1, scale c and start value: l(u) = int du/(2b0 + 2b1/u + 2b2/u^2); solve l(u) = L + log c
mp.mp.dps = 60
def value(Lt, b2, k1v, u0, c, CAv=3):
    b0v = 11*CAv/(48*mp.pi**2); b1v = mp.mpf(34)/3*CAv**2/(16*mp.pi**2)**2
    F = lambda u: 1/(2*b0v + 2*b1v/u + 2*b2/u**2)
    # closed form of int F: u^2/(2 b0 u^2 + 2 b1 u + 2 b2) = 1/(2b0) - (b1 u + b2)/(b0 (2b0u^2+2b1u+2b2)); integrate exactly by quad on log grid
    ell = lambda u: mp.quad(F, mp.linspace(u0, u, 2) if u < 10*u0 else [u0] + [u0*mp.mpf(10)**k for k in range(1, int(mp.log10(u/u0)) + 1)] + [u])
    target = Lt + mp.log(c)
    u = mp.findroot(lambda u: ell(u) - target, 2*b0v*target)
    av = 1/u; g = mp.sqrt(av)
    Phi = ((b0v*av + b1v*av**2 + b2*av**3)/2)**2*48*(1 + k1v*av)   # dim/pi^4 factored with A
    return (Lt/mp.log(Lt))*(Lt**2*Phi/3 - 1)
for b2, k1v, u0, c in [(0, 0, 10, 1), (0.01, 5, 3, 2.0), (-0.002, -7, 50, 0.3)]:
    vals = [value(mp.mpf(10)**e, b2, k1v, u0, c) for e in (4, 8, 16, 32, 48)]
    print(f"b2={b2} k1={k1v} u0={u0} c={c}: L=1e4,1e8,1e16,1e32,1e48 ->", [mp.nstr(v, 6) for v in vals])
    # the remainder is c1/log L (the eps^1 term without lg): Richardson in 1/log L from the last two points
    l1, l2 = mp.log(mp.mpf(10)**32), mp.log(mp.mpf(10)**48)
    b = (vals[3] - vals[4])/(1/l1 - 1/l2); print("   extrapolated (v = a + b/log L):", mp.nstr(vals[4] - b/l2, 6))
print("target -102/121 =", mp.nstr(-mp.mpf(102)/121, 8))
