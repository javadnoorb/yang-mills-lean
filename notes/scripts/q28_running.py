"""Q28: running-coupling factors for the log-suppressed laws.

(1) The next-to-leading (ln L / L) term of the trace law.  With L = ln(1/(r Lambda)) and mu = 1/r,
    <Theta(x) Theta(0)>_c = r^-8 Phi(gbar),  Phi(g) = (beta(g)/(2g))^2 * 48 dimG/pi^4 * (1 + k1 g^2 + ...),
    beta(g)/g = -b0 g^2 - b1 g^4 - ...,  d(1/gbar^2)/dL = 2 b0 + 2 b1 gbar^2 + 2 b2 gbar^4 + ...
    Claim: r^8 L^2 <Theta Theta>_c = A (1 - (b1/b0^2) ln L / L + O(1/L)),  b1/b0^2 = 102/121, A = 3 dimG/pi^4,
    independent of k1, b2 (scheme), and of the constant in L (Lambda, mu = c/r).
    Check (a): symbolic asymptotic expansion.  Check (b): numerical integration of the RG flow with arbitrary
    scheme data, then the slope of L (f - 1) against ln L.
(2) The topological density q = (g^2/(64 pi^2)) eps F^a F^a (= g^2/(32 pi^2) F.Ftilde; tr T^a T^b = delta/2 for SU(N)):
    <q q>_c ~ (gbar^2/(64 pi^2))^2 * (-192 dimG/pi^4) / r^8, gbar^2 = 1/(2 b0 L), b0 = 11 C_A/(48 pi^2).
    Cross-check of the free part with the T = 0 spectral function of Laine-Niemi-Procacci-Rummukainen,
    JHEP 11 (2022) 126, arXiv:2209.13804, eq. (A.21) footnote: rho(omega) = d_A c_chi^2 g^4 omega^4 / pi,
    c_chi = 1/(64 pi^2): the zero-momentum Euclidean correlator int d^3x <q(tau,x) q(0)> = int_0^oo (d omega/pi)
    rho e^{-omega tau} must equal the space integral of |<q q>| (Hermitian Minkowski q; the Euclidean sign is -).
"""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

C, Lsym, lnL, eps = sp.symbols('C_A L lnL epsilon', positive=True)
b0 = 11 * C / (48 * sp.pi**2)
b1 = 34 * C**2 / (3 * (16 * sp.pi**2)**2)
print("b1/b0^2 =", sp.simplify(b1 / b0**2), "; 2 * 51/121 =", sp.Rational(102, 121))

# (1a) symbolic: 1/gbar^2 = 2 b0 L + (b1/b0) ln L + c0 + c1 lnL/L + ...  (c0 arbitrary: Lambda / scheme)
c0, k1, c1, c2 = sp.symbols('c0 k1 c1 c2')
u = sp.Symbol('u', positive=True)  # u = 1/L
G = 2 * b0 / u + (b1 / b0) * lnL + c0 + c1 * lnL * u + c2 * u      # 1/gbar^2
g2 = 1 / G
# f = r^8 L^2 <Theta Theta> / A = (2 b0 L)^2 (gbar^2 + (b1/b0) gbar^4)^2 (1 + k1 gbar^2 + ...)
f = ((2 * b0 / u) * (g2 + (b1 / b0) * g2**2))**2 * (1 + k1 * g2)
ser = sp.series(f.subs(lnL, sp.Symbol('lam')), u, 0, 2).removeO()
lam = sp.Symbol('lam')
ser = sp.expand(sp.simplify(ser))
print("f = r^8 L^2 <Theta Theta>/A expanded in u = 1/L (lam = ln L):", sp.collect(ser, [u, lam]))
print("coefficient of lam*u:", sp.simplify(ser.coeff(u, 1).coeff(lam, 1)), " (expect -102/121)")

# (1b) numerical: integrate dG/dL = 2 b0 + 2 b1 / G + 2 b2 / G^2 with arbitrary b2 and start value
Cv = 3.0
B0, B1 = float(b0.subs(C, Cv)), float(b1.subs(C, Cv))
for b2, G0, kk in [(0.0, 5.0, 0.0), (3e-4, 2.0, 0.7), (-2e-4, 9.0, -1.3)]:
    sol = solve_ivp(lambda Lv, y: [2 * B0 + 2 * B1 / y[0] + 2 * b2 / y[0]**2], [1.0, 1e9], [G0], rtol=1e-12,
                    atol=1e-12, dense_output=True)
    Ls = np.array([1e5, 1e6, 1e7, 1e8, 1e9])
    Gs = sol.sol(Ls)[0]
    g2s = 1 / Gs
    fs = ((2 * B0 * Ls) * (g2s + (B1 / B0) * g2s**2))**2 * (1 + kk * g2s)
    y = Ls * (fs - 1)
    slopes = np.diff(y) / np.diff(np.log(Ls))
    print(f"  b2={b2:+.0e} G0={G0} k1={kk:+.1f}: d[L(f-1)]/d ln L on decades 1e5..1e9:",
          np.round(slopes, 5), " (-> -102/121 =", round(-102 / 121, 5), ")")

# (2) topological density
dimG, hv = sp.symbols('dimG h', positive=True)
gb2 = 1 / (2 * b0 * Lsym)
qq = (gb2 / (64 * sp.pi**2))**2 * (-192 * dimG / sp.pi**4)
lead = sp.simplify(qq * Lsym**2)
print("lim r^8 L^2 <q q>_c =", lead, " ; SU(N) (C_A = N, dimG = N^2-1):",
      sp.simplify(lead.subs({C: sp.Symbol('N'), dimG: sp.Symbol('N')**2 - 1})),
      " ; SU(2):", sp.nsimplify(lead.subs({C: 2, dimG: 3})), " ; SU(3):", sp.nsimplify(lead.subs({C: 3, dimG: 8})))
# Laine et al. cross-check of the free part (coupling g fixed, not running)
g, tau, w, rr = sp.symbols('g tau omega r', positive=True)
cchi = 1 / (64 * sp.pi**2)
rho = dimG * cchi**2 * g**4 * w**4 / sp.pi
G_spec = sp.integrate(rho * sp.exp(-w * tau) / sp.pi, (w, 0, sp.oo))
pos = (g**2 / (64 * sp.pi**2))**2 * 192 * dimG / sp.pi**4  # |<q q>| * x^8, Hermitian Minkowski q
G_pos = sp.integrate(4 * sp.pi * rr**2 * pos / (tau**2 + rr**2)**4, (rr, 0, sp.oo))
print("Laine et al. spectral -> G(tau) =", sp.simplify(G_spec), " ; position space -> G(tau) =", sp.simplify(G_pos),
      " ; equal:", sp.simplify(G_spec - G_pos) == 0)
