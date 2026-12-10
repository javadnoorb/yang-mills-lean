"""Q28: which sign sigma does the Target's translation Ward identity give for the Euclidean free Maxwell tensor
T_mn = F_ma F_na - (1/4) delta_mn F^2 ?  (Needed for the sign of the three-point law, which is odd in T.)

Target (IsYangMills.lean, WardTranslation):  sum_i int d_i chi(y) <T_ij(y) B(x0) q(xs)> dy = sigma d_j^{x0} <B(x0) q(xs)>,
chi = 1 near x0, 0 near xs.  Take chi -> indicator of the ball |y - x0| < R, so d_i chi = -n_i delta(|y-x0| - R):
  LHS = - oint_{|y-x0|=R} n_i <T_ij(y) B(x0) q(x1)> dS.
B = F_ab, q = F_cd (free field; F transforms as a tensor, and chi is constant near x0).  Numerical quadrature on S^3.
The flux must be the same for every R < |x1 - x0| (conservation), and the ratio LHS/RHS is sigma.
"""
import itertools
import numpy as np

def ddD(z):
    """d_m d_n D(z), D = 1/(4 pi^2 z^2)."""
    r2 = z @ z
    return (-2 * np.eye(4) / r2**2 + 8 * np.outer(z, z) / r2**3) / (4 * np.pi**2)

def dddD(z):
    """d_l d_m d_n D(z)."""
    r2 = z @ z
    I = np.eye(4)
    t = (8 * (np.einsum('l,mn->lmn', z, I) + np.einsum('m,ln->lmn', z, I) + np.einsum('n,lm->lmn', z, I)) / r2**3
         - 48 * np.einsum('l,m,n->lmn', z, z, z) / r2**4)
    return t / (4 * np.pi**2)

I4 = np.eye(4)
def FF(z):
    """<F_mn(z) F_ps(0)> as a 4x4x4x4 array."""
    d2 = ddD(z)
    return -(np.einsum('mp,ns->mnps', d2, I4) - np.einsum('ms,np->mnps', d2, I4)
             - np.einsum('np,ms->mnps', d2, I4) + np.einsum('ns,mp->mnps', d2, I4))

def dFF(z):
    """d/dz_l <F_mn(z) F_ps(0)>: index order l m n p s."""
    d3 = dddD(z)
    return -(np.einsum('lmp,ns->lmnps', d3, I4) - np.einsum('lms,np->lmnps', d3, I4)
             - np.einsum('lnp,ms->lmnps', d3, I4) + np.einsum('lns,mp->lmnps', d3, I4))

def T3(y, x0, x1, i, j, a, b, c, d):
    """<T_ij(y) F_ab(x0) F_cd(x1)>, free field (Wick)."""
    G0 = FF(y - x0)   # <F_..(y) F_..(x0)>
    G1 = FF(y - x1)
    # T_ij = F_ia F_ja - 1/4 delta F_kl F_kl ; contract the two F's of T with F_ab(x0), F_cd(x1) in both ways
    s = 0.0
    s += np.einsum('l,l->', G0[i, :, a, b], G1[j, :, c, d]) + np.einsum('l,l->', G1[i, :, c, d], G0[j, :, a, b])
    if i == j:
        s -= 0.25 * 2 * np.einsum('kl,kl->', G0[:, :, a, b], G1[:, :, c, d])
    return s

x0 = np.zeros(4)
x1 = np.array([0.3, -0.2, 0.5, 1.7])
ng = 24
gpsi, wpsi = np.polynomial.legendre.leggauss(ng)
psi = (gpsi + 1) * np.pi / 2; wpsi = wpsi * np.pi / 2
th = (gpsi + 1) * np.pi / 2; wth = wpsi.copy()
nph = 2 * ng
phs = np.arange(nph) * 2 * np.pi / nph; wph = 2 * np.pi / nph

def flux(R, j, a, b, c, d):
    tot = 0.0
    for p, wp in zip(psi, wpsi):
        for t, wt in zip(th, wth):
            for f in phs:
                n = np.array([np.sin(p) * np.sin(t) * np.cos(f), np.sin(p) * np.sin(t) * np.sin(f),
                              np.sin(p) * np.cos(t), np.cos(p)])
                y = x0 + R * n
                val = sum(n[i] * T3(y, x0, x1, i, j, a, b, c, d) for i in range(4))
                tot += wp * wt * wph * np.sin(p)**2 * np.sin(t) * R**3 * val
    return -tot

for (j, a, b, c, d) in [(3, 0, 1, 0, 1), (0, 0, 3, 1, 3), (2, 1, 2, 0, 3)]:
    rhs = dFF(x0 - x1)[j, a, b, c, d]  # d/dx0_j <F_ab(x0) F_cd(x1)>
    l1, l2 = flux(0.5, j, a, b, c, d), flux(0.9, j, a, b, c, d)
    print(f"j={j} F_{a}{b} F_{c}{d}:  LHS(R=0.5) = {l1:.10f}  LHS(R=0.9) = {l2:.10f}  RHS(d_j<FF>) = {rhs:.10f}"
          f"  sigma = {l1/rhs:.8f}")
