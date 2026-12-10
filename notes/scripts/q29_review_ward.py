"""Q29 review (independent of q28_*): does T = F F - 1/4 delta F^2 of free Euclidean Maxwell obey the Target's
WardTranslation with |sigma| = 1?  WardTranslation (IsYangMills.lean):
  sum_i int d_i chi(y) <T_ij(y) B(x0) q(x1)> dy = sigma * d_j^{x0} <B(x0) q(x1)>,  chi = 1 near x0, 0 near x1.
With chi -> indicator of the ball |y - x0| < R:  LHS = - oint_{|y-x0|=R} n_i <T_ij(y) B(x0) q(x1)> dS.
B = F_ab, q = F_cd (free, Wick).  Gauss-Legendre on S^3 (hyperspherical angles)."""
import numpy as np, itertools as it
def dd(z):  # d_m d_p (1/(4 pi^2 z^2)), z shape (...,4)
    z2 = np.sum(z*z, -1)[..., None, None]
    return (-2*np.eye(4)/z2**2 + 8*z[..., :, None]*z[..., None, :]/z2**3)/(4*np.pi**2)
def G(z):  # <F_mn(z) F_ps(0)>, shape (...,4,4,4,4)
    D = dd(z); I = np.eye(4)
    return -(np.einsum('ns,...mp->...mnps', I, D) - np.einsum('np,...ms->...mnps', I, D)
             - np.einsum('ms,...np->...mnps', I, D) + np.einsum('mp,...ns->...mnps', I, D))
def Tquad(i, j):  # list of (coef, A, B) with T_ij = sum coef F_A F_B
    L = [(1.0, (i, a), (j, a)) for a in range(4)]
    if i == j:
        L += [(-0.25, (a, b), (a, b)) for a in range(4) for b in range(4)]
    return L
def flux(j, ab, cd, x1, R, n=(36, 36, 72)):
    u, wu = np.polynomial.legendre.leggauss(n[0]); psi = (u + 1)*np.pi/2; wpsi = wu*np.pi/2
    v, wv = np.polynomial.legendre.leggauss(n[1]); th = (v + 1)*np.pi/2; wth = wv*np.pi/2
    w, ww = np.polynomial.legendre.leggauss(n[2]); ph = (w + 1)*np.pi; wph = ww*np.pi
    P, Th, Ph = np.meshgrid(psi, th, ph, indexing='ij')
    W = np.einsum('i,j,k->ijk', wpsi, wth, wph)*np.sin(P)**2*np.sin(Th)*R**3
    nvec = np.stack([np.sin(P)*np.sin(Th)*np.cos(Ph), np.sin(P)*np.sin(Th)*np.sin(Ph),
                     np.sin(P)*np.cos(Th), np.cos(P)], -1)
    y = R*nvec
    G0 = G(y); G1 = G(y - x1)
    tot = 0.0
    for i in range(4):
        f = 0.0
        for c, A, B in Tquad(i, j):
            f = f + c*(G0[..., A[0], A[1], ab[0], ab[1]]*G1[..., B[0], B[1], cd[0], cd[1]]
                       + G0[..., B[0], B[1], ab[0], ab[1]]*G1[..., A[0], A[1], cd[0], cd[1]])
        tot += np.sum(W*nvec[..., i]*f)
    return -tot
def rhs(j, ab, cd, x1, h=1e-5):
    e = np.zeros(4); e[j] = h
    g = lambda x0: G(x0 - x1)[ab[0], ab[1], cd[0], cd[1]]
    return (g(e) - g(-e))/(2*h)
x1 = np.array([0.4, -0.3, 0.2, 1.7])
rng = np.random.default_rng(1)
count = 0
for j in range(4):
    for ab, cd in [((0, 3), (0, 3)), ((1, 2), (1, 2)), ((0, 1), (1, 3)), ((2, 3), (0, 2)), ((0, 3), (1, 2))]:
        rv = rhs(j, ab, cd, x1)
        if abs(rv) < 1e-6: continue
        for R in (0.5, 0.9):
            lv = flux(j, ab, cd, x1, R)
            print(f"j={j} B=F{ab} q=F{cd} R={R}: LHS={lv:+.8f} RHS={rv:+.8f} sigma={lv/rv:+.6f}")
            count += 1
print("tests:", count)
