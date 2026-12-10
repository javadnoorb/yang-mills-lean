import sympy as sp
x=sp.symbols('x0:4',real=True); r2=sum(xi**2 for xi in x)
D=1/(4*sp.pi**2*r2)
d=lambda m,n: 1 if m==n else 0
dd=lambda m,n: sp.diff(D,x[m],x[n])
def FF(m,n,p,s):  # <F_mn(x) F_ps(0)>, d/dy = -d/dx
    return -(dd(m,p)*d(n,s)-dd(m,s)*d(n,p)-dd(n,p)*d(m,s)+dd(n,s)*d(m,p))
pt={x[0]:1,x[1]:0,x[2]:0,x[3]:0}   # unit distance on time axis
G=[[[[FF(m,n,p,s).subs(pt) for s in range(4)] for p in range(4)] for n in range(4)] for m in range(4)]
S=sum(G[m][n][p][s]**2 for m in range(4) for n in range(4) for p in range(4) for s in range(4))
K=sp.nsimplify(sp.simplify(2*S*sp.pi**4))
print("per colour <F2 F2>_c at |x|=1 = K/pi^4, K =",K)
# general check of scaling at |x|=2
pt2={x[0]:0,x[1]:2,x[2]:0,x[3]:0}
S2=sum(FF(m,n,p,s).subs(pt2)**2 for m in range(4) for n in range(4) for p in range(4) for s in range(4))
print("ratio |x|=1 / |x|=2 :", sp.simplify(S/S2))
# <F_mn F_mn> structure: also E^2 / B^2 parts, and theta=-(1/(4L)) F^2 -> amplitude
print("A = K/16 per colour:", K/16)
# beta-function check
C,pi=sp.symbols('C pi',positive=True)
b0=11*C/(48*sp.pi**2); b1=34*C**2/(3*(16*sp.pi**2)**2)
print("b1/(2 b0^2) =",sp.simplify(b1/(2*b0**2)), " slope 2b0 =",sp.simplify(2*b0))
