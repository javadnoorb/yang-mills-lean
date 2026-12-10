import numpy as np, itertools
def frame_sun(N):
    B=[]
    for i in range(N):
        for j in range(i+1,N):
            M=np.zeros((N,N),complex);M[i,j]=1;M[j,i]=1;B.append(1j*M)
            M=np.zeros((N,N),complex);M[i,j]=-1j;M[j,i]=1j;B.append(1j*M)
    for k in range(1,N):
        M=np.zeros((N,N),complex)
        for l in range(k):M[l,l]=1
        M[k,k]=-k;B.append(1j*M)
    return B
def tf(X,Y,d): return -np.trace(X@Y).real/d
def ortho(B,d):  # Gram-Schmidt in traceForm
    O=[]
    for X in B:
        for Y in O: X=X-tf(X,Y,d)*Y
        O.append(X/np.sqrt(tf(X,X,d)))
    return O
def cas(O,d):
    s=sum(tf(X@Y-Y@X,X@Y-Y@X,d) for X in O for Y in O); return s/len(O)
for N in [2,3,4,5]:
    O=ortho(frame_sun(N),N); print("SU(%d): C_A=%.6f  2N^2=%d"%(N,cas(O,N),2*N*N))
# SO(3) in its 3-dim rep inside U(3)
L=[];
for i in range(3):
    M=np.zeros((3,3),complex)
    for j,k in itertools.permutations(range(3),2):
        e=np.linalg.det(np.eye(3)[[i,j,k]]) if len({i,j,k})==3 else 0
        M[j,k]=-e
    L.append(M)
print("SO(3)<U(3): C_A=",cas(ortho(L,3),3))
