"""Finite stress tests for the weighted block inequality. Python 3 + NumPy.
No optimization or numerical bound enters the proof.
Run with OPENBLAS_NUM_THREADS=1 for predictable runtime.
"""
from collections import Counter
import math
import numpy as np

rng = np.random.default_rng(17729)
tests = Counter()
gl, weights = np.polynomial.legendre.leggauss(96)
u = (gl + 1)/2
wu = weights * (1-u)
assert abs(sum(wu)-1) < 1e-12


def rnd(n,m):
    return rng.standard_normal((n,m)) + 1j*rng.standard_normal((n,m))


def adj(x):
    return x.conj().T


def norm(x):
    return np.linalg.norm(x)


def nm(x):
    return x / norm(x)


def sv(a):
    return np.linalg.svd(a, compute_uv=False)


def entropy(a):
    d = sv(a)**2
    d = d[d>0]
    return -d @ np.log(d)


def scalar(m):
    if m == .5:
        return 2.
    return (np.log1p(-m)-np.log(m))/(1-2*m)


def check(msg, x, y, tol=4e-9, eq=False):
    assert np.isfinite(x) and np.isfinite(y), (msg,x,y)
    assert (abs(x-y) if eq else (x-y)) <= tol*(1+abs(y)), (msg,x,y)
    tests[msg] += 1


def equal(msg,x,y,tol=4e-9):
    check(msg,x,y,tol,True)


def slices(d):
    acc = np.r_[0,np.cumsum(d)]
    return [slice(int(i),int(j)) for i,j in zip(acc,acc[1:])]


def coordinates(X,P,A,C):
    b = np.array([[norm(X[i,j]) for j in C]for i in A])
    t = np.sqrt(P) @ np.diag(b)
    lost = entropy(X) - sum(b[i,j]**2 * entropy(X[a,c]/b[i,j])
                            for i,a in enumerate(A) for j,c in enumerate(C) if b[i,j]>0)
    q = .5*(np.log(P[:,None])+np.log(P[None,:]))
    return b,t,lost,-lost-(b*b*q).sum()


def zn(X,P,A,C,b,k,r):
    """The comparison path for exponent r. Return Z, anchor, and residual norms."""
    Z, U = np.zeros_like(X), np.zeros_like(X)
    for i,a in enumerate(A):
        for j,c in enumerate(C):
            if b[i,j]>0:
                left,d,right = np.linalg.svd(X[a,c]/b[i,j],full_matrices=False)
                V = (left * d**(2/r)) @ right
            else:
                V = np.zeros_like(X[a,c])
                V[0,0] = 1
            Z[a,c] = b[i,j] * (P[i]*P[j])**((2-r)/(4*r)) * V
            if i==j:
                U[a,c] = k * P[i]**(1/r) * V
    R = Z-U
    W = np.array([[normr(R[a,c],r) for c in C] for a in A])
    return Z,U,W


def normr(x,r):
    return (sv(x)**r).sum()**(1/r)


def psi(p,q,s):
    d, e = p+(q-p)*u, q+(p-q)*u
    return .5*np.log((d*d+s-1)*(e*e+s-1)/(s*p*q)**2)


def local(X,P,d1,d2,deep=False):
    X = nm(X)
    A,C = slices(d1),slices(d2)
    b,t,lost,E = coordinates(X,P,A,C)
    m = min(P)
    L = (1-m)/m
    check("measurement concavity",0,lost)
    check("weighted measurement bound",E,scalar(m)*(1-t*t))
    if t<=m**.5 + .003 or t>=1-1e-11:
        tests["short cases and endpoints"] += 1
        return
    h = math.sqrt((1-t*t)/(m*(1-m)))
    k = t-m*h
    x = (k+h)/k
    B = (b-k*np.diag(np.sqrt(P)))**2
    equal("residual mass",B.sum(),m*h*h)
    ent = m*(k+h)**2*np.log((k+h)**2) + (1-m)*k*k*np.log(k*k)
    s = 1+u*h/k
    w = np.sqrt(P/m)
    D = (scalar(m)*(1-t*t)-ent)/(m*h*h)
    J = np.array([[wu @ psi(p,q,s) for q in w]for p in w])
    check("block interpolation remainder",E,ent+(B*J).sum(),1e-7)
    check("corner reduction",J.max(),D,1e-7)
    if not deep:
        return
    def at(r):
        Z,Y,W = zn(X,P,A,C,b,k,r)
        expect = np.sqrt(B)*(P[:,None]*P[None,:])**((2-r)/(4*r))
        equal("signed anchor residual",norm(W-expect),0)
        equal("anchor norm",normr(Y,r),k)
        z = P**(1/r)
        a = u*h/k
        D2 = (k*((1-u)*z[:,None,None]+u*z[None,:,None]))**2
        lm2 = (1+a)*(D2+u*u*norm(W)**2/a)
        rem = (((W*W)[:,:,None] * lm2**((r-2)/2)).sum(axis=(0,1))+
               ((W.T*W.T)[:,:,None] * lm2**((r-2)/2)).sum(axis=(0,1)))/2
        poly = k**r+r*k**(r-1)*(t-k) + r*(r-1)/2*(wu@rem)
        lhs = (sv(Z)**r).sum()
        if r>=2:
            check("finite exponent Taylor bound",lhs,poly)
        return np.array([lhs,poly])
    equal("touching at two",norm(at(2)-1),0.)
    step = .00005
    value,slope = (at(2+step)-at(2-step))/step
    equal("path derivative",value,E,3e-6)
    equal("Taylor derivative",slope,ent+(B*J).sum(),3e-6)
    for r in [2.02,2.37,3.14,3.999]:
        at(r)

def core():
    for d in [2,3,4,6,9]:
        for k in range(80):
            n,m = (rng.integers(1,5,size=d) for _ in range(2))
            p = np.ones(d)
            if k%4==0:
                p = np.exp(rng.uniform(-3.,3.,d))
            elif k%4==1:
                p = np.linspace(1,1.03,d)
            elif k%4==2:
                p[-1] = .03
            p /= sum(p)
            X = rnd(sum(n),sum(m))
            if k%5==1:
                X = rnd(sum(n),1) @ rnd(1,sum(m))
            if k%5==2:
                X[:n[0],:m[0]] = 0
            if k%5 in [0,2,3,4]:
                X = nm(X)*rng.uniform(.03,1.1)
                for i,(a,c) in enumerate(zip(slices(n),slices(m))):
                    if i==0 and k%5==2:
                        continue
                    X[a,c] += np.sqrt(p[i])*nm(rnd(n[i],m[i]))
            local(X,p,n,m,k%3==0)
        p = np.ones(d)/d
        n = np.ones(d,dtype=int)
        local(np.diag(np.sqrt(p)),p,n,n)
        local(np.eye(1,d,1).T@np.eye(1,d),p,n,n)


def corner():
    for L in np.r_[1.,1.0000001,np.geomspace(1.003,1e9,81)]:
        z = L**(-.5)
        v = np.geomspace(1.e-6,1/z,2049)
        s = 1/(z*v)
        U = (1-z)*(1+3*z)/4
        mid = z+U*v
        end = np.sqrt(z*z+z*(1-z*z)*v)
        low = ((1+v*v)/(1+z*z))*np.exp(4*z*z/(1+z)**2-2*v*v/(1+v*v))
        check("logarithmic envelope on a grid", np.max(np.maximum(mid,end)/low),1.)
        m = 1/(1+L)
        for x in np.geomspace(1.00001,1e5,35):
            s = 1+u*(x-1)
            K = (1-m)*scalar(m) - np.log((1+L)*s*s/(s*s+L))-2*L/(s*s+L)
            check("pointwise mixed corner",np.max(psi(1.,L**.5,s)-K),0)
        if L>1:
            X = np.diag(np.sqrt([1-m,m])).astype(complex)
            p = np.array([m,1-m])
            _,t,_,ent = coordinates(X,p,slices([1,1]),slices([1,1]))
            equal("binary equality",ent,scalar(m)*(1-t*t))


def product():
    for dims in [(2,3),(3,3),(2,3,4),(3,2,3),(2,2,2,2),(2,5,3),(4,3,2)]:
        n = math.prod(dims)
        for k in range(30):
            ps = [np.sort(np.exp(rng.uniform(-2,2,d))) for d in dims]
            ps = [p/p.sum()for p in ps]
            p = np.ones(1)
            for w in ps:
                p = np.kron(p,w)
            X = rnd(n,n)
            if k%3==0:
                X = X@adj(X)
            elif k%3==1:
                X = nm(X)*rng.uniform(.05,.8) + np.diag(np.sqrt(p))
            X = nm(X)
            d2 = abs(X)**2
            lhs = -entropy(X) - .5*(d2.sum(0)+d2.sum(1))@np.log(p)
            rhs = 0.
            for i,w in enumerate(ps):
                u0 = np.moveaxis(X.reshape(dims+dims),(i,i+len(dims)),(0,len(dims)))
                u0 = u0.reshape(len(w),-1,len(w),n//len(w))
                P = np.einsum('i,iaib->ab',w**.5,u0)
                rhs += scalar(min(w))*(1-norm(P)**2)
            check("tensor product with complex input",lhs,rhs)
            if k%3==0:
                d,sz = dims[0],n//dims[0]
                z = min(ps[0])
                Y = np.sqrt(ps[0])*np.sqrt(z/(1-z))
                Y[0] = (1-z)**.5
                Z = np.kron(np.diag(Y),np.diag((p[:sz]/z)**.5))
                ent = -entropy(Z)-np.diag(Z)**2@np.log(p)
                equal("tensor lower witness",ent,scalar(z)*(1-2*z)**2)


if __name__ == '__main__':
    corner()
    core()
    product()
    for k in sorted(tests):
        print(f"{k}: {tests[k]} passed")
