"""Cross-checks for the block comparison, its two orientations and the noise norm.
Run with NumPy from this directory. This file is independent of curvature.py.
The inequalities in the paper are proved for a continuum of parameters.
This script exercises examples and checks normalization and sharpness.
"""
from math import log, expm1, sqrt
from collections import Counter
import numpy as np

rng=np.random.default_rng(260617729)
tests=Counter()
def le(key,a,b):
    tests[key]+=1
    if not np.isfinite([a,b]).all() or a>b+3e-9*max(1,abs(a),abs(b)):
        raise ArithmeticError((key,a,b))
def eq(key,a,b):
    le(key,abs(a-b)/max(1,abs(a),abs(b)),0)

def sn(Z,q):
    s=np.linalg.svd(Z,compute_uv=False)
    return (s[0]*np.linalg.norm(s/s[0],ord=q)) if s[0] else 0.

def powers(m,q):
    z=log((1-m)/m)
    d=expm1(2*z/q)
    a=expm1(z)/d if z else q/2
    return d,a,(a-m)/(1-m)

def binary(m,b,h,q):
    if b+h==0:return 0.
    return (b+h)**2*(m+(1-m)*(b/(b+h))**q)**(2/q)

def envelope(m,t,n2,q):
    if t<=sqrt(m*n2):return m**(2/q-1)*n2
    d,a,A=powers(m,q)
    h=sqrt(max(0.,n2-t*t)/(m*(1-m)))
    b=t-m*h
    if h<=b*d:return t*t+A*(n2-t*t)
    return binary(m,b,h,q)

def support(m,r,q):
    # Tangent computed directly from derivatives in the two scalar coordinates.
    mean=1-m+m*r
    high=1-m+m*r**(q-1)
    V=1-m+m*r**q
    return V**(2/q-1)*high/mean,mean*(r**(q-1)-1)/(high*(r-1))

def metric(A,t,n2):return A*n2-(A-1)*t*t

def params(pi,B):
    t=np.dot(np.sqrt(pi),np.diag(B))
    return t,np.sum(B*B)

def array(pi,Z,r,c,q):
    rr=np.split(Z,np.cumsum(r)[:-1])
    b=np.array([[sn(X,q) for X in np.split(row,np.cumsum(c)[:-1],axis=1)] for row in rr])
    return b*np.outer(pi,pi)**((.5-1/q)/2)

def draw(r,c):
    return rng.normal(size=(sum(r),sum(c)))+1j*rng.normal(size=(sum(r),sum(c)))

def square_tests(pi,B,q,Z=None,r=None,c=None):
    m=pi.min()
    p=q/2
    t,n2=params(pi,B)
    if t<=sqrt(m*n2):return
    h=np.linalg.norm(B-t*np.diag(np.sqrt(pi)))/sqrt(m*(1-m))
    b=t-m*h
    if h<1e-7 or b<=0:return
    d,a,A=powers(m,q)
    _,ap,Ap=powers(m,p)
    w=(pi/m)**(1/q)
    V=np.diag(np.sqrt(pi))
    N=(B-b*V)/(h*sqrt(m))
    D=np.diag(w**(-.5))
    R=np.diag(w**(1-p))
    target=binary(m,b,h,q)
    t0=n2
    n0=(1-m)*b**4+m*(b+h)**4
    gap=m*h*h*(m*a*a-ap)*(h-b*d)**2
    eq('binary square',metric(A,t,n2)**2,metric(Ap,t0,n0)+gap)
    arrays=[]
    vals=[]
    for index,Y in enumerate((B,B.T)):
        F=D@Y.T@R@Y@D/sqrt(m)
        if Z is not None:
            ZZ=Z.conj().T@Z if index==0 else Z@Z.conj().T
            shape=c if index==0 else r
            true=array(pi,ZZ,shape,shape,p)
            le('array after squaring',np.max((true-F)/(1+F)),0.)
        resid=N.T if index else N
        W=resid*np.sqrt(w[:,None]/w[None,:])
        J=W+W.T
        K=D@resid.T@R@resid@D
        eq('ordered expansion',np.sum((F-b*b*V-h*b*sqrt(m)*J-h*h*sqrt(m)*K)**2),0.)
        arrays.append(params(pi,F))
        vals.append([np.sum(J*J),np.sum(J*K)/2,np.sum(K*K)])
    g=np.maximum(w[:,None]/w[None,:],w[None,:]/w[:,None])
    z=g**(p-1)
    saving=np.sum((1-1/z)*N*N)/2
    G=np.sum((z-1)**2/z*N*N)
    L=np.sum((g-1)**2/g*N*N)
    avg=np.mean(vals,axis=0)
    le('linear term',avg[0],4+L)
    le('cubic term',avg[1],1-saving)
    le('quartic term',avg[2],1-saving)
    le('local loss, distance',G+Ap*L,(m*a*a-ap)*d*d)
    le('local loss, saving',G+Ap*L,2*Ap*d*saving)
    eq('averaged trace',np.mean([x[0] for x in arrays]),n2+m*h*h*G/2)
    for k in (0,1):
        if k==1 and (h<b*d or 2*q*log(1+h/b)>680):continue
        K0,T=(1.,Ap) if k==0 else support(m,(1+h/b)**2,p)
        lhs=K0*np.mean([metric(T,*x) for x in arrays])
        if k==0:
            le('support at contact',lhs,metric(A,t,n2)**2)
        else:
            le('support beyond contact',lhs,target**2)
            eq('outer tangency',K0*metric(T,t0,n0),target**2)
        for xx in arrays:
            le('auxiliary envelope',envelope(m,*xx,p),K0*metric(T,*xx))

def spectra():
    for pi in [[.5,.5],[.4999,.5001],[.29,.71],[.005,.995],[.23,.33,.44],
               [.05,.0505,.051,.8485],[.12,.12,.12,.64],[1/7]*7,
               [.0002,.0006,.13,.23,.31,.3292]]:
        yield np.array(pi)/sum(pi)

def exercise():
    for pi in spectra():
        n=len(pi)
        m=min(pi)
        for q in [2.000001,2.07,2.63,2.99,3.,3.08,3.85,4.,4.01,4.5,5.22,6.5,7.99,8.,8.11,13.7,17.1,26.8,57.5]:
            d,a,A=powers(m,q)
            # Diagonal witnesses on each side of the contact.
            for y in [0.,.5*d,d,1.1*d,1+d]:
                f=np.ones(n)
                f[pi.argmin()]+=y
                Z=np.diag(pi**(1/q)*f)
                B=np.diag(pi**.5*f)
                t,n2=params(pi,B)
                val=envelope(m,t,n2,q)
                le('two point comparison',sn(Z,q)**2,val)
                if y>=d or y==0:eq('attainment on outer arc',sn(Z,q)**2,val)
                if q>4 and y>1e-5:square_tests(pi,B,q)
            for _ in range(5):
                r=rng.integers(1,5,size=n)
                c=rng.integers(1,5,size=n)
                R=draw(r,c)
                R/=sn(R,2)
                for noise in [0.,.01,.4,5.]:
                    Z=R.copy()
                    i=j=0
                    for h in range(n):
                        M=Z[i:i+r[h],j:j+c[h]]
                        M*=(1+noise*pi[h]**(1/q)/sn(M,q))
                        i+=r[h]
                        j+=c[h]
                    B=array(pi,Z,r,c,q)
                    t,n2=params(pi,B)
                    le('rectangular block theorem',sn(Z,q)**2,envelope(m,t,n2,q))
                    if q>4:square_tests(pi,B,q,Z,r,c)
            # Partial transpose on 2-by-3 rectangular blocks has 2-to-q norm 1.
            for lam in [0.,1/sqrt(A),.86,1.]:
                X=draw([2*n],[3*n])
                X/=sn(X,2)
                a0=X.reshape(n,2,n,3).transpose(0,2,3,1)
                mean=np.einsum('i,iiab->ab',np.sqrt(pi),a0)
                Y=lam*a0+(1-lam)*np.einsum('ij,ab->ijab',np.diag(np.sqrt(pi)),mean)
                Y*=np.outer(pi,pi)[:,:,None,None]**((1/q-.5)/2)
                Y=Y.transpose(0,2,1,3).reshape(n*3,n*2)
                B=np.linalg.norm(a0,axis=(2,3))
                t,n2=params(pi,B)
                bound=envelope(m,t,t*t+lam*lam*(n2-t*t),q)
                le('rectangular transpose partner',sn(Y,q)**2,bound)
                if lam<=1/sqrt(A):le('below sharp time threshold',bound,1.)

if __name__=='__main__':
    exercise()
    for k,n in tests.items():print(n,k)
    print('Passed',sum(tests.values()),'checks.')
