"""Independent rational Bernstein coefficient test with SymPy 1.13.3."""
from math import comb
import sympy as sp
from sympy.polys.rings import ring
R,a,b=ring('a,b',sp.QQ)
def verify(k,case,i,j):
    e=b+k
    x=1-a
    tau=2*a/3 if case=='late' else a
    # Coefficients of truncated expansions from generalized binomial formula.
    l=R.one
    prod=R.one
    for n in range(1,8):
        prod*=R(n)-b
        l+=a**n*prod/int(sp.factorial(n))
    prod=R.one
    jser=R.zero
    for n in range(1,9):
        jser+=prod*a**(n-1)/int(sp.factorial(n))
        prod*=R(n)-b
    lo=x**(k+1)*l
    hi=x**k*(1-b*a*jser)
    X=1+x*x*hi
    num=x**2*(jser if k==0 else 1+x*b*jser)
    den=(1+x)*(e if k else R.one)
    h=tau+e*tau**2/2+e**2*tau**3/6+e**3*tau**4/24
    U=1+e*h
    D=1+2*tau+2*tau**2+4*tau**3/3+10*tau**4/9
    K=(1-x*x)/2
    if case!='late':
        K-=a*a/(6 if k else 5 if case=='small' else 7)
    # Evaluate the entire quadratic lower bound at 0,1,2 and interpolate.
    def ev(r):
        v=a+r if case=='late' else R(r)
        W=(1+2*h)*den+2*U*num
        m1=X*den*((1+e)*den+2*((h-1)*den+U*num))+2*U*x*x*lo**2*den**2
        m2=(1+e)*W*((den+e*num)*v+2*x*lo*den)*v
        return m1+m2-(1+e)*den**2*X*D*(x+v)*(x*x+x*v+K)
    C=ev(0)
    A=(ev(2)-2*ev(1)+C)/2
    B=ev(1)-C-A
    cert=[A,B,C] if case=='late' else [A,C,4*A*C-B**2]
    counts=[]
    for P in cert:
        # expand u=i+(j-i)t, then transform to tensor Bernstein coefficients
        poly=P.compose(a, R(i)+a*(j-i))
        n,m=poly.degrees()
        M=sp.zeros(n+1,m+1)
        for (ix,iy),v in poly.items():M[ix,iy]=v
        def L(n):return sp.Matrix(n+1,n+1,lambda i,j:sp.Rational(comb(i,j),comb(n,j)))
        co=L(n)*M*L(m).T
        if min(co)<0 or max(co)<=0:raise ValueError((case,min(co)))
        counts.append(sum(1 for v in co if v>0))
    print(k,case,*counts,flush=True)
if __name__=='__main__':
    t=sp.QQ(1,4)
    for args in [(0,'small',0,t),(0,'large',t,1),(0,'late',0,1),(1,'all',0,1),(1,'late',0,1)]:
        verify(*args)
