"""Polynomial certificate for the curvature lemma. Standard library, Python >=3.9.

A coefficient (i,j) means u^i f^j, where u=1-1/w and e=q-2=k+f.
get() forms the three polynomials stated in the appendix, with all positive
denominators cleared. For the final sign check we use the substitutions
    u=(a+bY)/(c*(1+Y)),  f=Z/(1+Z).
move() drops a positive integer factor and clears the new denominator.
Each substitution covers the interior and the lower endpoint. The upper
endpoint follows by continuity. There are no floating-point operations.
"""
from math import comb, factorial, gcd

class P:
    # Sparse polynomial in (u,f). Internal denominator is common and positive.
    def __init__(self, poly, den=1):
        if isinstance(poly,int):
            poly={(0,0):poly}
        self.p={k:v for k,v in poly.items() if v}
        g=gcd(den,*self.p.values())
        if g>1:
            self.p={k:v//g for k,v in self.p.items()}
        self.den=den//g

    def __neg__(self):
        return P({k:-v for k,v in self.p.items()},self.den)
    def __add__(s,t):
        if isinstance(t,int): t=P(t)
        a={k:v*t.den for k,v in s.p.items()}
        for k,v in t.p.items(): a[k]=a.get(k,0)+s.den*v
        return P(a,s.den*t.den)
    __radd__=__add__
    def __sub__(s,t):return s+(-t)
    def __rsub__(s,t):return -s+t
    def __mul__(s,t):
        if isinstance(t,int):return P({k:v*t for k,v in s.p.items()},s.den)
        a={}
        for (i,j),v in s.p.items():
            for (k,l),w in t.p.items():
                h=(i+k,j+l)
                a[h]=a.get(h,0)+w*v
        return P(a,s.den*t.den)
    __rmul__=__mul__
    def __truediv__(s,t):
        if not isinstance(t,int) or t<=0: raise ArithmeticError(t)
        return P(s.p,s.den*t)
    def __pow__(s,n):
        r=P(1)
        for _ in range(n):r=r*s
        return r
    def deg(s):
        return max(i for i,j in s.p),max(j for i,j in s.p)
    def move(s,axis,a,b,c):
        # Replace one variable by (a+b*z)/(c*(1+z)), clear denominator.
        N=s.deg()[axis]
        out={}
        for i in range(N+1):
            coef=[0]*(N+1)
            for k in range(i+1):
                v=comb(i,k)*a**(i-k)*b**k*c**(N-i)
                for l in range(N-i+1):
                    coef[k+l]+=v*comb(N-i,l)
            for h,v in s.p.items():
                if h[axis]!=i:continue
                for l,f in enumerate(coef):
                    ix=(l,h[1]) if axis==0 else (h[0],l)
                    out[ix]=out.get(ix,0)+v*f
        return P(out)

u=P({(1,0):1})
f=P({(0,1):1})
def get(k,case):
    g,n=7,4
    x=1-u
    e=f+k
    V=P(1)
    J=P(1)
    I=P(1)
    for j in range(1,g+1):
        V=V*u*(j-f)/j
        J=J+V/(j+1)
        I=I+V
    # Truncate the positive binomial series once on either side.
    Rlo=x**(k+1)*I
    Rhi=x**k*(1-f*u*J)
    G=x**2*(J if k==0 else 1+x*f*J)
    d=(2-u)*(1 if k==0 else e)
    X=1+x*x*Rhi
    tau=2*u/3 if case=="late" else u
    K=(1-x*x)/2
    if case!="late":
        K=K-u*u/(6 if k else (5 if case=="small" else 7))
    # H <= (exp(e*tau)-1)/e, U <= exp(e*tau), E >= exp(2*tau).
    H=sum((e**(j-1)*tau**j/factorial(j) for j in range(1,n+1)),P(0))
    U=1+e*H
    E=sum(((2*tau)**j/factorial(j) for j in range(n)),P(0))+(2*tau)**n*(n+1)/((n-1)*factorial(n))
    # G/d bounds g from below. The common multiplier is (1+e)*d^2*X.
    L=(1+2*H)*d+2*U*G
    A=((d+e*G)*L-x*X*E*d*d)*(1+e)
    B=(2*x*Rlo*L-(2*x*x+K)*X*E*d)*d*(1+e)
    C=X*((1+e)*d+2*((H-1)*d+U*G)-(1+e)*x*(x*x+K)*E*d)*d+2*U*x*x*Rlo*Rlo*d*d
    if case=="late":
        return A,B+2*u*A,C+u*B+u*u*A
    return A,C,4*A*C-B*B

def verify():
    cases=[(0,"small",(0,1,4)),(0,"large",(1,4,4)),(0,"late",(0,1,1)),
           (1,"all",(0,1,1)),(1,"late",(0,1,1))]
    total=0
    for k,case,reg in cases:
        counts=[]
        for p in get(k,case):
            h=p.move(1,0,1,1).move(0,*reg)
            if not h.p or any(v<=0 for v in h.p.values()):
                raise ArithmeticError((k,case,"failed"))
            counts.append(len(h.p))
            total+=len(h.p)
        print(k,case,*counts)
    print("All 15 tests passed.",total,"positive coefficients. All others zero.")

if __name__=="__main__":
    verify()
