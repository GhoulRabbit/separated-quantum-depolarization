"""Numerical checks for the separated-spectrum tensorization paper.

Run python verify.py with NumPy. All checks below concern finite samples.
No numerical optimization or numerical value is used in the proofs.
"""
from math import log, sqrt
import platform
import numpy as np

rng = np.random.default_rng(20261215)
counts = {}
worst = {}


def check(name, lhs, rhs, tol=1e-9):
    """Check lhs <= rhs, with a scaled floating-point tolerance."""
    err = float(lhs - rhs) / max(abs(float(lhs)), abs(float(rhs)), 1.)
    assert np.isfinite(err) and err <= tol, (name, err, lhs, rhs)
    counts[name] = counts.get(name, 0) + 1
    worst[name] = max(worst.get(name, 0.), err)


def eq(name, lhs, rhs, tol=1e-9):
    check(name, abs(float(lhs - rhs)), 0., tol * max(1., abs(rhs), abs(lhs)))


def sn(x, p):
    return np.linalg.norm(np.linalg.svd(x, compute_uv=False), ord=p)


def rnd(d, rank=None, positive=True):
    a = rng.normal(size=(d, rank or d)) + 1j * rng.normal(size=(d, rank or d))
    b = a @ a.conj().T if positive else a
    return b / sn(b, 2)


def C(u):
    return (u - 1) * 2 ** (2 / u - 1)


def c(m):
    return log((1-m)/m) / (1-2*m) if m != 0.5 else 2.


def ent(x):
    s = np.linalg.svd(x, compute_uv=False)**2
    s = s[s > 0]
    return -np.dot(s, np.log(s/s.sum())) if len(s) else 0.


def test_blocks():
    for sizes in ([1, 1], [1, 2, 3], [2, 4, 1, 3], [4, 4, 2, 5, 1]):
        d = sum(sizes)
        ids = np.split(np.arange(d), np.cumsum(sizes)[:-1])
        for _ in range(50):
            x = rnd(d, rng.integers(1, d+1))
            diag = [x[np.ix_(a, a)] for a in ids]
            off = [x[np.ix_(a, b)] for a in ids for b in ids if a is not b]
            pinched = np.zeros_like(x)
            for a in ids:
                pinched[np.ix_(a, a)] = x[np.ix_(a, a)]
            for p in (1.05, 1.4, 1.88, 1.999, 2., 2.001, 2.5, 3.3, 4.8, 15.):
                B = sum(sn(t, p)**p for t in diag)**(2/p)
                Q = sum(sn(t, p)**2 for t in off)
                sign = 1 if p >= 2 else -1
                check("block estimate", sign*sn(x, p)**2, sign*(B+C(p)*Q))
            loss = sum((2-log(2))*sn(t, 2)**2-ent(t) for t in off)
            check("entropy derivative", ent(pinched)-loss, ent(x))
    for p in (1.2, 1.7, 2., 2.5, 3.3, 7.1):
        def secant(h):
            x = np.array([[1., h], [h, 1.]])
            return (sn(x, p)**2-2**(2/p))/(2*h*h)
        # Sixth-order extrapolation of the right derivative.
        def richardson(h):
            return (4*secant(h/2)-secant(h))/3
        deriv = (16*richardson(.008)-richardson(.016))/15
        eq("scalar sharpness", deriv, C(p), 2.e-9)


def reset(x, pi, rho, p, q):
    """Weighted channel on the first tensor factor."""
    d = len(pi)
    k = len(x)//d
    a = x.reshape(d, k, d, k)
    s = pi**((1/q-1/p)/2)
    y = rho*s[:, None, None, None]*a*s[None, None, :, None]
    z = np.einsum('i,iaib->ab', pi**(1-1/p), a)
    for i in range(d):
        y[i, :, i, :] += (1-rho)*pi[i]**(1/q)*z
    return y.reshape(d*k, d*k)


def scalar(m, rho, q):
    """A sampled lower bound on M and a test vector in the dual quotient."""
    r = q/(q-1)
    t = np.r_[0., np.exp(np.linspace(-25., 0., 16385))]
    # Two-point test vector with values 1,t avoids the infinite endpoint.
    quotient = ((m+(1-m)*t)**2+rho**2*m*(1-m)*(1-t)**2)
    quotient /= (m+(1-m)*t**r)**(2/r)
    j = int(np.argmax(quotient))
    def g(x):
        return ((m+(1-m)*x)**2+rho**2*m*(1-m)*(1-x)**2)/(m+(1-m)*x**r)**(2/r)
    a, b = t[max(j-1, 0)], t[min(j+1, len(t)-1)]
    for _ in range(70):
        left, right = (2*a+b)/3, (a+2*b)/3
        if g(left) < g(right):
            a = left
        else:
            b = right
    best = max([0., 1., t[j], (a+b)/2], key=g)
    return sqrt(g(best)), best


def test_norms():
    for d in (2, 3, 4, 7):
        for q in (2.05, 2.5, 3., 3.8, 5.1):
            ratio = .25*(q-1)**(2*q/(q-2))
            for ratio2 in (1., 1.25):
                pi = np.array([1., ratio2]+[ratio*(1+j/3) for j in range(d-2)])
                pi /= pi.sum()
                for rho in (0., .13, .31, .6, .92, 1.):
                    M, t = scalar(pi[0], rho, q)
                    r = q/(q-1)
                    f = np.full(d, t)
                    f[0] = 1.
                    dual = np.diag(pi**(1/r)*f)
                    dual /= sn(dual, r)
                    z = reset(dual, pi, rho, r, 2)
                    eq("two-point dual value", sn(z, 2), M)
                    w = z / sn(z, 2)
                    check("primal test", M, sn(reset(w, pi, rho, 2, q), q))
                    H, L = rnd(3), rnd(3)
                    L /= sn(L, q)
                    for x in (rnd(3*d), rnd(3*d, 1), rnd(3*d, positive=False),
                              np.kron(w, H)):
                        y = reset(x, pi, rho, 2, q)
                        # Tensor with the identity, then with a norm-one CP
                        # map Z -> Tr(HZ)L, independently of the reset.
                        out = np.einsum('ba,iajb->ij', H, y.reshape(d, 3, d, 3))
                        # The right side is sampled, not an upper certificate.
                        check("sampled identity comparison", sn(y, q), M, 2.e-9)
                        check("sampled CP comparison", sn(np.kron(out, L), q), M, 2.e-9)

def entropy_coefficients(pi):
    m = pi[0]
    b = float('inf') if len(pi) < 3 else pi[2]
    if b == m:
        b = next((t for t in pi if t > m), float('inf'))
    dsp = max(c(m), 2 - log(2.) - .5*log(m*b))
    d3 = 3*log(2*np.cosh(log((1-m)/m)/3))
    return b, dsp, d3, min(dsp,d3)


def test_derivatives():
    for m in [.5, .49, .375, .27, .13, .08, .017, .001, 1.e-6, 1.e-20]:
        x = .5*log((1-m)/m)
        d3 = 3*log(2*np.cosh(2*x/3))
        def rho(q):
            if x == 0.:
                return 1/sqrt(q-1.)
            u = 1-2/q
            return sqrt(np.sinh((1-u)*x)/np.sinh((1+u)*x))
        def central(g):
            h = .0002
            def sec(t):
                return (g(2+t)-g(2-t))/(2*t)
            return (4*sec(h/2)-sec(h))/3
        eq("exponent three threshold",-6*log(rho(3)),d3)
        eq("third moment derivative",central(lambda q: rho(3)**(3-6/q)),-d3/4)
        eq("spectral derivative",central(rho),-c(m)/4)
        eq("absolute error",d3-c(m),3*np.log1p((m/(1-m))**(2/3))-2*m*c(m))
        check("third moment upper bound",d3,1.5*log(2)*c(m))
        check("one-site lower bound",c(m),d3)
        if m > .25:
            continue
        # Three close eigenvalues, the tangent boundary, a larger third.
        bcrit = np.exp(2*(2-log(2)-c(m)))/m
        for b in [1.01*m, bcrit, 2*bcrit]:
            if not (m < b <= 1-2*m):
                continue
            bsp = max(c(m),2-log(2)-.5*log(m*b))
            def F(q):
                return (log(C(q))+2*log(rho(q))-(bsp-c(m))*(q-2)/2
                        -(.5-1/q)*log(m*b))
            pred = .5*(2-log(2)-bsp-.5*log(m*b))
            eq("cross derivative",central(F),pred,2.e-9)
            check("tangent criterion",pred,0.)
            check("positive part near two",max(0.,F(2.00001)),1.e-8)


def test_lsi():
    spectra = [[1,1], [1,1.1,1.2,4], [1,1.03,1.04], [1,1,1,1.1,9], [1,1.2,8,600],
               [1, 1, 8], [1, 2, 18, 24], [1, 1, 1, 20], [1, 1, 1, 1]]
    for raw in spectra:
        pi = np.array(raw, dtype=float)
        pi /= pi.sum()
        m = pi[0]
        b, dsp, d3, coeff = entropy_coefficients(pi)
        for tau in (np.array([.2,.8]), np.array([.12,.12,.76]),
                    np.array([.21,.22,.23,.34])):
            other = entropy_coefficients(tau)[-1]
            d, k = len(pi), len(tau)
            state = np.kron(pi, tau)
            def evaluate(x):
                lhs = -ent(x)-.5*((np.abs(x)**2).sum(axis=0)
                                    +(np.abs(x)**2).sum(axis=1))@np.log(state)
                a = x.reshape(d, k, d, k)
                f1 = np.einsum('i,iaib->ab', np.sqrt(pi), a)
                f2 = np.einsum('a,iaja->ij', np.sqrt(tau), a)
                return lhs, coeff*(1-sn(f1, 2)**2)+other*(1-sn(f2, 2)**2)
            for _ in range(30):
                for x in (rnd(d*k), rnd(d*k, positive=False), rnd(d*k, 1)):
                    check("mixed product entropy", *evaluate(x))
            sp = pi*m/(1-m)
            sp[0] = 1-m
            for a in (sp, pi):
                lhs, rhs = evaluate(np.diag(np.sqrt(np.kron(a, tau))))
                check("one active site", lhs, rhs)
                if coeff == c(m):
                    eq("entropy equality cases",lhs,rhs)


def test_uniform_condition():
    for m in (1/13, 1/123, 1/351, .00002):
        b = m*((1-m)*c(m))**2
        assert m <= b <= 1-2*m
        x = .5*log((1-m)/m)
        for q in (2.001, 2.01, 2.5, 3., 4.1, 30., 10000.):
            u = 1 - 2/q
            rho2 = np.sinh(2*x/q)/np.sinh((1+u)*x)
            check("all-exponent criterion", C(q)*rho2*(m*b)**(-u/2), 1.)
            eq("closed-form threshold", scalar(m, sqrt(rho2), q)[0], 1.)
            # The nonconstant critical witness has ratio ((1-m)/m)^(2/r).
            r = q/(q-1)
            t = (m/(1-m))**(2/r)
            num = (m+(1-m)*t)**2+rho2*m*(1-m)*(1-t)**2
            eq("two-point equality witness", num/(m+(1-m)*t**r)**(2/r), 1.)


def fang_vector(x, p, h):
    k = len(x)//h
    arr = x.reshape(h,k,h,k)
    bmat = np.array([[sn(arr[i,:,j,:],p) for j in range(h)] for i in range(h)])
    n = sn(bmat,2)
    s = max(n,np.trace(bmat))
    c0 = sqrt(max(0.,(h*n*n-s*s)/(h-1)))
    profile = np.full(h,(s-c0)/h)
    profile[0] += c0
    check("block profile",np.linalg.norm(profile, ord=p),sn(x,p))
    check("profile trace",np.trace(bmat),sum(profile))
    eq("profile mass",n,np.linalg.norm(profile))
    return bmat,profile


def test_repeated_lowest():
    # Corollary 4.4. Direct comparisons with an identity spectator and
    # multiplicity h >= 3, in both tracial and nontracial examples.
    for h,tail in ((3,[]),(3,[60,80]),(4,[18]),(5,[9,12])):
        pi = np.array([1.]*h+tail)
        pi /= pi.sum()
        m = pi[0]
        d = len(pi)
        k = 3
        for p,q in ((1.35,2.),(1.75,2.8),(2.,2.5),(2.,5.2)):
            delta = 1/p-1/q
            for rnk in (1,k,h*k):
                x = rnd(d*k,rnk)
                x /= sn(x,p)
                a,profile = fang_vector(x[:h*k,:h*k],p,h)
                z = np.r_[profile,[sn(x[i*k:(i+1)*k,i*k:(i+1)*k],p)
                                       for i in range(h,d)]]
                w = rnd(h*k,positive=False)
                b,y = fang_vector(w,q/(q-1),h)
                check("profile pairing",np.vdot(a,b).real,profile@y)
                for rho in (0.,.22,.65,1.):
                    out = reset(x,pi,rho,p,q)
                    scalar_out = reset(np.diag(z),pi,rho,p,q)
                    check("low eigenspace",sn(out[:h*k,:h*k],q),
                          sn(scalar_out[:h,:h],q))
                    if p==2:
                        v = 0. if not tail else rho*(m*pi[h])**(-delta/2)
                        upper = max(scalar(m,rho,q)[0],sqrt(C(q))*v)
                        check("repeated spectrum",sn(out,q),upper,1e-7)


if __name__ == '__main__':
    test_blocks()
    test_norms()
    test_derivatives()
    test_lsi()
    test_uniform_condition()
    test_repeated_lowest()
    print("Python", platform.python_version(), "NumPy", np.__version__, "seed 20261215")
    for name in sorted(counts):
        print(f"{name:34s} {counts[name]:5d} checks, scaled residual {worst[name]:.3g}")
    print(sum(counts.values()), "finite checks passed within the stated tolerances.")
