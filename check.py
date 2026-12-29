"""Exact algebra checks for the spherical and hyperbolic tetrahedra.

Run python3 check.py with SymPy installed. The analytic continuation
and path transport statements are not proved by the algebra checks.
"""

import sympy as sp


def gram(a):
    h = -sp.Rational(1, 2)
    return sp.Matrix([[1, a, h, h], [a, 1, h, h], [h, h, 1, 0], [h, h, 0, 1]])


def equal(lhs, rhs):
    assert sp.cancel(lhs-rhs) == 0, (lhs, rhs)


def test_both_geometries():
    a = sp.Symbol("a")
    g = gram(a)
    for j, minor in enumerate((1, 1-a**2, (1-a)*(a+sp.S.Half), a*(1-a)), 1):
        equal(g[:j, :j].det(), minor)
    b = g.inv()
    for j in range(4):
        equal(b[j, j], 1/(2*a*(1-a)) if j < 2 else (1+2*a)/(2*a))
    equal(b[0, 1]/b[0, 0], 1-2*a)
    equal(b[2, 3]/b[2, 2], 1/(1+2*a))
    for i in (0, 1):
        for j in (2, 3):
            equal(b[i, j], 1/(2*a))
            equal(b[i, j]**2/(b[i, i]*b[j, j]), (1-a)/(1+2*a))


def test_reflection_sectors():
    phi = (1+sp.sqrt(5))/2
    g = gram(phi/2)
    e = sp.eye(4)
    cuts = sp.Matrix.hstack((e[:, 3]-e[:, 2])/sp.sqrt(2), e[:, 2], e[:, 0],
                            phi*(e[:, 1]-e[:, 0]))
    q = cuts.T*g*cuts
    assert sp.simplify(q.det()-(1+sp.sqrt(5))/16) == 0
    angles = (sp.pi/4, sp.pi/3, 2*sp.pi/5)
    for i in range(4):
        assert sp.simplify(q[i, i]-1) == 0
        for j in range(i):
            value = -sp.cos(angles[j]) if j == i-1 else 0
            assert sp.simplify(q[i, j]-value) == 0


def test_paths_and_conjugates():
    r = sp.Symbol('r')
    phi = (1+sp.sqrt(5))/2
    x = sp.Symbol('x')
    f = x**4 + x**2 - 1
    assert sp.Poly(f, x).is_irreducible
    w = 1/sp.sqrt(phi)
    for u, b in ((w, sp.pi/5), (-sp.I/w, 3*sp.pi/5)):
        assert sp.simplify(f.subs(x, u)) == 0
        assert sp.simplify(1 + u**2 - 2*sp.cos(b)) == 0
        assert sp.simplify(u**2/(1-u**2+u**4) - sp.cos(b)) == 0
    for k in (1, -1):
        den = 1-k*r**2+r**4
        a = k*r**2/den
        equal(a.diff(r), 2*k*r*(1-r**4)/den**2)
        # tan(L) in positive curvature, tanh(L) in negative curvature.
        equal(4*r**2*(1-a**2)/(1-k*r**2)**2, 4*k*a*(1+a))
        equal(4*k*a*(1+a), k*((1+2*a)**2-1))
        if k == -1:
            equal(1+3*a, (1-r**2)**2/den)


def test_logarithmic_cancellation():
    u = sp.Symbol('u')
    a = u**2/(1-u**2+u**4)
    equal((1+2*u*a+u**2)/(1-2*u*a+u**2), ((1+u**3)/(1-u**3))**2)
    # The exponentiated identity needs continuity from zero, as in the text.
    li = sp.symbols("L0:6")
    n = (3, -3, 3, -3, -2, 2)
    m = (1, 1, 1, 1, 3, 3)
    chi = [(li[j]-li[j+1])/2 for j in (0, 2, 4)]
    equal(sum(t*v for t, v in zip(n, li)), 12*((chi[0]+chi[1])/2-chi[2]/3))
    assert [t*p for t, p in zip(n, m)] == [3, -3, 3, -3, -6, 6]


def test_transport_rows():
    a, tau, log_radius = sp.symbols("a tau log_radius")
    b = sp.symbols("b0:6")
    c = sp.symbols("c0:6")
    q = sp.symbols("q0:6")
    y = sp.symbols("y0:6")
    li = sp.symbols("li0:6")
    n = (3, -3, 3, -3, -2, 2)
    m = (1, 1, 1, 1, 3, 3)
    first = second = linear = target = logsum = last = 0
    for j in range(6):
        log_z = m[j]*log_radius + tau*q[j]
        mat = sp.Matrix([[1, 0, 0], [y[j], tau, 0], [-li[j], tau*log_z, tau**2]])
        const, v, u = mat*sp.Matrix([a, b[j], c[j]])
        assert const == a
        first += n[j]*m[j]*v
        second += n[j]*u
        linear += n[j]*m[j]*b[j]
        target += n[j]*li[j]
        logsum += n[j]*m[j]*y[j]
        last += n[j]*(c[j]+q[j]*b[j])
    equal(first, tau*linear+a*logsum)
    equal(second, -a*target+tau*log_radius*linear+tau**2*last)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    for check in (test_both_geometries, test_reflection_sectors, test_paths_and_conjugates,
                  test_logarithmic_cancellation, test_transport_rows):
        check()
        print("Passed", check.__name__)
