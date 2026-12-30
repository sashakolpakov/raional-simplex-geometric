"""Exact and numerical checks for A geometric approach to the Rational Simplex Problem.

Run with Python 3, SymPy and mpmath. Assertions check the concrete identities,
not the comparison theorem or the construction of the cohomology system.
"""

from itertools import product

import mpmath as mp
import sympy as sp


def check_geometry():
    a, w, t = sp.symbols("a w t")
    h = -sp.Rational(1, 2)
    gram = sp.Matrix([[1, a, h, h], [a, 1, h, h], [h, h, 1, 0], [h, h, 0, 1]])
    minors = [1, 1-a*a, (1-a)*(a-h), a*(1-a)]
    for k, minor in enumerate(minors, 1):
        assert sp.expand(gram[:k, :k].det()-minor) == 0
    assert gram.subs(a, 0).nullspace() == [sp.ones(4, 1)]
    assert (gram.inv()[2:, 2:] - sp.Matrix([[1+2*a, 1], [1, 1+2*a]])/(2*a)).applyfunc(sp.cancel).is_zero_matrix
    R = (1-t**3)**2*(1+2*a*t+t*t)/((1+t**3)**2*(1-2*a*t+t*t))
    aw = w*w/(1-w*w+w**4)
    assert sp.cancel(R.subs({a: aw, t: w})-1) == 0
    assert sp.cancel(R*R.subs(t, -t)-1) == 0
    derivative = 2/(1+2*a*t+t*t) + 2/(1-2*a*t+t*t)
    assert sp.cancel(R.diff(a)/R/t-derivative) == 0
    assert sp.cancel(4*w*w*(1-aw**2)/(1-w*w)**2 - ((1+2*aw)**2-1)) == 0
    phi = (1+sp.sqrt(5))/2
    assert sp.simplify(aw.subs(w, 1/sp.sqrt(phi))-phi/2) == 0
    assert sp.simplify(2*sp.cos(sp.pi/5)-phi) == 0
    print("Gram matrix, moving endpoint and Schläfli derivative verified.")


M = 30
ORDERS = {0: 2, 3: -1, 5: -2, 10: 2, 12: 1, 15: -2, 18: 1, 20: 2, 25: -2, 27: -1}


def check_divisor():
    z, w, t = sp.symbols("z w t")
    phi = z**3+z**27
    # Work in Q[z]/Phi_30. Compute multiplicities by repeated differentiation.
    modulus = sp.cyclotomic_poly(M, z)
    numer = (1-t**3)**2*(1+phi*t+t*t)
    denom = (1+t**3)**2*(1-phi*t+t*t)

    def multiplicity(f, j):
        n = 0
        while sp.rem(f.subs(t, z**j), modulus, z) == 0:
            f = f.diff(t)
            n += 1
        return n

    actual = {}
    for j in range(M):
        m = multiplicity(numer, j)-multiplicity(denom, j)
        if m:
            actual[j] = m
    assert actual == ORDERS
    assert sum(abs(m) for m in actual.values()) == sp.degree(numer, t)+sp.degree(denom, t)
    assert all(ORDERS[(j+15) % M] == -m for j, m in ORDERS.items())
    assert {j for j, m in actual.items() if j*m % 2} == {3, 27}
    assert sp.rem(z**30-1, modulus, z) == 0
    assert sp.rem(phi**2-phi-1, modulus, z) == 0
    # The two odd meridians belong to S. Its endpoint field is Q(W).
    assert sp.rem((1-z**3*t)*(1-z**27*t)-(1-phi*t+t*t), modulus, z) == 0
    phi = 1+w*w
    f = w**4+w*w-1
    s1 = 1-phi*w+w*w
    assert sp.rem(s1-phi*(1-w), f, w) == 0
    assert sp.rem(2*s1-(phi-w)**2, f, w) == 0
    assert sp.rem((1-phi*w+w*w)*(1+phi*w+w*w)-1, f, w) == 0
    # sigma sends zeta_8 to its fifth power, hence negates sqrt(2).
    assert sp.rem(z**5+z**3+z+z**7, z**4+1, z) == 0
    print("All punctures, orders, parity and the square-root identity verified.")


def check_action():
    a, b, d, a1, b1, d1, chi, eps, k, j, jp, m = sp.symbols("a b d a1 b1 d1 chi eps k j jp m")

    def compose(g, h):
        A, B, D = g
        A1, B1, D1 = h
        return A+A1, B+B1, D+D1+M*A*B1

    def inv(g):
        A, B, D = g
        return -A, -B, -D+M*A*B

    def act(g):
        A, B, D = g
        return eps*chi*A, chi*B, eps*chi**2*D+eps*chi*k*A

    def equal(g, h):
        return all(sp.cancel(x-y) == 0 for x, y in zip(g, h))

    g, h = (a, b, d), (a1, b1, d1)
    assert equal(compose(g, inv(g)), (0, 0, 0))
    assert equal(act(compose(g, h)), compose(act(g), act(h)))
    y = (a, (chi*j-jp-k)/M, d)
    inertia = (eps*chi*m, 0, -eps*chi*jp*m)
    assert equal(compose(compose(y, inertia), inv(y)), act((m, 0, -j*m)))
    # Transport by alpha, half-turn, then inverse alpha.
    reflected = (-a, b, -d+15*a)
    delta = compose(g, inv(reflected))
    assert sp.expand(delta[2]) == 2*d-15*a-60*a*b
    assert all((2*D-15*A-60*A*B) % 4 == 2
               for A, B, D in product((0, 4), range(4), (1, 3, 5, 7)))

    c, r, h, v = sp.symbols("c r h v")
    sigma = sp.Matrix([[1, 0], [c, 25]])
    tau = sp.Matrix([[1, 0], [r, -1]])
    assert sigma*tau*sigma.inv()*tau.inv() == sp.Matrix([[1, 0], [2*c+24*r, 1]])
    assert all((2*C+24*R) % 8 == 4 for C, R in product((2, 6), range(8)))
    rows = sp.Matrix([[1, 0, 1], [1, h*c, 1], [1, r, v]])
    assert sp.expand(rows.det()-h*c*(v-1)) == 0
    print("Loop law, inertia, half-turn, commutator and row determinant verified.")


def check_integrals():
    # Two independent computations. No rounding is used in the preceding checks.
    with mp.workdps(50):
        W = 1/mp.sqrt(mp.phi)
        volume = mp.quad(lambda x: mp.acos(1/(1+2*mp.cos(x)))/2,
                         [mp.pi/5, mp.pi/2]).real
        roots = [(mp.expjpi(-2*mp.mpf(j)/M), m) for j, m in ORDERS.items()]

        def semicircle(theta):
            t = W*mp.expj(theta)
            return mp.j*sum(m*mp.log(1-q*t) for q, m in roots)

        J = mp.quad(semicircle, [0, mp.pi/5, mp.pi/2, 4*mp.pi/5, mp.pi])
        assert abs(J+8*volume) < mp.mpf("1e-41")
        print("Independent integration gives J = -8V within 1e-41.")
        print("Volume fraction approximately", mp.nstr(volume/(2*mp.pi**2), 25))


if __name__ == "__main__":
    check_geometry()
    check_divisor()
    check_action()
    check_integrals()
