"""Run python check.py with SymPy installed.

Exact algebra checks for An irrational spherical volume from three dilogarithms.
The path transport theorem and the analytic arguments are external to this script.
"""

import sympy as sp


def normal_gram(a):
    h = -sp.Rational(1, 2)
    return sp.Matrix([[1, a, h, h], [a, 1, h, h],
                      [h, h, 1, 0], [h, h, 0, 1]])


def test_path_pullback():
    # Common constant a, and the two nonconstant coordinates of each block.
    a, tau, log_s = sp.symbols("a tau log_s", nonzero=True)
    b = sp.symbols("b0:3")
    c = sp.symbols("c0:3")
    y = sp.symbols("y0:3")  # log(1-z)
    li = sp.symbols("li0:3")
    m, n = (1, 2, 4), (8, -14, 3)
    first = second = linear = target = last = 0
    for j in range(3):
        matrix = sp.Matrix([[1, 0, 0], [y[j], tau, 0],
                            [-li[j], tau*m[j]*log_s, tau**2]])
        const, v, u = matrix*sp.Matrix([a, b[j], c[j]])
        assert const == a
        first += n[j]*m[j]*v
        second += n[j]*u
        linear += n[j]*m[j]*b[j]
        target += n[j]*li[j]
        last += n[j]*c[j]
    assert sp.expand(first-tau*linear-a*sum(n[j]*m[j]*y[j] for j in range(3))) == 0
    assert sp.expand(second+a*target-tau*log_s*linear-tau**2*last) == 0


def test_gaussian_differentiation_and_orthoscheme():
    a = sp.Symbol("a")
    gram = normal_gram(a)
    for j, minor in enumerate((1, 1-a**2, (1-a)*(a+sp.S.Half), a*(1-a)), 1):
        assert sp.cancel(gram[:j, :j].det()-minor) == 0
    assert gram.subs(a, 0)*sp.ones(4, 1) == sp.zeros(4, 1)
    b = gram.inv()
    y = sp.Matrix(sp.symbols("y0:4"))
    # Compare the two differential operators after division by the density.
    score = -sp.trace(b*gram.diff(a))/2 - (y.T*b.diff(a)*y)[0]/2
    assert sp.cancel(score - (b*y)[0]*(b*y)[1] + b[0, 1]) == 0
    cond = gram[2:, 2:] - gram[2:, :2]*gram[:2, :2].inv()*gram[:2, 2:]
    expected = sp.Matrix([[1+2*a, -1], [-1, 1+2*a]])/(2+2*a)
    assert (cond-expected).applyfunc(sp.cancel) == sp.zeros(2)
    phi = (1+sp.sqrt(5))/2
    g = gram.subs(a, phi/2)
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


def test_quartic_product_and_conjugate():
    x = sp.Symbol("x")
    f = x**4 - 2*x**3 - 2*x**2 - 2*x + 1
    assert sp.Poly(f, x).is_irreducible
    assert sp.cancel(f / x**2 - ((x + 1/x)**2 - 2*(x + 1/x) - 4)) == 0
    assert sp.Rational(-1, 2) > (1-sp.sqrt(5))/2 > -sp.sqrt(2)/2

    # 4K written in the basis Li_2(x), Li_2(x^2), Li_2(x^4).
    chi = sp.Matrix([1, -sp.Rational(1, 4), 0])
    chi_square = sp.Matrix([0, 1, -sp.Rational(1, 4)])
    coeffs = 4*(2*chi - 3*chi_square)
    assert list(coeffs) == [8, -14, 3]
    product = sp.prod((1-x**j)**(j*n) for j, n in zip((1, 2, 4), coeffs))
    p = (1-x)**2 * (1+x)**4 / (1+x**2)**3
    assert sp.cancel(product - p**(-4)) == 0
    assert sp.cancel((p-1)*(1+x**2)**3 - 2*x*f) == 0


def test_integral_change_of_variable():
    u = sp.Symbol("u")
    den = 1-u**2+u**4
    a = u**2/den
    assert sp.cancel(a.diff(u) - 2*u*(1-u**4)/den**2) == 0
    inv = normal_gram(a).inv()
    assert sp.cancel(inv[2, 2] - inv[3, 3]) == 0
    cos_length = sp.cancel(inv[2, 3]/inv[2, 2])
    assert sp.cancel(cos_length - 1/(1+2*a)) == 0
    # Squared tangent in J_a and the double-angle argument in u J_u.
    assert sp.cancel(4*u**2*(1-a**2)/(1-u**2)**2 - (cos_length**(-2)-1)) == 0
    assert sp.cancel(2*a*u/(1+u**2) - 2*u**3/(1+u**6)) == 0


def test_rogers_differential_telescope():
    t = sp.Symbol("t")
    phi = (1+sp.sqrt(5))/2
    c = (0, 1, phi, phi, 1, 0, -1)
    a = [c[j+1]-t*c[j] for j in range(6)]
    q = 1-phi*t+t**2
    assert a[0] == 1 and a[4] == -t and a[5] == -1

    # Columns stand for log Q, log A_1,...,log A_4 and log phi.
    # Keep log phi as a formal generator even though its derivative is zero.
    basis = sp.eye(6)
    zero = sp.zeros(6, 1)
    log_a = [zero] + [basis[:, j] for j in range(1, 5)] + [zero]
    log_c = {1: zero, 2: basis[:, 5], 3: basis[:, 5], 4: zero}

    def wedge(v, w):
        return v*w.T - w*v.T

    total = sp.zeros(6)
    for j in range(1, 5):
        assert sp.expand(a[j]**2 - q - a[j-1]*a[j+1]) == 0
        total += j*wedge(basis[:, 0]-2*log_a[j],
                         log_a[j-1]+log_a[j+1]-2*log_a[j])
    for j in range(1, 4):
        assert sp.expand(1 - c[j+1]*a[j] + c[j]*a[j+1]) == 0
        total -= 2*wedge(log_c[j+1]+log_a[j], log_c[j]+log_a[j+1])
    assert total == -5*wedge(basis[:, 0], log_a[4])


def test_both_endpoints_and_cayley_substitution():
    # t = +/- w. Reduction modulo a single quartic checks both evaluations.
    t = sp.Symbol("t")
    modulus = t**4+t**2-1
    phi = 1+t**2
    q = 1-phi*t+t**2
    d = phi*(1-t)

    def equal(lhs, rhs):
        num, den = sp.fraction(sp.cancel(lhs-rhs))
        assert sp.gcd(den, modulus) == 1
        assert sp.rem(num, modulus, t) == 0

    equal(t**2/(1-t**2+t**4), phi/2)
    equal(q, d)
    equal(d*d.subs(t, -t), 1)
    for a, expected in zip((phi-t, d, 1-phi*t, -t),
                           (sp.Rational(1, 2), 1/d, 1/(1-t), 1/(1+t))):
        equal(q/a**2, expected)
    equal(phi*(phi-t), 1+d)
    equal(phi*d, 1/(1+t))
    equal(1-phi*t, 1-1/t)
    equal((1-t**3)/(1+t**3), d)
    equal((1-t)/(1+t), d**2)
    equal(2*t**3/(1+t**6), t)
    equal(d**4-2*d**3-2*d**2-2*d+1, 0)


def test_endpoint_constants_and_normalized_volume():
    P, rs, rneg, fw, fw3, h, cw, cw3, k = sp.symbols(
        "pi_squared R_s R_negative_s F_w F_w3 log_w_atanh_w chi_w chi_w3 K")
    dx = (0, P/3-2*rs, fw, -fw)
    dy = (-P/6-2*rneg, -fw, -P/2+fw)
    delta = sp.expand(sum(j*x for j, x in enumerate(dx, 1))-2*sum(dy))
    assert delta == 2*P-4*rs+4*rneg-fw
    delta = delta.subs(rs, rneg+P/4-fw3).subs({fw: 2*cw-h, fw3: 2*cw3-3*h/2})
    volume = sp.expand((delta+5*h)/20-cw3/3)
    assert volume == sp.expand(P/20-(3*cw-2*cw3)/30)
    assert sp.expand(volume.subs(cw, (P/8+k+2*cw3)/3)/(2*P)) == (
        sp.Rational(11, 480)-k/(60*P))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    for check in (test_path_pullback, test_quartic_product_and_conjugate,
                  test_gaussian_differentiation_and_orthoscheme,
                  test_integral_change_of_variable, test_rogers_differential_telescope,
                  test_both_endpoints_and_cayley_substitution,
                  test_endpoint_constants_and_normalized_volume):
        check()
        print("Passed", check.__name__)
