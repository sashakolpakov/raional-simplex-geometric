"""Exact finite checks for Eight chambers and a hyperbolic tetrahedron.

Run python3 check.py with SymPy installed. These tests cover finite
identities, not the comparison theorem or the integration arguments.
"""
from itertools import combinations, permutations, product
from math import prod

import sympy as sp


PAIRS = list(combinations(range(4), 2))
SIGNS = [(1, *s) for s in product((1, -1), repeat=3)]
# Angles divided by pi, in the manuscript's edge order 01, 02, 03, 12, 13, 23.
EDGE_FRACTIONS = (sp.S.Half,) + (sp.Rational(1, 3),) * 4 + (sp.Rational(4, 5),)
# Faces i and j meet at the complementary edge.
FACE_FRACTIONS = EDGE_FRACTIONS[::-1]


def test_two_quadratic_forms():
    a = sp.Symbol("a")
    h = -sp.S.Half
    G = sp.Matrix([[1, a, h, h], [a, 1, h, h],
                   [h, h, 1, 0], [h, h, 0, 1]])
    minors = [1, 1 - a**2, (1 - a)*(a - h), a*(1 - a)]
    for j, d in enumerate(minors, 1):
        assert sp.expand(G[:j, :j].det() - d) == 0

    H = sp.Matrix([[1/(1-a), (1-2*a)/(1-a), 1, 1],
                   [(1-2*a)/(1-a), 1/(1-a), 1, 1],
                   [1, 1, 1+2*a, 1],
                   [1, 1, 1, 1+2*a]])/(2*a)
    assert (G*H).applyfunc(sp.cancel) == sp.eye(4)
    for sign, fraction in [(1, EDGE_FRACTIONS[-1]), (-1, sp.Rational(2, 5))]:
        x = (1 + sign*sp.sqrt(5))/4
        for (i, j), angle in zip(PAIRS, (fraction, *FACE_FRACTIONS[1:])):
            assert sp.simplify(sp.cos(angle*sp.pi) + G[i, j].subs(a, x)) == 0
        assert all(sp.sympify(d).subs(a, x) > 0 for d in minors[:3])
        assert sign*minors[3].subs(a, x) > 0
        if sign < 0:
            assert all(z < 0 for z in H.subs(a, x))


def test_radial_jacobian():
    u, v, w, scale, du, dv, dw = sp.symbols("u v w scale du dv dw")
    t = sp.Matrix([1-u-v-w, u, v, w])
    # The three derivatives of the radial multiplier may be arbitrary.
    A = sp.Matrix.hstack(scale*t, *(
        scale*t.diff(x) + d*t for x, d in zip((u, v, w), (du, dv, dw))
    ))
    assert sp.expand(A.det(method="berkowitz") - scale**4) == 0
    # In a frame of H_- = diag(-1,1,1,1) the indicated absolute cycle
    # comes from Wick rotation of the time coordinate.
    J = sp.diag(-1, 1, 1, 1)
    C = sp.diag(sp.I, 1, 1, 1)
    assert C.T*J*C == sp.eye(4) and C.det() == sp.I


def test_chambers_lunes_and_vertex():
    rows = []
    for s in SIGNS:
        # Two representatives of one chamber have the same coefficients.
        plus = [int(s[i] == s[j]) for i, j in PAIRS]
        minus = [int(-s[i] == -s[j]) for i, j in PAIRS]
        assert plus == minus
        rows.append([1, *plus, int(all(x == 1 for x in s))])
    basis = sp.Matrix(rows)
    # The first column is RP^3. The pushed-forward sphere counts it twice.
    assert abs(basis.det()) == 8
    assert abs((basis*sp.diag(2, *([1]*7))).det()) == 16
    corner = sp.Matrix([prod(s) for s in SIGNS])
    assert basis.T*corner == sp.eye(8)[:, 7]
    # Recover all eight chamber fractions from the angle periods and V.
    x = sp.Symbol("V_over_pi_squared")
    fractions = basis.T.inv()*sp.Matrix([1, *FACE_FRACTIONS, x])
    assert sum(fractions) == 1 and fractions[0] == x
    assert fractions.diff(x) == corner


def test_corner_boundary_signs():
    # Outward-normal-first incidence at successive coordinate faces gives
    # a common minus sign and the alternating sign of the wall ordering.
    for _, *s in SIGNS:
        for order in permutations(range(3)):
            normals = -sp.diag(*s)[:, list(order)]
            inversions = sum(i > j for i, j in combinations(order, 2))
            assert normals.det() == -prod(s)*(-1)**inversions


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    for check in (test_two_quadratic_forms, test_radial_jacobian,
                  test_chambers_lunes_and_vertex, test_corner_boundary_signs):
        check()
        print("Passed", check.__name__)
