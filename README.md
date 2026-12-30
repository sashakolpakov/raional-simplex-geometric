# A geometric approach to the Rational Simplex Problem

Alexander Kolpakov · 29 December 2026

[Hexagon 2612.10892v4](https://hexagonmath.org/2612.10892v4) · [Paper](simplex.pdf) · [LaTeX](simplex.tex) · [Lean](Lean/FixedLine/) · [Python](check.py)

Cheeger and Simons asked whether a spherical tetrahedron whose dihedral
angles are all rational multiples of $\pi$ must occupy a rational fraction
of the three-sphere. For the following angles, in edge order
$01,02,03,12,13,23$, the fraction is transcendental.

$$
\left(\frac\pi2,\frac\pi3,\frac\pi3,\frac\pi3,\frac\pi3,\frac{4\pi}5\right).
$$

## The proof

Schläfli’s formula expresses $-8V$ as the integral of
$\log r(u)\,du/u$ along the upper unit semicircle from $1$ to $-1$.
The rational function satisfies $r(-u)=1/r(u)$ and
$r(0)=r(1)=r(-1)=1$. The half-turn lets us compute the effect of
a Galois automorphism by following a square root along one radius.

The calculation gives a translation by $4$ modulo $8$. Its positive
powers remain nonzero over the field of 2-adic numbers. This proves
the spanning hypothesis of [OpenAI’s fixed line test, Corollary 7.2](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf#page=40).
The test gives linear independence of $1,V,\pi^2$ over the algebraic
numbers. Section 5 verifies the cohomological hypotheses.

The [paper communicated by Mark Lewko](https://hexagonmath.org/pdf/2612.01491v1)
gives a counterexample with three right angles. See also [Ben Mares’s
proof of the degree-three case of Ramakrishnan’s conjecture](https://hexagonmath.org/pdf/2612.03158v1).
No priority is claimed for the negative answer to the Rational Simplex Problem.

## Verification

To reproduce the paper and run the checks, install pdfLaTeX, Python 3,
SymPy and mpmath. From the root of the repository run

```sh
build_dir=$(mktemp -d)
pdflatex -halt-on-error -output-directory="$build_dir" simplex.tex
pdflatex -halt-on-error -output-directory="$build_dir" simplex.tex
python3 check.py
```

The symbolic checks cover the Gram matrix, the differential identity,
the ten puncture orders, the loop and half-turn formulas, the square
root, the commutator and the determinant. Independent numerical
integration checks the sign and normalization of $J=-8V$.

The [Lean project for v4](Lean/FixedLine/README.md) checks the square-root
and half-turn calculations, the affine action’s consequences, the
spanning argument and the final deduction under explicit hypotheses.
The written argument constructs the periods and applies the fixed line test.

[Hexagon v3](https://hexagonmath.org/2612.10892v3) used eight chambers
and a hyperbolic conjugate. Its [Lean files](Lean/README.md) remain
available separately. The project for v4 depends only on Mathlib.

## License and provenance

The manuscript is distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
The acknowledgments describe the use of OpenAI’s Codex in developing
the argument, drafting the paper and preparing the checks.
