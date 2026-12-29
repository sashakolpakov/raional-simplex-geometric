# Eight chambers and a hyperbolic tetrahedron

Alexander Kolpakov · 29 December 2026

[Hexagon 2612.10892](https://hexagonmath.org/2612.10892) · [Published PDF](simplex.pdf) · [LaTeX source](simplex.tex) · [Lean formalization](Lean/) · [Symbolic checks](check.py)

## The Rational Simplex Problem

Cheeger and Simons asked whether a spherical tetrahedron whose dihedral
angles are all rational multiples of $\pi$ must occupy a rational
fraction of the three-sphere.

The paper gives a counterexample. In edge order $01,02,03,12,13,23$,
the tetrahedron $T$ has dihedral angles

$$
\left(\frac{\pi}{2},\frac{\pi}{3},\frac{\pi}{3},
      \frac{\pi}{3},\frac{\pi}{3},\frac{4\pi}{5}\right).
$$

Its volume fraction $\operatorname{Vol}(T)/(2\pi^2)$ is irrational.
Section 5 proves the stronger conclusion that it is transcendental.

## Why eight chambers suffice

The four face planes cut real projective space into eight chambers. Their
periods can be recovered from the periods of the whole space, six lunes,
and one simplex. The six lune volumes are determined by the angles. If the
simplex had rational volume fraction, all eight periods would therefore
be rational multiples of a single number.

Conjugating $\sqrt{5}$ to $-\sqrt{5}$ gives a compact hyperbolic
tetrahedron. The same differential form now has a positive real period
on that tetrahedron and a nonzero imaginary period on a complex sphere.
This contradicts the consequence of OpenAI’s archimedean comparison
theorem proved in Section 4.

The chamber argument follows the [paper communicated by Mark Lewko](https://hexagonmath.org/pdf/2612.01491v1),
which gives a counterexample using two results from OpenAI’s preprints. The use
of comparison follows [Ben Mares](https://hexagonmath.org/pdf/2612.03158v1).
No priority is claimed for the negative answer to the Rational Simplex Problem.

## Verification

The [Lean project](Lean/README.md) imports OpenAI’s proof of comparison.
The application is conditional on the geometric identifications of periods
in the paper. The Lean README gives the precise hypotheses and build commands.

The repository contains the [Hexagon manuscript](https://hexagonmath.org/2612.10892v3)
and its source. To reproduce the paper without overwriting the published
PDF, use pdfLaTeX and Python 3 with SymPy installed.

```sh
build_dir=$(mktemp -d)
pdflatex -halt-on-error -output-directory="$build_dir" simplex.tex
pdflatex -halt-on-error -output-directory="$build_dir" simplex.tex
python3 check.py
```

The checks cover the two Gram matrices, the radial Jacobian, the chamber
basis, the lune coefficients, and the boundary signs at a vertex.

The manuscript is distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
The acknowledgments describe the use of OpenAI’s Codex in preparing the
paper, the Lean development and the checks.
