# Eight chambers and a hyperbolic tetrahedron

Alexander Kolpakov · 29 December 2026

[Paper (PDF)](simplex.pdf) · [LaTeX source](simplex.tex) · [Lean formalization](Lean/) · [Symbolic checks](check.py) · [Hexagon](https://hexagonmath.org/2612.10892)

The spherical tetrahedron with dihedral angles $90°,60°,60°,60°,60°,144°$
in edge order $01,02,03,12,13,23$ occupies an irrational fraction of the
unit three-sphere. Section 5 proves that this fraction is transcendental.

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
which gives a counterexample under its two stated hypotheses. The use
of comparison follows [Ben Mares](https://hexagonmath.org/pdf/2612.03158v1).
No priority is claimed for the negative answer to the Rational Simplex Problem.
[Version 1](https://hexagonmath.org/pdf/2612.10892v1) used dilogarithms.

## Verification

The [Lean project](Lean/README.md) imports OpenAI’s proof of comparison.
The application is conditional on the geometric identifications of periods
in the paper. The Lean README gives the precise hypotheses and build commands.

To compile the paper and run the independent finite checks, use pdfLaTeX
and Python 3 with SymPy installed.

```sh
pdflatex -halt-on-error simplex.tex
pdflatex -halt-on-error simplex.tex
python3 check.py
```

The checks cover the two Gram matrices, the radial Jacobian, the chamber
basis, the lune coefficients, and the boundary signs at a vertex.

The manuscript is distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
The acknowledgments describe the use of OpenAI’s Codex in preparing the
paper, the Lean development and the checks.
