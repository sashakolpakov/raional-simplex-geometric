# A geometric approach to the Rational Simplex Problem

Alexander Kolpakov · 28 December 2026

[Paper (PDF)](simplex.pdf) · [LaTeX source](simplex.tex) · [Symbolic checks](check.py)

A spherical tetrahedron has dihedral angles
$\pi(1/2,1/3,1/3,1/3,1/3,4/5)$ in edge order $01,02,03,12,13,23$.
Conjugating its Gram matrix gives a compact hyperbolic tetrahedron.
The same dilogarithm expression evaluates to the spherical volume at
one embedding and to $i$ times the hyperbolic volume at the other.

Sections 2–3 give the geometry and the two volume evaluations.
Section 4 shows that rationality of the spherical volume fraction
would force the hyperbolic volume to vanish. Section 5 explains the
external arithmetic input, a result on transport of rational subspaces
from OpenAI’s comparison theory as used by [Ben Mares](https://hexagonmath.org/pdf/2612.03158v1).

[The paper communicated by Mark Lewko](https://hexagonmath.org/pdf/2612.01491v1)
already gives a negative answer to the rational simplex problem under
its two stated hypotheses. The present note gives a direct calculation
for a particular pair of tetrahedra.

## Reproduction

Run these commands with pdfLaTeX and Python 3 with SymPy installed.

```sh
pdflatex -halt-on-error simplex.tex
pdflatex -halt-on-error simplex.tex
python3 check.py
```

The checks cover the Gram matrices, reflection sectors, two paths,
logarithmic identity and matrix equations. The analytic arguments are
given in the paper. The Lean sources cited there establish the external
input. The tetrahedron application is a written proof.

The manuscript is distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
The acknowledgments describe the use of OpenAI’s Codex.
