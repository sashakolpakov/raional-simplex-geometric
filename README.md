# An irrational spherical volume from three dilogarithms

Alexander Kolpakov · 28 December 2026

[Paper (PDF)](simplex.pdf) · [LaTeX source](simplex.tex) · [Symbolic checks](check.py)

A tetrahedron in the unit three-sphere has dihedral angles
$\pi(1/2,1/3,1/3,1/3,1/3,4/5)$ in edge order $01,02,03,12,13,23$.
The paper proves that its fraction of the volume of the sphere is irrational.

[The paper communicated by Mark Lewko](https://hexagonmath.org/pdf/2612.01491v1)
already gives a negative answer to the rational simplex problem under
its two stated hypotheses. This note specializes the argument in
[Ben Mares’s §4](https://hexagonmath.org/pdf/2612.03158v1) to three
dilogarithms. Section 2 states the external path transport input
in matrix form. The volume calculation in Sections 4–7 uses a Gaussian
integral and real dilogarithm identities.

## Reproduction

Run these commands with pdfLaTeX and Python 3 with SymPy installed.

```sh
pdflatex -halt-on-error simplex.tex
pdflatex -halt-on-error simplex.tex
python3 check.py
```

The checks cover the matrix pullback, the polynomial identities, the Gaussian
derivative, the orthoscheme subdivision and the endpoint calculations.
The analytic arguments are given in the paper. The Lean sources cited there
establish the external input. This application has no Lean formalization here.

The manuscript is distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
The acknowledgments describe the use of OpenAI’s Codex.
