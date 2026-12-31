# A geometric approach to the Rational Simplex Problem

[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/sashakolpakov/raional-simplex-geometric.svg)](https://pragyaangaur.dev/paperlane/lean/sashakolpakov/raional-simplex-geometric.html)

Alexander Kolpakov · 29 December 2026

**[Read the published paper (PDF)](simplex.pdf)** · [Hexagon 2612.10892v4](https://hexagonmath.org/2612.10892v4) · [LaTeX source](simplex.tex) · [Python checks](check.py) · [Lean formalization](Lean/README.md)

Cheeger and Simons asked whether a spherical tetrahedron whose dihedral
angles are all rational multiples of $\pi$ must occupy a rational fraction
of the unit three-sphere.

**The answer is no.** Let $V$ be the volume of the tetrahedron with the
following dihedral angles in edge order $01,02,03,12,13,23$.

$$
\left(\frac{\pi}{2},\frac{\pi}{3},\frac{\pi}{3},\frac{\pi}{3},\frac{\pi}{3},\frac{4\pi}{5}\right)
$$

The tetrahedron occupies about 2.234% of the sphere. Its exact volume
fraction $V/(2\pi^2)$ is **transcendental**. In fact, $1,V,\pi^2$ are
linearly independent over the algebraic numbers.

## The published proof · Hexagon v4

**From a tetrahedron to a semicircle (§§1–2).** Vary only the angle at
edge $23$. Schläfli’s formula relates the change in volume to the length
of that edge. A substitution gives an integral along the upper unit
semicircle $\alpha$ from $1$ to $-1$.

$$
J=\int_\alpha \log r(u)\,\frac{du}{u}=-8V.
$$

**The half-turn (§§3–4).** Since $r(-u)=1/r(u)$, we can study the
Galois action on the semicircle by following a square root along one
radius. The sign change of $\sqrt{2}$ shows that a commutator shifts
a $2$-adic coordinate by $c\equiv 4\pmod{8}$.

**The transcendence step (§§4–5).** The translation and a scaling
produce three linearly independent Galois translates of a single row.
This remains true over every finite extension of the field of definition,
which verifies the spanning condition in
[OpenAI’s fixed line test, Corollary 7.2](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf#page=40).
This is the only transcendence result the proof invokes. Section 5
checks its cohomological hypotheses.

## Other arguments for the same tetrahedron

- **[Eight chambers (Hexagon v3)](https://hexagonmath.org/pdf/2612.10892v3).**
  Six spherical lunes relate the volumes of the eight chambers cut out
  by the face planes in projective space. Rationality would force the
  conjugate periods onto one real line. The hyperbolic conjugate gives a
  positive real period and a complex sphere gives a nonzero purely
  imaginary one.
- **[Six dilogarithms (Hexagon v1)](https://hexagonmath.org/pdf/2612.10892v1).**
  One formula gives $V$ for the spherical tetrahedron and $i$ times the
  volume of its compact hyperbolic conjugate, whose last angle is $2\pi/5$.
  If the spherical fraction were rational, Mares’s transport argument
  would force the hyperbolic volume to vanish.
- **[Three dilogarithms (early draft)](https://github.com/sashakolpakov/raional-simplex-geometric/blob/81e8e1c6fd00d28745e23ee3a240a714449f29fe/simplex.pdf).**
  A Gaussian integral leads to three dilogarithms at powers of a single
  algebraic unit. At a conjugate embedding the arguments lie on the unit
  circle. The weighted sum has positive imaginary part, whereas rationality
  would make it real by Mares’s argument.

## Verification

With pdfLaTeX, Python 3, SymPy and mpmath installed, run the following
from the repository root. The temporary directory keeps the published
PDF intact.

```sh
build_dir=$(mktemp -d)
pdflatex -halt-on-error -output-directory="$build_dir" simplex.tex
pdflatex -halt-on-error -output-directory="$build_dir" simplex.tex
python3 check.py
```

The [Python script](check.py) checks the geometric and arithmetic
identities symbolically and verifies $J=-8V$ by independent numerical
integration.

The [Lean project](Lean/README.md) follows Hexagon v4. Its
[main theorems](Lean/Simplex.lean) give both the linear independence
statement and the counterexample under explicit geometric hypotheses.
It derives the fixed line implication from OpenAI’s formalized Theorem D.
The [audit](Lean/Audit.lean) reports the assumptions and kernel axioms.
The earlier approaches above are included here for context.

## Related work and attribution

The [paper communicated by Mark Lewko](https://hexagonmath.org/pdf/2612.01491v1)
gives a counterexample with three right angles. See also [Ben Mares’s
proof of the degree-three case of Ramakrishnan’s conjecture](https://hexagonmath.org/pdf/2612.03158v1).
No priority is claimed for the negative answer to the Rational Simplex Problem.

The manuscript is distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
The acknowledgments describe the use of OpenAI’s Codex in developing
the argument, drafting the paper and preparing the checks.
