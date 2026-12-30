# Lean formalization of the semicircle proof

This project follows [Hexagon 2612.10892v4](https://hexagonmath.org/2612.10892v4).
The [paper](../simplex.pdf) and the [Lean entry point](Simplex.lean) use
the same tetrahedron, with edge order $01,02,03,12,13,23$.

$$
\left(\frac{\pi}{2},\frac{\pi}{3},\frac{\pi}{3},
      \frac{\pi}{3},\frac{\pi}{3},\frac{4\pi}{5}\right)
$$

**Scope.** The formalization proves the following implications under
the geometric hypotheses listed below.

- `RationalSimplex.published` proves linear independence of $1,V,\pi^2$
  over the algebraic numbers in $\mathbb C$ and transcendence of the
  real number $V/(2\pi^2)$.
- `RationalSimplex.counterexample` exhibits a matrix of four independent
  unit face normals. It proves that all six angles are rational multiples
  of $\pi$ and that no rational number equals the volume fraction.

## Reproduce the checks

Use the pinned Lean 4.35.0-rc2 toolchain and Lake manifest. From
the `Lean` directory run

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean -j1 Audit.lean
```

The first build can take hours because it compiles the imported OpenAI
library after fetching the Mathlib cache. The commands limit Lean's
parallelism to reduce memory use. [Audit.lean](Audit.lean) prints the
types of the main theorems, the definitions of their inputs and the
axioms used in their proofs. Both main theorems report only
`propext`, `Classical.choice` and `Quot.sound`. Their types also list
the geometric inputs detailed below.

## Proof map

| Paper | Lean files | What Lean checks |
| --- | --- | --- |
| §1 | [Geometry](Geometry.lean), [Cone](Cone.lean) | Explicit normals, Gram matrix, complementary edges, angle values, the inverse Gram calculation, continuity of volume and the degenerate endpoint |
| §§1–2 | [Parameter](Parameter.lean), [Schlafli](Schlafli.lean), [Simplex](Simplex.lean) | The moving endpoint, differentiation of the logarithmic integral, the arctangent primitive and the oriented diameter identity $J=-8V$ given Schläfli’s formula |
| §3 | [Action](Action.lean) | Extension from meridians to loops, the affine action (5), the cocycle, the commutator detecting the double word and parity at the two punctures |
| §4 | [HalfTurn](HalfTurn.lean), [Dyadic](Dyadic.lean), [FixedLine](FixedLine.lean) | The sign of the square root, the half-turn on the cover, reduction modulo four and eight, and spanning over every finite-index subgroup |
| §§4–5 | [Arithmetic](Arithmetic.lean), [Conclusion](Conclusion.lean) | The fixed line implication from the imported theorem, rescaling the periods and both conclusions over the specified fields |

## What the written proof supplies

1. **Schläfli’s differential formula.** We define the spherical fraction
   by the fraction of the Euclidean unit ball cut out by the same four
   homogeneous inequalities. For this explicit family, `RationalSimplex.Schlafli`
   assumes the derivative of volume is minus half the length of edge $23$.
   The parameter is $\pi-\theta_{23}$.
2. **Paths and covers.** `PathAction.Data` specifies loop coordinates
   satisfying (3), the meridians and their density, the winding and
   inertia data, and the action on the reference path. `Dyadic.Covers`
   supplies the two arithmetic elements, the lifted path relation after
   filling a meridian, the reflected loop formula and the action on the
   two sheets of the square root. Constructing these objects from the
   punctured line is part of the paper.
3. **Period realization.** `Periods.Compatible` requires geometric
   comparison data after adjoining the algebraic coefficients of a
   possible relation. `Periods.Presentation` specifies a rational row,
   three de Rham classes and their evaluations on the row and its
   arithmetic translates. These are the entries of (2) with the extra
   Tate coordinate. The paper supplies the relative cohomology,
   the comparison with paths and the identification of the semicircle
   with the diameter used for `RationalSimplex.J`.

## Arithmetic dependency

The paper invokes [OpenAI’s Corollary 7.2](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf#page=40).
Lean derives the needed implication from the
[fixed part of OpenAI’s Theorem D](https://github.com/maresb/degree-three-ramakrishnan/blob/519a5cc559930a0b5748609a90c366cbbbf5c9a2/OAI/NumberTheory/Transcendence/MumfordTate/D/Basic.lean#L47-L61).
A rational row on which a period vanishes belongs to a rational kernel.
The imported theorem makes its scalar extension stable under the
arithmetic action. The spanning calculation then forces the coefficients
of the proposed relation to vanish.

Lake obtains the `OAI` modules through
[Ben Mares’s pinned port](https://github.com/maresb/degree-three-ramakrishnan/blob/519a5cc559930a0b5748609a90c366cbbbf5c9a2/PORTING.md).
The proof uses no result about the Bloch group or Ramakrishnan’s conjecture.
