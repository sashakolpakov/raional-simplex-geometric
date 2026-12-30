# Lean verification of *Eight chambers and a hyperbolic tetrahedron*

For [Hexagon v4](https://hexagonmath.org/2612.10892v4), see the
[standalone FixedLine project](FixedLine/). The modules below accompany
[Hexagon v3](https://hexagonmath.org/2612.10892v3) and use a different proof.

The main statements are in [EightChambers.lean](EightChambers.lean).
The comparison result is imported with its proof. The application to
the tetrahedron has geometric hypotheses, listed below.

## Build

Install Lean through elan. From this directory, run

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
LEAN_NUM_THREADS=1 lake env lean Audit.lean
```

The toolchain is Lean 4.35.0-rc2. Keep the checked-in Lake manifest to
reproduce the pinned dependencies. The first command downloads Mathlib’s
build cache. A first build also compiles approximately 3,000 modules of
OpenAI’s library from source. This can take several hours. The example
limits parallelism to reduce memory use. On a machine with little free
memory, use `LEAN_NUM_THREADS=1`.

[Audit.lean](Audit.lean) reports the axioms used by the imported comparison
theorem and by the local results. The expected list contains only Lean’s
`propext`, `Classical.choice` and `Quot.sound`. Inspecting the types of
the theorems separately is essential because their explicit hypotheses
do not appear in the axiom list.

## What the theorems say

[Comparison.lean](EightChambers/Comparison.lean) proves
`rational_period_multiples` for two frames of a common geometric cell,
in any degree. The embeddings are related by an automorphism of the
complex numbers and the frames have the same algebraic de Rham basis.
The rational Betti bases may differ. If one column of the inverse period
matrix consists of rational multiples of a scalar, the corresponding
column at the second embedding also consists of rational multiples of
a scalar. The proof transports the rational Betti line. Section 4 of
the [v3 paper](https://hexagonmath.org/pdf/2612.10892v3) needs only the weaker conclusion that the
second column lies on a real line.

`irrational_volume_fraction` specializes this to degree three and rank
eight over an algebraic extension of the rationals. In the notation of
the paper, `r.period` is $P$ and `r.period⁻¹` is $I$. The hypothesis
[`VolumeData`](EightChambers/Periods.lean) identifies a column of $I$
at each embedding. It specifies the following equalities.

* At the spherical embedding the sum of the eight chamber periods is
  $c=\pi^2/\sqrt{\det H_+}$. The six projected lune sums are the
  corresponding angle fractions times $c$. The first chamber integral is
  the explicit simplex integral of $1/q_+^2$.
* At the other embedding a rational cycle has period equal to the simplex
  integral of $1/q_-^2$. For each complex matrix $C$ with $C^t H_- C=I$,
  a rational cycle has period $2\pi^2\det C$.

The proof constructs a suitable $C$ and proves the first of the two
conjugate periods positive and the second nonreal. It also proves
that rationality of the spherical volume fraction would make these
periods rational multiples of a common scalar.

`transcendental_volume_fraction` adds the hypothesis that the vector
of vertex coefficients has algebraic de Rham coordinates. It uses the
transcendence of $\pi$ proved in OpenAI’s library. [AlgebraicLine.lean](EightChambers/AlgebraicLine.lean)
gives the general argument for an algebraic parameter on a period line,
and [Parameter.lean](EightChambers/Parameter.lean) computes this parameter
as twice the spherical volume fraction.

## Geometry

* [Geometry.lean](EightChambers/Geometry.lean) computes the Gram matrices,
  congruences, angle cosines, inverse signs and complex change of basis.
* [Integral.lean](EightChambers/Integral.lean) defines the two integrals
  on the compact affine simplex and proves their positivity.
  [Jacobian.lean](EightChambers/Jacobian.lean) relates these integrals to
  the absolute Gram determinant of the radial unit normal and the three
  partial derivatives.
* [Retraction.lean](EightChambers/Retraction.lean) and
  [Quotient.lean](EightChambers/Quotient.lean) give the wall-preserving
  deformation in the model of normalized lifts modulo sign.
* [Chambers.lean](EightChambers/Chambers.lean) gives the rational basis
  change and its inverse in chamber coordinates.
  [Faces.lean](EightChambers/Faces.lean) verifies cancellation of the
  boundary signs and the vertex coefficients.

The paper supplies the construction of the relative cell and its frames,
the identification of the normalized model with the quadric complement,
the homology calculation giving the chamber cycles, and the evaluations
of the comparison pairing on the form and the vertex cocycle. The Lean
project does not yet construct witnesses for these inputs.

## Provenance

The import is OpenAI’s [`HComparisonTheorem.assembled`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L1749-L1758),
together with [`ArchTheory.assembled`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L907-L912).
Lake obtains OpenAI’s library through [Ben Mares’s port](https://github.com/maresb/degree-three-ramakrishnan/blob/519a5cc559930a0b5748609a90c366cbbbf5c9a2/PORTING.md).
The imports use the `OAI` modules. No result on the Bloch group or
Ramakrishnan’s conjecture is required.
