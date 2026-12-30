# Lean checks for the fixed line argument

The two files in this project accompany Sections 3–4 of
[the fourth version of the paper](../../simplex.pdf).
This is a standalone Mathlib project. Run the commands in this
directory, using Lean 4.35.0-rc2 and the pinned manifest.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake env lean -j1 HalfTurn.lean
LEAN_NUM_THREADS=1 lake env lean -j1 FixedLine.lean
```

## The square root and the half-turn

[HalfTurn.lean](HalfTurn.lean) supplements the checks described in the
paper. It proves that the fifth-power action on an eighth root of unity
negates $\sqrt 2$ and changes the sign of the square root at $u=1$.
It also proves that the kernel of $D$ modulo four is normal on the
fourth-root cover. The path identity after filling the meridian then
gives $D(\delta_\sigma)\equiv 2D(\ell)\pmod 4$.

The theorem `HalfTurn.shift` concludes $D(\delta_\sigma)=2+4u$
from the action on the fiber and the path data. This gives the
congruence used by the second file. The two files can be run independently.

The geometric hypotheses include the loop law, divisibility of the
winding by four on the cover, closedness of the kernel by continuity,
the path identity modulo the closed normal closure of the meridian,
the half-turn formula, and identification of the sign on the fiber
with the parity of $D(\ell)$. Section 4 supplies these identifications.

## The affine action and the fixed line test

[FixedLine.lean](FixedLine.lean) uses a group $G$, an integral coefficient ring $R$ with a
map to $\mathbb Z/8\mathbb Z$, and an embedding into a field $K$ of
characteristic zero. For the paper take $R=\mathbb Z_2$ and
$K=\mathbb Q_2$. The complex period calculation takes place in a
second field $L$ of characteristic zero.

* `AffineData` records the action on the second row coordinate
  $d\mapsto c(g)+s(g)d$ and the multiplicative scale of the third.
* `comm_shift` and `comm_mod_eight` prove the commutator formula
  and its residue $4$ modulo $8$.
* `row_spans` proves that the only linear form vanishing on the
  translates of $(1,0,1)$ is zero, over every finite-index subgroup.
* `volume_fraction` applies the specialized implication
  `FixedLineTest` to deduce transcendence of $V/(2P)$ with
  $P=\pi^2$, $J=-8V$ and $(2\pi i)^2=-4P$.

The written proof supplies Schläfli’s formula, the period matrix,
the Galois interpretation of the action, the elements with scales
$25$ and $-1$, and the compatible presentation.
This module takes $c_\sigma\equiv2\pmod4$ as input. The implication from OpenAI’s Corollary 7.2
is an explicit argument to the theorem. This file does not formalize
that corollary. The final three `#print axioms` commands report only
standard Lean axioms.
