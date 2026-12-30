# Lean checks for the fixed line argument

[FixedLine.lean](FixedLine.lean) accompanies Sections 3–4 of
[the fourth version of the paper](../../simplex.pdf).
This is a standalone Mathlib project. Run the commands in this
directory, using Lean 4.35.0-rc2 and the pinned manifest.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake env lean -j1 FixedLine.lean
```

## Scope

The module uses a group $G$, an integral coefficient ring $R$ with a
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
$25$ and $-1$, the congruence $c_\sigma\equiv2\pmod4$, and the
compatible presentation. The implication from OpenAI’s Corollary 7.2
is an explicit argument to the theorem. This file does not formalize
that corollary. The final three `#print axioms` commands report only
standard Lean axioms.
