module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchMatch
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.MumfordTate.G.SubTransport
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Comparison for the periods of one form

The two frames use the same algebraic de Rham basis. Their rational Betti
bases may be chosen independently. A column of the inverse comparison
matrix gives the periods of one de Rham basis element.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate

namespace EightChambers

attribute [local instance] ArchTheory.assembled HComparisonTheorem.assembled

variable {k : Type} [Field k] {X : Cell (SchFT k)} {s t : k →+* ℂ} {i : ℤ}
  {n : Type} [DecidableEq n] [Fintype n]

/-- The complex Betti line of the `j`-th de Rham basis element. -/
def periodLine (r : X.Frames s i n) (j : n) : Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ {(r.period⁻¹).val.col j}

private theorem image_periodLine (r : X.Frames s i n) (j : n) :
    r.hsys.dRSub (periodLine r j) = Submodule.span ℂ {Pi.single j (1 : ℂ)} := by
  rw [RSys.dRSub, r.hsys_P, periodLine, Submodule.map_span, Set.image_singleton,
    mulVecLin_apply, ← mulVec_single_one, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- A rational Betti period line stays rational at the second embedding. -/
theorem rational_period_line (r : X.Frames s i n) (r' : X.Frames t i n)
    (hs : LandsIn s qbar) {σ : GalC} (he : σ.toRingHom.comp s = t) (hd : r.d = r'.d)
    (j : n) (h : DefinedOver ℚ (SetLike.coe (periodLine r j))) :
    DefinedOver ℚ (SetLike.coe (periodLine r' j)) := by
  have hj : IsRationalPoint ℚ (Pi.single j 1 : n → ℂ) := by
    apply isRationalPoint_pi_iff.mpr
    intro a
    rw [Pi.single_apply]
    split
    · exact isRationalPoint_one
    · exact isRationalPoint_zero
  have hmatch := r.hsys_conjugate r' hs he hd
  have hsub : r.hsys.IsSub (periodLine r j) := by
    refine ((r.hsys_geometric hs).hComparison.generic.isSub_iff _).mpr ⟨h, ?_⟩
    rw [image_periodLine]
    exact hj.definedOver_span.of_rat qbar
  obtain ⟨hv, hvd, _⟩ := hmatch.transport.subTransport hsub
  rw [image_periodLine, hj.definedOver_span.twistSub_eq (Fixes.rat σ)] at hvd
  have eq := r'.hsys.dRSub_injective ((image_periodLine r' j).trans hvd)
  rw [eq]
  exact hv.defined

omit [DecidableEq n] in
private theorem multiples_of_rational_span (x : n → ℂ)
    (h : DefinedOver ℚ (SetLike.coe (Submodule.span ℂ {x}))) :
    ∃ d : ℂ, ∃ v : n → ℚ, ∀ a, x a = (v a : ℂ) * d := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  have hex : ∃ y ∈ Submodule.span ℂ {x}, IsRationalPoint ℚ y ∧ y ≠ 0 := by
    by_contra hn
    have hb : Submodule.span ℂ {x} ≤ ⊥ := by
      apply h.le_of_rat
      intro y hy hr
      rw [Submodule.mem_bot]
      exact Classical.byContradiction fun hne => hn ⟨y, hy, hr, hne⟩
    exact hx ((Submodule.mem_bot _).mp (hb (Submodule.mem_span_singleton_self _)))
  obtain ⟨y, hy, hr, hne⟩ := hex
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
  have ha0 : a ≠ 0 := by
    intro h0
    exact hne (ha.symm.trans (by rw [h0, zero_smul]))
  have hv : ∀ b, ∃ u : ℚ, (u : ℂ) = y b :=
    fun b => isRationalPoint_iff.mp (isRationalPoint_pi_iff.mp hr b)
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice hv
  refine ⟨a⁻¹, v, fun b => ?_⟩
  rw [hv b, mul_comm, ← ha, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ ha0]

/-- If the periods of one form are rational multiples of a common number,
then at the other embedding they are rational multiples of a common number. -/
theorem rational_period_multiples (r : X.Frames s i n) (r' : X.Frames t i n)
    (hs : LandsIn s qbar) {σ : GalC} (he : σ.toRingHom.comp s = t) (hd : r.d = r'.d)
    (j : n) (c : ℂ) (h : ∃ v : n → ℚ, ∀ a, r.period⁻¹ a j = (v a : ℂ) * c) :
    ∃ d : ℂ, ∃ v : n → ℚ, ∀ a, r'.period⁻¹ a j = (v a : ℂ) * d := by
  refine multiples_of_rational_span ((r'.period⁻¹).val.col j)
    (rational_period_line r r' hs he hd j ?_)
  obtain ⟨v, hv⟩ := h
  let u : n → ℂ := fun a => (v a : ℂ)
  have hu : IsRationalPoint ℚ u :=
    isRationalPoint_pi_iff.mpr fun a => isRationalPoint_algebraMap (v a)
  have heq : (r.period⁻¹).val.col j = c • u :=
    funext fun a => (hv a).trans (mul_comm _ _)
  rw [periodLine, heq]
  by_cases hc : c = 0
  · rw [hc, zero_smul, Submodule.span_zero_singleton]
    exact definedOver_sub_bot
  · rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]
    exact hu.definedOver_span

end EightChambers
