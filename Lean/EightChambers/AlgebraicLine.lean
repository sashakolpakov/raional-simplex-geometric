module

public import EightChambers.Comparison
import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull
import OAI.NumberTheory.Transcendence.Groups.RSys.Torsor
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Algebraic parameters on a period line

Let the Betti coordinates of a de Rham basis element be `c • (v + z • w)`.
If `c` is transcendental, `v,w` are rational and the nonzero direction `w`
has algebraic de Rham coordinates, then every algebraic value of `z` is rational.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate

namespace EightChambers

attribute [local instance] ArchTheory.assembled HComparisonTheorem.assembled

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Genericity extends the algebraic incidence condition `P x ∈ ℂ e`
to every point `P g` of the period torsor. -/
private theorem stable_algebraic_line (Y : HSys n) (hgen : Y.Generic)
    {x e : n → ℂ} {c : ℂ} (hx : IsRationalPoint qbar x) (he : IsRationalPoint qbar e)
    (hc : c ≠ 0) (hcol : (Y.P⁻¹).val *ᵥ e = c • x)
    {g : GL n ℂ} (hg : g ∈ Y.group) :
    g.val *ᵥ x ∈ Submodule.span ℂ {x} := by
  let L := Submodule.span ℂ {e}
  let Z := (fun A : GL n ℂ => A.val *ᵥ x) ⁻¹' (SetLike.coe L)
  have hclosed : ZClosed Z :=
    (zClosed_vec_subspace L).preimage (regular_units_val.matrix_mulVec regular_const)
  have hdef : DefinedOver qbar Z := by
    apply he.definedOver_span.preimage (f := fun A : GL n ℂ => A.val *ᵥ x)
    intro σ hσ A
    rw [twist_matrix_mulVec, hx σ hσ]
    rfl
  have hP : Y.P ∈ Z := by
    change Y.P.val *ᵥ x ∈ L
    apply (L.smul_mem_iff hc).mp
    rw [← mulVec_smul, ← hcol, mulVec_mulVec, Units.mul_inv, one_mulVec]
    exact Submodule.mem_span_singleton_self _
  have hsub : zClosureOver qbar {Y.P} ⊆ Z :=
    zClosureOver_minimal (Set.singleton_subset_iff.mpr hP) hclosed hdef
  have hPg : (Y.P * g).val *ᵥ x ∈ Submodule.span ℂ {e} :=
    hsub (Y.generic_iff_forall.mp hgen g hg)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hPg
  have h := congrArg ((Y.P⁻¹).val *ᵥ ·) ha
  rw [mulVec_smul, hcol, ← mul_smul, mulVec_mulVec, ← Units.val_mul,
    inv_mul_cancel_left] at h
  exact Submodule.mem_span_singleton.mpr ⟨a * c, h⟩

/-- A nontrivial shift along a fixed vector cannot give a second eigenline
with nontrivial eigenvalue unless the fixed vector is on the original line. -/
private theorem shift_mem_line {x w : n → ℂ} {g : GL n ℂ} {a b d : ℂ}
    (hab : a ≠ b) (hd : d ≠ 0) (hg : g.val *ᵥ x ∈ Submodule.span ℂ {x})
    (hw : g.val *ᵥ w = w) (h : a • (g.val *ᵥ (x + d • w)) = b • (x + d • w)) :
    w ∈ Submodule.span ℂ {x} := by
  let S := Submodule.span ℂ {x}
  rw [mulVec_add, mulVec_smul, hw, smul_add, smul_add, add_comm,
    ← sub_eq_sub_iff_add_eq_add, ← sub_smul] at h
  apply (S.smul_mem_iff hd).mp
  apply (S.smul_mem_iff (sub_ne_zero.mpr hab)).mp
  rw [h]
  exact S.sub_mem (S.smul_mem b (Submodule.mem_span_singleton_self _)) (S.smul_mem a hg)

variable {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ}

/-- An algebraic parameter in this period column must be rational.
The comparison jump moving `c` acts nontrivially on the column line
and fixes `w`, so no separate independence assumption is needed. -/
theorem algebraic_period_parameter (r : X.Frames s i n) (hs : LandsIn s qbar)
    (j : n) (c z : ℂ) (v w : n → ℚ) (hc : c ∉ qbar) (hw0 : w ≠ 0)
    (hcol : ∀ a, r.period⁻¹ a j = ((v a : ℂ) + z * (w a : ℂ)) * c)
    (hw : ∀ a, (r.period.val *ᵥ (fun b => (w b : ℂ))) a ∈ qbar)
    (hz : z ∈ qbar) : ∃ q : ℚ, z = (q : ℂ) := by
  let Y := r.hsys
  let e : n → ℂ := Pi.single j 1
  let V : n → ℂ := fun a => (v a : ℂ)
  let W : n → ℂ := fun a => (w a : ℂ)
  let x := V + z • W
  have hgen : Y.Generic := (r.hsys_geometric hs).hComparison.generic
  have he : IsRationalPoint qbar e := by
    apply isRationalPoint_pi_iff.mpr
    intro a
    rw [show e = Pi.single j (1 : ℂ) from rfl, Pi.single_apply]
    split
    · exact isRationalPoint_one
    · exact isRationalPoint_zero
  have hV : IsRationalPoint ℚ V :=
    isRationalPoint_pi_iff.mpr fun a => isRationalPoint_algebraMap (v a)
  have hW : IsRationalPoint ℚ W :=
    isRationalPoint_pi_iff.mpr fun a => isRationalPoint_algebraMap (w a)
  have hW0 : W ≠ 0 := by
    intro h
    apply hw0
    funext a
    have ha : (w a : ℂ) = 0 := congrFun h a
    exact Rat.cast_eq_zero.mp ha
  have hinv : Y.IsInvariant W :=
    (hgen.isInvariant_iff W).mpr ⟨hW, isRationalPoint_pi_iff.mpr fun a =>
      isRationalPoint_iff_mem.mpr (hw a)⟩
  have hx : IsRationalPoint qbar x := by
    intro τ hτ
    change twist τ (V + z • W) = V + z • W
    rw [twist_add, twist_smul, hV τ (.rat τ), hW τ (.rat τ),
      isRationalPoint_iff_mem.mpr hz τ hτ]
  have hI : (Y.P⁻¹).val *ᵥ e = c • x := by
    rw [show e = Pi.single j (1 : ℂ) from rfl, mulVec_single_one]
    exact funext fun a => (hcol a).trans (mul_comm _ _)
  have hc0 : c ≠ 0 := by
    intro h
    apply hc
    rw [h]
    exact qbar.zero_mem
  suffices hrat : IsRationalPoint ℚ z by
    obtain ⟨q, hq⟩ := isRationalPoint_iff.mp hrat
    exact ⟨q, hq.symm⟩
  intro σ hσ
  change σ z = z
  by_contra hσz
  -- A conjugate moving z would force every automorphism over qbar to fix c.
  apply hc
  apply isRationalPoint_iff_mem.mp
  intro ρ hρ
  change ρ c = c
  by_contra hρc
  have hJ : ρ c • ((Y.jump ρ).val *ᵥ x) = c • x := by
    have hP : Y.P.val *ᵥ (c • x) = e := by
      rw [← hI, mulVec_mulVec, Units.mul_inv, one_mulVec]
    have h := congrArg (twist ρ) hP
    rw [twist_matrix_mulVec, twist_smul, twist_complex, hx ρ hρ, he ρ hρ] at h
    rw [← mulVec_smul, RSys.jump, Units.val_mul, ← mulVec_mulVec]
    change (Y.P⁻¹).val *ᵥ (twist ρ Y.P.val *ᵥ (ρ c • x)) = c • x
    rw [h, hI]
  have hσx : twist σ x = x + (σ z - z) • W := by
    change twist σ (V + z • W) = V + z • W + (σ z - z) • W
    rw [twist_add, twist_smul, twist_complex, hV σ hσ, hW σ hσ,
      add_assoc, ← add_smul, add_sub_cancel]
  have hg : twist σ (Y.jump ρ) ∈ Y.group :=
    Y.definedOver_group σ hσ (Y.jump_mem_group hρ)
  have ht := congrArg (twist σ) hJ
  rw [twist_smul, twist_smul, twist_complex, twist_complex, twist_matrix_mulVec,
    ← twist_gl_val, hσx] at ht
  have hmem := shift_mem_line (σ.injective.ne hρc) (sub_ne_zero.mpr hσz)
    (stable_algebraic_line Y hgen hx he hc0 hI hg) (hinv.fixed_group hg) ht
  obtain ⟨t, htW⟩ := Submodule.mem_span_singleton.mp hmem
  have hJW : ρ c • ((Y.jump ρ).val *ᵥ W) = c • W := by
    rw [← htW, mulVec_smul, smul_comm (ρ c) t, hJ, smul_comm t c]
  rw [hinv.fixed_group (Y.jump_mem_group hρ)] at hJW
  exact hρc (smul_left_injective ℂ hW0 hJW)

end EightChambers
