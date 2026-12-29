module

public import EightChambers.Geometry
public import Mathlib.Tactic.FunProp

/-!
# Retraction of the normalized lifts

Write a lift as x + i y. The equation q(x + i y) = 1 is equivalent
to two real equations. The deformation below is equivariant under
simultaneous negation and preserves the inverse image of each wall.
-/

@[expose] public noncomputable section

namespace EightChambers.Retraction

open EightChambers.Geometry Matrix

abbrev Vec := Fin 4 → ℝ
abbrev Point := Vec × Vec

def polar (x y : Vec) : ℝ := dotProduct x (H aPlus *ᵥ y)

def OnLift (z : Point) : Prop :=
  q aPlus z.1 - q aPlus z.2 = 1 ∧ polar z.1 z.2 = 0

def OnWall (i : Fin 4) (z : Point) : Prop := z.1 i = 0 ∧ z.2 i = 0

def denom (s : ℝ) (z : Point) : ℝ :=
  Real.sqrt (1 + (1 - s ^ 2) * q aPlus z.2)

def deform (s : ℝ) (z : Point) : Point :=
  ((denom s z)⁻¹ • z.1, (s * (denom s z)⁻¹) • z.2)

theorem q_smul (r : ℝ) (x : Vec) : q aPlus (r • x) = r ^ 2 * q aPlus x := by
  rw [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    q, sq, mul_assoc]

theorem polar_smul (r s : ℝ) (x y : Vec) :
    polar (r • x) (s • y) = r * (s * polar x y) := by
  rw [polar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  rfl

theorem q_nonneg (x : Vec) : 0 ≤ q aPlus x := by
  by_cases hx : x = 0
  · simp [hx, q]
  · exact (q_plus_pos hx).le

theorem radicand_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (z : Point) :
    0 < 1 + (1 - s ^ 2) * q aPlus z.2 := by
  have h : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h (q_nonneg z.2))

theorem denom_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (z : Point) :
    0 < denom s z := Real.sqrt_pos.mpr (radicand_pos hs z)

theorem deform_lift {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {z : Point} (hz : OnLift z) :
    OnLift (deform s z) := by
  have hd : denom s z ≠ 0 := (denom_pos hs z).ne'
  have hsq : denom s z ^ 2 = 1 + (1 - s ^ 2) * q aPlus z.2 :=
    Real.sq_sqrt (radicand_pos hs z).le
  unfold OnLift deform
  dsimp only
  rw [q_smul, q_smul, polar_smul, hz.2]
  constructor
  · field_simp
    linarith [hz.1]
  · ring

theorem deform_neg (s : ℝ) (z : Point) : deform s (-z) = -deform s z := by
  have hd : denom s (-z) = denom s z := by
    simp [denom, q, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
  simp [deform, hd]

theorem deform_wall (s : ℝ) {i : Fin 4} {z : Point} (hz : OnWall i z) :
    OnWall i (deform s z) := by
  simp [OnWall, deform, hz.1, hz.2]

@[simp] theorem deform_one (z : Point) : deform 1 z = z := by
  simp [deform, denom]

@[simp] theorem deform_zero_real (z : Point) : (deform 0 z).2 = 0 := by
  simp [deform]

theorem deform_fixes_real (s : ℝ) {z : Point} (hz : z.2 = 0) : deform s z = z := by
  ext <;> simp [deform, denom, hz, q]

theorem continuous_q : Continuous (q aPlus) := by
  unfold q
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem continuous_deform :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Point => deform p.1 p.2) := by
  have hc : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Point => denom p.1 p.2) := by
    unfold denom
    have := continuous_q
    fun_prop
  have hi := hc.inv₀ (fun p => (denom_pos p.1.property p.2).ne')
  have hs : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Point => (p.1 : ℝ)) := by fun_prop
  exact (hi.smul continuous_snd.fst).prodMk ((hs.mul hi).smul continuous_snd.snd)

end EightChambers.Retraction
