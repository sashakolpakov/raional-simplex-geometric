module

public import EightChambers.Chambers
public import EightChambers.Integral
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# The contradiction from two conjugate periods

A rational cycle in a chosen basis is a rational row. We do not assume
that the two cycles at the second embedding extend to a specified basis.
The only formula used for the complex sphere is its change of volume
by the determinant of the change of variables.
-/

@[expose] public section
noncomputable section

namespace EightChambers
open EightChambers.Geometry Real

/-- Evaluate an integration column on a rational cycle. -/
def integrateRow (b : Fin 8 → ℚ) (y : Fin 8 → ℂ) : ℂ :=
  ∑ i, (b i : ℂ) * y i

/-- The face order is 01,02,03,12,13,23. The angle of a face pair
is at the complementary edge. -/
def angleFraction : Fin 6 → ℚ := ![4/5, 1/3, 1/3, 1/3, 1/3, 1/2]

theorem pair_multiples (b : Fin 8 → ℚ) (y : Fin 8 → ℂ) (c : ℂ)
    (v : Fin 8 → ℚ) (h : ∀ i, y i = (v i : ℂ) * c) :
    ∃ r : ℚ, integrateRow b y = (r : ℂ) * c := by
  refine ⟨∑ i, b i * v i, ?_⟩
  simp [integrateRow, h, Finset.sum_mul, mul_assoc]

/-- A nonzero real period forces every rational cycle to have real
period if the whole column consists of rational multiples. -/
theorem real_of_multiples {y : Fin 8 → ℂ} {c : ℂ} {v : Fin 8 → ℚ}
    (h : ∀ i, y i = (v i : ℂ) * c)
    {a : Fin 8 → ℚ} {u : ℝ} (hu : u ≠ 0)
    (ha : integrateRow a y = (u : ℂ)) (b : Fin 8 → ℚ) :
    (integrateRow b y).im = 0 := by
  obtain ⟨r, hr⟩ := pair_multiples a y c v h
  obtain ⟨s, hs⟩ := pair_multiples b y c v h
  have hr0 : (r : ℝ) ≠ 0 := by
    intro hzero
    have : r = 0 := by exact_mod_cast hzero
    rw [this, Rat.cast_zero, zero_mul, ha] at hr
    exact hu (Complex.ofReal_eq_zero.mp hr)
  have hzero := congrArg Complex.im (hr.symm.trans ha)
  simp at hzero
  have hc : c.im = 0 := hzero.resolve_left (by exact_mod_cast hr0)
  rw [hs]
  simp [hc]

/-- The conjugate sphere integral cannot lie on the real axis. -/
theorem sphere_not_real (C : Matrix (Fin 4) (Fin 4) ℂ)
    (hC : C.transpose * (Complex.ofRealHom.mapMatrix (H aMinus)) * C = 1) :
    (((2 * π ^ 2 : ℝ) : ℂ) * C.det).im ≠ 0 := by
  have hd := congrArg Matrix.det hC
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one,
      ← RingHom.map_det] at hd
  change C.det * ((H aMinus).det : ℂ) * C.det = 1 at hd
  have hpi : 0 < (2 * π ^ 2 : ℝ) := by positivity
  intro hreal
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero] at hreal
  have hi := (mul_eq_zero.mp hreal).resolve_left hpi.ne'
  have h := congrArg Complex.re hd
  simp [Complex.mul_re, Complex.mul_im, hi] at h
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg C.det.re) det_H_minus_neg.le
  nlinarith

/-- The volume of real projective space in the coordinates of the form. -/
def projectiveIntegral : ℝ := π ^ 2 / Real.sqrt (H aPlus).det

/-- The geometric identifications in Sections 2 and 3, expressed on
two integration columns of the same algebraic form. -/
structure VolumeData (x y : Fin 8 → ℂ) where
  projective : whole x = (projectiveIntegral : ℂ)
  lunes : ∀ j, lune x j = (angleFraction j : ℂ) * (projectiveIntegral : ℂ)
  simplex : x 0 = (simplexIntegral aPlus : ℂ)
  hyperbolic : Fin 8 → ℚ
  hyperbolic_period : integrateRow hyperbolic y = (simplexIntegral aMinus : ℂ)
  sphere_period : ∀ C : Matrix (Fin 4) (Fin 4) ℂ,
    C.transpose * (Complex.ofRealHom.mapMatrix (H aMinus)) * C = 1 →
    ∃ b : Fin 8 → ℚ, integrateRow b y = ((2 * π ^ 2 : ℝ) : ℂ) * C.det

theorem VolumeData.source {x y : Fin 8 → ℂ} (D : VolumeData x y)
    (h : ¬ Irrational (sphericalVolume / (2 * π ^ 2))) :
    ∃ v : Fin 8 → ℚ, ∀ i, x i = (v i : ℂ) * (projectiveIntegral : ℂ) := by
  classical
  unfold Irrational at h
  obtain ⟨r, hr⟩ := not_not.mp h
  refine rational_chamber_periods x _ ⟨1, by simpa using D.projective⟩
    (fun j => ⟨angleFraction j, D.lunes j⟩) ⟨2*r, ?_⟩
  have hv := (eq_div_iff (by positivity : (2 * π ^ 2 : ℝ) ≠ 0)).mp hr
  rw [D.simplex]
  have hh : simplexIntegral aPlus = ((2*r : ℚ) : ℝ) * projectiveIntegral := by
    unfold projectiveIntegral
    rw [← mul_div_assoc, eq_div_iff (Real.sqrt_pos.mpr det_H_plus_pos).ne']
    unfold sphericalVolume at hv
    push_cast
    linear_combination -hv
  rw [hh]
  push_cast
  rfl

theorem VolumeData.obstruction {x y : Fin 8 → ℂ} (D : VolumeData x y)
    (h : ∃ c : ℂ, ∃ v : Fin 8 → ℚ, ∀ i, y i = (v i : ℂ) * c) : False := by
  obtain ⟨_, _, hv⟩ := h
  obtain ⟨C, hC⟩ := sphere_congruence
  obtain ⟨b, hb⟩ := D.sphere_period C hC
  have hreal := real_of_multiples hv hyperbolic_integral_pos.ne' D.hyperbolic_period b
  rw [hb] at hreal
  exact sphere_not_real C hC hreal

end EightChambers
