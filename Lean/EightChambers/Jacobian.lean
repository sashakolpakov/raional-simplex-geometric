module

public import EightChambers.Integral

/-! # The volume element in face coordinates

The first column of the moving frame is the unit normal and the last three
columns are the actual partial derivatives of the radial parametrization.
Taking the absolute Gram determinant works in both signatures.
-/

@[expose] public noncomputable section

open MeasureTheory Matrix EightChambers.Geometry
namespace EightChambers

def tangent (j : Fin 3) : Fin 4 → ℝ :=
  Fin.cons (-1) (Pi.single j 1)

def affineFrame (x : Chart) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => Fin.cases (barycentric x i) (fun k => tangent k i) j

theorem affine_det (x : Chart) : (affineFrame x).det = 1 := by
  have h : ∀ i : Fin 4, (-1 : ℝ) ^ i.val *
      ((affineFrame x).submatrix i.succAbove Fin.succ).det = 1 := by
    have h0 : (affineFrame x).submatrix (0 : Fin 4).succAbove Fin.succ =
        !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h1 : (affineFrame x).submatrix (1 : Fin 4).succAbove Fin.succ =
        !![-1, -1, -1; 0, 1, 0; 0, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h2 : (affineFrame x).submatrix (2 : Fin 4).succAbove Fin.succ =
        !![-1, -1, -1; 1, 0, 0; 0, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h3 : (affineFrame x).submatrix (3 : Fin 4).succAbove Fin.succ =
        !![-1, -1, -1; 1, 0, 0; 0, 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    intro i
    fin_cases i
    · change (-1 : ℝ) ^ 0 * ((affineFrame x).submatrix (0 : Fin 4).succAbove Fin.succ).det = 1
      rw [h0]
      norm_num [det_fin_three]
    · change (-1 : ℝ) ^ 1 * ((affineFrame x).submatrix (1 : Fin 4).succAbove Fin.succ).det = 1
      rw [h1]
      norm_num [det_fin_three]
    · change (-1 : ℝ) ^ 2 * ((affineFrame x).submatrix (2 : Fin 4).succAbove Fin.succ).det = 1
      rw [h2]
      norm_num [det_fin_three]
    · change (-1 : ℝ) ^ 3 * ((affineFrame x).submatrix (3 : Fin 4).succAbove Fin.succ).det = 1
      rw [h3]
      norm_num [det_fin_three]
  rw [det_succ_column_zero]
  refine Eq.trans ?_ (barycentric_sum x)
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, h i, one_mul]
  rfl

theorem barycentric_line (x : Chart) (j : Fin 3) (u : ℝ) :
    barycentric (x + u • Pi.single j 1) = barycentric x + u • tangent j := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [barycentric, tangent, Pi.single_apply, Finset.sum_add_distrib,
      mul_ite, Finset.sum_ite_eq']
    ring
  · simp [barycentric, tangent]

def multiplier (a : ℝ) (x : Chart) : ℝ :=
  (Real.sqrt |q a (barycentric x)|)⁻¹

def radial (a : ℝ) (x : Chart) : Fin 4 → ℝ :=
  multiplier a x • barycentric x

theorem radial_norm (a : ℝ) (x : Chart) (hn : q a (barycentric x) ≠ 0) :
    |q a (radial a x)| = 1 := by
  have h (r : ℝ) (z : Fin 4 → ℝ) : q a (r • z) = r ^ 2 * q a z := by
    rw [q, q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [radial, h, multiplier, inv_pow, Real.sq_sqrt (abs_nonneg _),
    abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hn)]

def movingFrame (a : ℝ) (x : Chart) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => Fin.cases (radial a x i) (fun k =>
    deriv (fun u : ℝ => radial a (x + u • Pi.single k 1)) 0 i) j

theorem movingFrame_eq (a : ℝ) (x : Chart) (hn : q a (barycentric x) ≠ 0) :
    movingFrame a x = affineFrame x * radialFactor (multiplier a x)
      (fun j => deriv (fun u : ℝ => multiplier a (x + u • Pi.single j 1)) 0) := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [movingFrame, Matrix.mul_apply, radialFactor, affineFrame, radial, mul_comm]
  have ht : HasDerivAt (fun u : ℝ => barycentric (x + u • Pi.single k 1)) (tangent k) 0 := by
    simp_rw [barycentric_line]
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (tangent k)).const_add (barycentric x))
  have hm : DifferentiableAt ℝ (fun u : ℝ => multiplier a (x + u • Pi.single k 1)) 0 := by
    have hq : DifferentiableAt ℝ
        (fun u : ℝ => q a (barycentric (x + u • Pi.single k 1))) 0 := by
      simp_rw [barycentric_line]
      unfold q Matrix.mulVec dotProduct
      fun_prop
    have hn' : q a (barycentric (x + (0 : ℝ) • Pi.single k 1)) ≠ 0 := by simpa
    exact ((hq.abs hn').sqrt (abs_ne_zero.mpr hn')).inv
      (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hn'))
  have hd := (hm.hasDerivAt.smul ht).deriv
  change deriv (fun u : ℝ => radial a (x + u • Pi.single k 1)) 0 = _ at hd
  simp [movingFrame, hd, Matrix.mul_apply, Fin.sum_univ_succ, affineFrame, radialFactor,
    Fin.succ_ne_zero, (Fin.succ_ne_zero k).symm, mul_ite, Finset.sum_ite_eq', mul_comm, add_comm]

theorem moving_det (a : ℝ) (x : Chart) (hn : q a (barycentric x) ≠ 0) :
    (movingFrame a x).det = density a x := by
  rw [movingFrame_eq a x hn]
  have h := radial_det 1 (affineFrame x) (multiplier a x)
    (fun j => deriv (fun u : ℝ => multiplier a (x + u • Pi.single j 1)) 0)
  rw [one_mul, det_one, affine_det, one_mul, one_mul] at h
  rw [h, multiplier, show 4 = 2 * 2 from rfl, pow_mul, inv_pow,
    Real.sq_sqrt (abs_nonneg _), inv_pow, sq_abs, density, one_div]

/-- Gram volume of the parametrized tetrahedron, using the radial unit normal. -/
def chartVolume (a : ℝ) : ℝ :=
  ∫ x in simplexDomain,
    Real.sqrt |((movingFrame a x)ᵀ * H a * movingFrame a x).det|

theorem chartVolume_eq (a : ℝ) (hn : ∀ x ∈ simplexDomain, q a (barycentric x) ≠ 0) :
    chartVolume a = Real.sqrt |(H a).det| * simplexIntegral a := by
  unfold chartVolume simplexIntegral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun simplex_compact.measurableSet
  intro x hx
  dsimp only
  rw [det_mul, det_mul, det_transpose, moving_det a x (hn x hx),
    mul_comm (density a x), mul_assoc, ← sq (density a x), abs_mul,
    abs_of_nonneg (sq_nonneg (density a x)), Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq (show 0 ≤ density a x by unfold density; positivity)]

theorem spherical_chart : chartVolume aPlus = sphericalVolume := by
  rw [chartVolume_eq, abs_of_pos det_H_plus_pos, sphericalVolume]
  intro x _
  apply (q_plus_pos _).ne'
  intro h
  have hsum := barycentric_sum x
  simp [h] at hsum

theorem hyperbolic_chart : chartVolume aMinus =
    Real.sqrt |(H aMinus).det| * simplexIntegral aMinus :=
  chartVolume_eq _ fun x hx =>
    (q_minus_neg_simplex (barycentric_nonneg hx) (barycentric_sum x)).ne

end EightChambers
