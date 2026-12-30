import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tetrahedron in Section 1

Face normals are indexed by the opposite vertices. Thus the entry for
normals 0 and 1 determines the dihedral angle at edge 23. The columns
of the dual basis point along the vertex rays.
-/

set_option autoImplicit false
noncomputable section

namespace SimplexGeometry

open Matrix
open scoped Real

def a₀ : ℝ := Real.cos (π / 5)

/-- Angles in edge order 01, 02, 03, 12, 13, 23. -/
def angles : Fin 6 → ℝ := ![π/2, π/3, π/3, π/3, π/3, 4*π/5]

theorem angles_rational (i : Fin 6) : ∃ q : ℚ, angles i = (q : ℝ) * π := by
  refine ⟨![1/2, 1/3, 1/3, 1/3, 1/3, 4/5] i, ?_⟩
  fin_cases i <;> norm_num [angles, Matrix.cons_val] <;> ring

theorem parameter_bounds {x : ℝ} (lo : π / 5 ≤ x) (hi : x < π / 2) :
    0 < Real.cos x ∧ Real.cos x < 1 := by
  have hπ := Real.pi_pos
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hi⟩, ?_⟩
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
    (show x ≤ π by linarith) (by linarith)

theorem parameter_bounds₀ : 0 < a₀ ∧ a₀ < 1 :=
  parameter_bounds le_rfl (by linarith [Real.pi_pos])

/-- The Gram matrix of the inward unit normals. -/
def G (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a, -1/2, -1/2;
     a, 1, -1/2, -1/2;
     -1/2, -1/2, 1, 0;
     -1/2, -1/2, 0, 1]

/-- The Gram matrix of the dual basis. -/
def H (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/(2*a*(1-a)), (1-2*a)/(2*a*(1-a)), 1/(2*a), 1/(2*a);
     (1-2*a)/(2*a*(1-a)), 1/(2*a*(1-a)), 1/(2*a), 1/(2*a);
     1/(2*a), 1/(2*a), (1+2*a)/(2*a), 1/(2*a);
     1/(2*a), 1/(2*a), 1/(2*a), (1+2*a)/(2*a)]

/-- Recover the six dihedral angles from the complementary pairs of faces. -/
def dihedral (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![Real.arccos (-M 2 3), Real.arccos (-M 1 3), Real.arccos (-M 1 2),
    Real.arccos (-M 0 3), Real.arccos (-M 0 2), Real.arccos (-M 0 1)]

theorem dihedral_gram : dihedral (G a₀) = angles := by
  have hπ := Real.pi_pos
  have h₂ : Real.arccos 0 = π / 2 := by
    rw [← Real.cos_pi_div_two, Real.arccos_cos (by linarith) (by linarith)]
  have h₃ : Real.arccos (1 / 2) = π / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]
  have h₅ : Real.arccos (-a₀) = 4 * π / 5 := by
    rw [a₀, ← Real.cos_pi_sub, Real.arccos_cos (by linarith) (by linarith)]
    ring
  simp only [dihedral, angles, G, Matrix.cons_val, Matrix.of_apply, neg_zero,
    ← neg_div, neg_neg, h₂, h₃, h₅]

/-- Rows give the linear forms in the completion of squares for G. -/
def frame : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0;
     1, -1, 0, 0;
     -1/2, -1/2, 1, 0;
     -1/2, -1/2, 0, 1]

def diagonalEntries (a : ℝ) : Fin 4 → ℝ := ![a/2, (1-a)/2, 1, 1]

theorem det_frame : frame.det = -2 := by
  have d0 : frame.submatrix Fin.succ (0 : Fin 4).succAbove =
      !![-1, 0, 0; -1/2, 1, 0; -1/2, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have d1 : frame.submatrix Fin.succ (1 : Fin 4).succAbove =
      !![1, 0, 0; -1/2, 1, 0; -1/2, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, d0, d1,
    show frame 0 2 = 0 by rfl, show frame 0 3 = 0 by rfl]
  simp [frame, Matrix.det_fin_three, Matrix.cons_val]
  norm_num

theorem frame_isUnit : IsUnit frame := by
  rw [Matrix.isUnit_iff_isUnit_det, det_frame]
  norm_num

theorem gram_congruence (a : ℝ) :
    G a = frameᴴ * diagonal (diagonalEntries a) * frame := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [G, Fin.sum_univ_four, Matrix.mul_diagonal, frame, diagonalEntries,
      Matrix.cons_val] <;> ring

theorem det_G (a : ℝ) : (G a).det = a * (1 - a) := by
  rw [gram_congruence, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    det_frame, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [diagonalEntries, Matrix.cons_val]
  ring

theorem inverse_G {a : ℝ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    (G a)⁻¹ = H a := by
  have ha : 1 - a ≠ 0 := sub_ne_zero.mpr h1.symm
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G, H, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val] <;>
    field_simp <;> ring

private theorem diagonal_pos {a : ℝ} (ha : 0 < a) (hb : a < 1) (i : Fin 4) :
    0 < diagonalEntries a i := by
  fin_cases i <;> simp [diagonalEntries, Matrix.cons_val] <;> linarith

theorem gram_pos_of_bounds {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    (G a).PosDef := by
  rw [gram_congruence]
  exact Matrix.PosDef.conjTranspose_mul_mul_same
    (Matrix.PosDef.diagonal (diagonal_pos ha hb))
    (Matrix.mulVec_injective_iff_isUnit.mpr frame_isUnit)

theorem gram_pos : (G a₀).PosDef :=
  gram_pos_of_bounds parameter_bounds₀.1 parameter_bounds₀.2

/-- Columns of Euclidean face normals in the varying family. -/
def normals (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal (fun i => Real.sqrt (diagonalEntries a i)) * frame

/-- The columns of N are four independent Euclidean unit normals with
the specified Gram matrix. -/
theorem normals_spec {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    IsUnit (normals a) ∧ (normals a)ᵀ * normals a = G a ∧
      ∀ i, ((normals a)ᵀ * normals a) i i = 1 := by
  let d := fun i => Real.sqrt (diagonalEntries a i)
  let N := diagonal d * frame
  have hd : diagonal d * diagonal d = diagonal (diagonalEntries a) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← sq]
    exact Real.sq_sqrt (diagonal_pos ha hb i).le
  have hN : Nᵀ * N = G a := by
    unfold N
    rw [gram_congruence, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_mul, diagonal_transpose, ← hd]
    simp only [Matrix.mul_assoc]
  change IsUnit N ∧ Nᵀ * N = G a ∧ ∀ i, (Nᵀ * N) i i = 1
  refine ⟨?_, hN, ?_⟩
  · have hu := (gram_pos_of_bounds ha hb).isUnit
    rw [← hN, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_right hu
  · rw [hN]
    intro i
    fin_cases i <;> rfl

theorem normals_exist {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃ N : Matrix (Fin 4) (Fin 4) ℝ, IsUnit N ∧ Nᵀ * N = G a ∧
      ∀ i, (Nᵀ * N) i i = 1 :=
  ⟨normals a, normals_spec ha hb⟩

/-- The leading principal minors of orders one through four. -/
theorem leading_minors (a : ℝ) :
    ((G a).submatrix (Fin.castLE (by decide : 1 ≤ 4)) (Fin.castLE (by decide : 1 ≤ 4))).det = 1 ∧
    ((G a).submatrix (Fin.castLE (by decide : 2 ≤ 4)) (Fin.castLE (by decide : 2 ≤ 4))).det =
      1 - a ^ 2 ∧
    ((G a).submatrix (Fin.castLE (by decide : 3 ≤ 4)) (Fin.castLE (by decide : 3 ≤ 4))).det =
      (1 - a) * (a + 1/2) ∧
    (G a).det = a * (1-a) := by
  refine ⟨?_, ?_, ?_, det_G a⟩
  · rw [Matrix.det_fin_one]
    rfl
  · rw [Matrix.det_fin_two]
    change 1 * 1 - a * a = _
    ring
  · rw [Matrix.det_fin_three]
    change 1 * 1 * 1 - 1 * (-1/2) * (-1/2) - a * a * 1 + a * (-1/2) * (-1/2)
      + (-1/2) * a * (-1/2) - (-1/2) * 1 * (-1/2) = (1-a) * (a+1/2)
    ring

/-- At the collapsing endpoint the sum of the normals is zero in Gram
coordinates, while the first three still have nonsingular Gram matrix. -/
theorem collapse :
    G 0 *ᵥ (fun _ => 1) = 0 ∧
      ((G 0).submatrix (Fin.castLE (by decide : 3 ≤ 4)) (Fin.castLE (by decide : 3 ≤ 4))).det =
      1/2 := by
  constructor
  · funext i
    fin_cases i <;> norm_num [G, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
  · rw [(leading_minors 0).2.2.1]
    norm_num

/-- Cosine of edge 23, obtained by normalizing the dual Gram matrix. -/
theorem edge_cos {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    (G a)⁻¹ 2 3 / Real.sqrt ((G a)⁻¹ 2 2 * (G a)⁻¹ 3 3) = 1 / (1 + 2*a) := by
  rw [inverse_G ha.ne' hb.ne]
  change 1 / (2*a) / Real.sqrt ((1+2*a)/(2*a) * ((1+2*a)/(2*a))) = _
  rw [← sq, Real.sqrt_sq (by positivity)]
  field_simp

end SimplexGeometry
