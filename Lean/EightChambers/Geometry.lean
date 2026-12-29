module

public import Mathlib

/-!
# The two real Gram matrices

Face coordinates are scalar products with the inward unit normals. Their
ambient quadratic form has matrix inverse to the Gram matrix of normals.
The same change of basis diagonalizes the two Gram matrices by congruence.
-/

@[expose] public section
noncomputable section

namespace EightChambers.Geometry

open Matrix
open scoped Real

def aPlus : ℝ := (1 + Real.sqrt 5) / 4
def aMinus : ℝ := (1 - Real.sqrt 5) / 4

theorem aPlus_bounds : 0 < aPlus ∧ aPlus < 1 := by
  unfold aPlus
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  constructor
  · positivity
  · nlinarith [sq_nonneg (Real.sqrt 5 - 3)]

theorem aMinus_bounds : -(1 / 2) < aMinus ∧ aMinus < 0 := by
  unfold aMinus
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h := Real.sqrt_nonneg 5
  constructor
  · nlinarith [sq_nonneg (Real.sqrt 5 - 3)]
  · nlinarith [mul_nonneg h (show (0 : ℝ) ≤ 1 by norm_num)]

theorem cos_dihedral_plus : Real.cos (4 * π / 5) = -aPlus := by
  rw [show 4 * π / 5 = π - π / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
  rfl

theorem cos_dihedral_minus : Real.cos (2 * π / 5) = -aMinus := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold aMinus
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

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

def q (a : ℝ) (t : Fin 4 → ℝ) : ℝ := dotProduct t (H a *ᵥ t)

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

theorem inverse_G_plus : (G aPlus)⁻¹ = H aPlus :=
  inverse_G aPlus_bounds.1.ne' aPlus_bounds.2.ne

theorem inverse_G_minus : (G aMinus)⁻¹ = H aMinus :=
  inverse_G aMinus_bounds.2.ne (aMinus_bounds.2.trans zero_lt_one).ne

theorem det_G_plus_pos : 0 < (G aPlus).det := by
  rw [det_G]
  exact mul_pos aPlus_bounds.1 (sub_pos.mpr aPlus_bounds.2)

theorem det_G_minus_neg : (G aMinus).det < 0 := by
  rw [det_G]
  exact mul_neg_of_neg_of_pos aMinus_bounds.2 (sub_pos.mpr (aMinus_bounds.2.trans zero_lt_one))

theorem det_H_plus_pos : 0 < (H aPlus).det := by
  rw [← inverse_G_plus, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_pos.mpr det_G_plus_pos

theorem det_H_minus_neg : (H aMinus).det < 0 := by
  rw [← inverse_G_minus, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_lt_zero.mpr det_G_minus_neg

theorem G_plus_posDef : (G aPlus).PosDef := by
  rw [gram_congruence]
  refine Matrix.PosDef.conjTranspose_mul_mul_same (Matrix.PosDef.diagonal ?_)
    (Matrix.mulVec_injective_iff_isUnit.mpr frame_isUnit)
  intro i
  have h := aPlus_bounds
  fin_cases i <;> simp [diagonalEntries, Matrix.cons_val] <;> linarith

theorem H_plus_posDef : (H aPlus).PosDef := by
  rw [← inverse_G_plus]
  exact G_plus_posDef.inv

theorem q_plus_pos {t : Fin 4 → ℝ} (ht : t ≠ 0) : 0 < q aPlus t := by
  simpa [q] using H_plus_posDef.dotProduct_mulVec_pos ht

/-- The congruence has exactly one negative diagonal entry at the second place. -/
theorem minus_diagonal_signs :
    diagonalEntries aMinus 0 < 0 ∧ ∀ i : Fin 4, i ≠ 0 → 0 < diagonalEntries aMinus i := by
  have h := aMinus_bounds.2
  constructor
  · norm_num [diagonalEntries]
    linarith
  · intro i hi
    fin_cases i <;> simp [diagonalEntries, Matrix.cons_val] at hi ⊢
    linarith

theorem H_minus_neg (i j : Fin 4) : H aMinus i j < 0 := by
  obtain ⟨lo, hi⟩ := aMinus_bounds
  have h : 2 * aMinus < 0 := by linarith
  have h' : 2 * aMinus * (1 - aMinus) < 0 := mul_neg_of_neg_of_pos h (by linarith)
  have h00 := div_neg_of_pos_of_neg zero_lt_one h'
  have h01 := div_neg_of_pos_of_neg (show 0 < 1 - 2 * aMinus by linarith) h'
  have h02 := div_neg_of_pos_of_neg zero_lt_one h
  have h22 := div_neg_of_pos_of_neg (show 0 < 1 + 2 * aMinus by linarith) h
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h22

/-- The whole nonnegative cone, apart from the origin, is timelike. -/
theorem q_minus_neg {t : Fin 4 → ℝ} (hn : ∀ i, 0 ≤ t i) (ht : t ≠ 0) :
    q aMinus t < 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
  have hp : 0 < t j := (hn j).lt_of_ne (Ne.symm hj)
  have hv (i : Fin 4) : (H aMinus *ᵥ t) i < 0 := by
    change ∑ k, H aMinus i k * t k < 0
    refine Finset.sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg
      (H_minus_neg i k).le (hn k)) ?_
    exact ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos (H_minus_neg i j) hp⟩
  change ∑ i, t i * (H aMinus *ᵥ t) i < 0
  refine Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hn i) (hv i).le) ?_
  exact ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg hp (hv j)⟩

theorem q_minus_neg_simplex {t : Fin 4 → ℝ} (hn : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    q aMinus t < 0 := by
  refine q_minus_neg hn ?_
  rintro rfl
  simp at hs

private theorem complex_scale (x : ℝ) : ∃ z : ℂ, z * z = Complex.ofRealHom x := by
  change ∃ z : ℂ, z * z = (x : ℂ)
  by_cases h : 0 ≤ x
  · exact ⟨Real.sqrt x, by rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt h]⟩
  · refine ⟨(Real.sqrt (-x) : ℂ) * Complex.I, ?_⟩
    rw [← sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    simp

/-- Over the complex numbers the conjugate quadric can be written as a
sum of four squares. The change of coordinates uses transpose, without
complex conjugation. -/
theorem sphere_congruence :
    ∃ C : Matrix (Fin 4) (Fin 4) ℂ,
      Cᵀ * Complex.ofRealHom.mapMatrix (H aMinus) * C = 1 := by
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice fun i => complex_scale (diagonalEntries aMinus i)
  let B := Complex.ofRealHom.mapMatrix frame
  let A := diagonal r * B
  have hd : diagonal r * diagonal r =
      Complex.ofRealHom.mapMatrix (diagonal (diagonalEntries aMinus)) := by
    rw [Matrix.diagonal_mul_diagonal, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    simp_rw [hr]
  have hA : Aᵀ * A = Complex.ofRealHom.mapMatrix (G aMinus) := by
    rw [gram_congruence, Matrix.conjTranspose_eq_transpose_of_trivial, map_mul, map_mul, ← hd]
    change (diagonal r * B)ᵀ * (diagonal r * B) = Bᵀ * (diagonal r * diagonal r) * B
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
  refine ⟨Aᵀ, ?_⟩
  rw [Matrix.transpose_transpose, mul_eq_one_comm, ← Matrix.mul_assoc, hA,
    ← map_mul, ← inverse_G_minus, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      det_G_minus_neg.ne), map_one]

end EightChambers.Geometry
