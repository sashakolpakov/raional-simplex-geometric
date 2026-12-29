module

public import Mathlib

/-!
# The eight projective chambers

Fix the first sign to be positive. The other three signs in order are
`+++`, `++-`, `+-+`, `+--`, `-++`, `-+-`, `--+`, `---`.
The projected lune for a pair of faces contains exactly the chambers whose
two signs agree. Its index runs over 01, 02, 03, 12, 13, 23 in that order.
-/

@[expose] public section

namespace EightChambers

/-- Sums over real projective space, the six projected lunes, and the simplex. -/
def periods {R : Type*} [Add R] (x : Fin 8 → R) : Fin 8 → R :=
  ![x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7,
    x 0 + x 1 + x 2 + x 3,
    x 0 + x 1 + x 4 + x 5,
    x 0 + x 2 + x 4 + x 6,
    x 0 + x 1 + x 6 + x 7,
    x 0 + x 2 + x 5 + x 7,
    x 0 + x 3 + x 4 + x 7,
    x 0]

/-- The period over real projective space. -/
def whole {R : Type*} [Add R] (x : Fin 8 → R) : R := periods x 0

/-- The period over the projected lune in position `j`. -/
def lune {R : Type*} [Add R] (x : Fin 8 → R) (j : Fin 6) : R :=
  periods x j.succ.castSucc

/-- Recover chamber periods by half-integral linear combinations. -/
def recover {K : Type*} [Field K] (y : Fin 8 → K) : Fin 8 → K :=
  ![y 7,
    (y 1 + y 2 + y 4 - y 0) / 2 - y 7,
    (y 1 + y 3 + y 5 - y 0) / 2 - y 7,
    y 0 + y 7 - (y 2 + y 3 + y 4 + y 5) / 2,
    (y 2 + y 3 + y 6 - y 0) / 2 - y 7,
    y 0 + y 7 - (y 1 + y 3 + y 4 + y 6) / 2,
    y 0 + y 7 - (y 1 + y 2 + y 5 + y 6) / 2,
    (y 4 + y 5 + y 6 - y 0) / 2 - y 7]

theorem recover_periods {K : Type*} [Field K] [CharZero K] (x : Fin 8 → K) :
    recover (periods x) = x := by
  funext i
  fin_cases i <;> simp [recover, periods] <;> ring

/-- Each row records the coefficients of one of the eight cycles. -/
def chamberMatrix : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j => periods (Pi.single j 1) i

theorem chamberMatrix_mulVec (x : Fin 8 → ℚ) :
    chamberMatrix.mulVec x = periods x := by
  funext i
  fin_cases i <;>
    simp [chamberMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, periods,
      Pi.single_apply] <;> ring

theorem chamberMatrix_isUnit : IsUnit chamberMatrix := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [chamberMatrix_mulVec, chamberMatrix_mulVec] at h
  exact (recover_periods x).symm.trans ((congrArg recover h).trans (recover_periods y))

/-- The whole projective space, the six lunes and the simplex form a rational basis. -/
noncomputable def chamberBasis : Module.Basis (Fin 8) ℚ (Fin 8 → ℚ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (Matrix.linearIndependent_rows_of_isUnit chamberMatrix_isUnit)
    (Module.finrank_fintype_fun_eq_card ℚ).symm

@[simp] theorem chamberBasis_apply (i : Fin 8) :
    chamberBasis i = chamberMatrix.row i := by
  simp [chamberBasis]

/-- The oriented coefficient of the vertex where the last three faces meet.
The simplex has coefficient +1. -/
def corner : Fin 8 → ℚ := ![1, -1, -1, 1, -1, 1, 1, -1]

/-- A negative sign in any one of the three free coordinates reverses
the orientation. The three coordinates are the bits of the chamber index. -/
theorem corner_sign (i : Fin 8) :
    corner i = (if i.val.testBit 2 then -1 else 1) *
      (if i.val.testBit 1 then -1 else 1) * (if i.val.testBit 0 then -1 else 1) := by
  fin_cases i <;> simp [corner, Nat.testBit, Nat.shiftRight_eq_div_pow]

theorem periods_corner : periods corner = ![0, 0, 0, 0, 0, 0, 0, 1] := by
  funext i
  fin_cases i <;> simp [periods, corner]

/-- Once the first seven cycle periods are rational multiples of a scalar,
the simplex period contributes along exactly the corner vector. -/
theorem chamber_period_decomposition (x : Fin 8 → ℂ) (c : ℂ)
    (hw : ∃ r : ℚ, whole x = (r : ℂ) * c)
    (hl : ∀ j : Fin 6, ∃ r : ℚ, lune x j = (r : ℂ) * c) :
    ∃ v : Fin 8 → ℚ, v 0 = 0 ∧
      ∀ i, x i = (v i : ℂ) * c + (corner i : ℂ) * x 0 := by
  obtain ⟨a, ha⟩ := hw
  choose b hb using hl
  let y := ![a, b 0, b 1, b 2, b 3, b 4, b 5, 0]
  have h : periods x =
      ![(a : ℂ) * c, (b 0 : ℂ) * c, (b 1 : ℂ) * c, (b 2 : ℂ) * c,
        (b 3 : ℂ) * c, (b 4 : ℂ) * c, (b 5 : ℂ) * c, x 0] := by
    funext j
    fin_cases j
    · exact ha
    · exact hb 0
    · exact hb 1
    · exact hb 2
    · exact hb 3
    · exact hb 4
    · exact hb 5
    · rfl
  refine ⟨recover y, rfl, fun i => ?_⟩
  conv_lhs => rw [← recover_periods x]
  rw [h]
  fin_cases i <;> simp [recover, y, corner] <;> ring

/-- If the eight cycle periods are rational multiples of a common scalar,
then so is each individual chamber period. The scalar may even be zero. -/
theorem rational_chamber_periods (x : Fin 8 → ℂ) (c : ℂ)
    (hw : ∃ r : ℚ, whole x = (r : ℂ) * c)
    (hl : ∀ j : Fin 6, ∃ r : ℚ, lune x j = (r : ℂ) * c)
    (ht : ∃ r : ℚ, x 0 = (r : ℂ) * c) :
    ∃ v : Fin 8 → ℚ, ∀ i, x i = (v i : ℂ) * c := by
  obtain ⟨v, _, hv⟩ := chamber_period_decomposition x c hw hl
  obtain ⟨r, hr⟩ := ht
  refine ⟨fun i => v i + corner i * r, fun i => ?_⟩
  rw [hv i, hr]
  push_cast
  ring

end EightChambers
