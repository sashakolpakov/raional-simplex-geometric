import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The two conclusions in §1

We rescale the actual complex entries of the period row. The linear
independence statement uses the field of algebraic numbers in ℂ. The
volume fraction, as in the paper, is a real number.
-/
set_option autoImplicit false
noncomputable section

open Real
namespace RationalSimplex

def tate : ℂ := (2 * (π : ℂ) * Complex.I) ^ 2

theorem tate_eq : tate = -4 * (π : ℂ) ^ 2 := by
  rw [tate, mul_pow, Complex.I_sq]
  ring

theorem tate_ne : tate ≠ 0 := by
  rw [tate_eq]
  exact mul_ne_zero (by norm_num)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

def Result (V : ℝ) : Prop :=
  LinearIndependent (algebraicClosure ℚ ℂ) ![(1 : ℂ), (V : ℂ), (π : ℂ) ^ 2] ∧
    Transcendental ℚ (V / (2 * π ^ 2))

theorem rescale {V J : ℝ} (hJ : J = -8 * V)
    (h : ∀ a b d : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ b → IsAlgebraic ℚ d →
      a + b * (J : ℂ) + d * tate = 0 → a = 0 ∧ b = 0 ∧ d = 0) :
    Result V := by
  subst J
  rw [tate_eq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] at h
  have h₄ : IsAlgebraic ℚ (4 : ℂ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 4)
  have h₈ : IsAlgebraic ℚ (8 : ℂ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 8)
  have h₂ : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro u hu
    have eq : (u 0 : ℂ) + (u 1 : ℂ) * V + (u 2 : ℂ) * (π : ℂ) ^ 2 = 0 := by
      simpa [Fin.sum_univ_three, Matrix.cons_val, IntermediateField.smul_def] using hu
    have alg (i : Fin 3) : IsAlgebraic ℚ (u i : ℂ) :=
      mem_algebraicClosure_iff.mp (u i).property
    obtain ⟨ha, hb, hd⟩ := h (8 * (u 0 : ℂ)) (-(u 1 : ℂ)) (-(2 * (u 2 : ℂ)))
      (h₈.mul (alg 0)) (alg 1).neg (h₂.mul (alg 2)).neg (by linear_combination 8 * eq)
    have ha' : (u 0 : ℂ) = 0 := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    have hb' : (u 1 : ℂ) = 0 := neg_eq_zero.mp hb
    have hd' : (u 2 : ℂ) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hd)).resolve_left (by norm_num)
    intro i
    apply Subtype.ext
    fin_cases i
    · exact ha'
    · exact hb'
    · exact hd'
  · intro hq
    have hq' : IsAlgebraic ℚ ((V : ℂ) / (2 * (π : ℂ) ^ 2)) := by
      have e := IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ) hq
      change IsAlgebraic ℚ ((↑(V / (2 * π ^ 2) : ℝ)) : ℂ) at e
      simpa using e
    have hn := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc := h _ _ _ isAlgebraic_zero isAlgebraic_one (h₄.mul hq').neg (by
      field_simp
      ring)
    exact one_ne_zero hc.2.1

end RationalSimplex
