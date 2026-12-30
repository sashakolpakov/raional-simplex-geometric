import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The moving endpoint in Section 2

Write a = cos x. The equation for w² is quadratic. Rationalizing the
smaller root gives a formula continuous even at a = 0.
-/

set_option autoImplicit false
noncomputable section

open Real Set
namespace SimplexParameter

def w (x : ℝ) : ℝ :=
  √(2 * cos x / (1 + cos x + √((1 - cos x) * (1 + 3 * cos x))))

private lemma bounds {x : ℝ} (hx : x ∈ Ico (π / 5) (π / 2)) :
    0 < cos x ∧ 0 < 1 - cos x := by
  have hπ := pi_pos
  have h₀ := hx.1
  have h₁ := hx.2
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩, sub_pos.mpr ?_⟩
  simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
    (show x ≤ π by linarith) (by linarith)

theorem param (x : ℝ) (hx : x ∈ Ico (π / 5) (π / 2)) :
    0 < w x ∧ w x < 1 ∧ cos x * (1 - w x ^ 2 + w x ^ 4) = w x ^ 2 := by
  obtain ⟨h₀, h₁⟩ := bounds hx
  let a := cos x
  let d := √((1 - a) * (1 + 3 * a))
  change 0 < a at h₀
  change 0 < 1 - a at h₁
  have hd : 0 ≤ d := sqrt_nonneg _
  have hd₂ : d ^ 2 = (1 - a) * (1 + 3 * a) := sq_sqrt (by positivity)
  have hp : 0 < 1 + a + d := by positivity
  have hu : 0 < 2 * a / (1 + a + d) := by positivity
  have hw : w x ^ 2 * (1 + a + d) = 2 * a := by
    change (√(2 * a / (1 + a + d))) ^ 2 * (1 + a + d) = 2 * a
    rw [sq_sqrt hu.le, div_mul_cancel₀ _ hp.ne']
  refine ⟨sqrt_pos_of_pos hu, (sqrt_lt' one_pos).mpr ?_, ?_⟩
  · change 2 * a / (1 + a + d) < 1 ^ 2
    rw [one_pow, div_lt_one hp]
    linarith
  · apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      _ = a * ((1 + a + d) ^ 2 - (w x ^ 2 * (1 + a + d)) * (1 + a + d) +
            (w x ^ 2 * (1 + a + d)) ^ 2) := by dsimp [a]; ring
      _ = (w x ^ 2 * (1 + a + d)) * (1 + a + d) := by
        rw [hw]
        linear_combination a * hd₂
      _ = _ := by ring

theorem w_end : w (π / 2) = 0 := by simp [w]

theorem w_diff (x : ℝ) (hx : x ∈ Ico (π / 5) (π / 2)) :
    DifferentiableAt ℝ w x := by
  obtain ⟨h₀, h₁⟩ := bounds hx
  unfold w
  fun_prop (disch := positivity)

theorem w_cont : ContinuousOn w (Icc (π / 5) (π / 2)) := by
  intro x hx
  have h₀ : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hx.1], hx.2⟩
  apply ContinuousAt.continuousWithinAt
  unfold w
  fun_prop (disch := positivity)

/-- At the counterexample the discriminant equals cos²(π/5). -/
theorem w_start : w (π / 5) ^ 2 = (1 + √5) / 2 - 1 := by
  let a := cos (π / 5)
  have ha : 0 < a := (bounds (x := π / 5) ⟨le_rfl, by linarith [pi_pos]⟩).1
  have hq : 4 * a ^ 2 - 2 * a - 1 = 0 := quadratic_root_cos_pi_div_five
  have hd : (1 - a) * (1 + 3 * a) = a ^ 2 := by linear_combination -hq
  change (√(2 * a / (1 + a + √((1 - a) * (1 + 3 * a))))) ^ 2 = _
  rw [hd, sqrt_sq ha.le, sq_sqrt (by positivity)]
  calc
    _ = 2 * a - 1 := by
      apply (div_eq_iff (by positivity)).mpr
      linear_combination -hq
    _ = _ := by rw [show a = (1 + √5) / 4 from cos_pi_div_five]; ring

end SimplexParameter
