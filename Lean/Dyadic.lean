import Action
import Parameter
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.ZMod
import Mathlib.Tactic.NormNum

/-!
# The two covers over the 2-adic integers

This connects the meridian calculation, the fourth-root cover, the
square-root sign and the spanning proof. Only the geometric path and
field data are supplied as inputs.
-/

set_option autoImplicit false
noncomputable section
namespace Dyadic

def reduce : ℤ_[2] →+* ZMod 2 := PadicInt.toZModPow 1

theorem continuous_reduce : Continuous reduce := by
  apply continuous_def.mpr
  intro U _
  apply Metric.isOpen_iff.mpr
  intro x hx
  refine ⟨(2 : ℝ) ^ (-(1 : ℕ) : ℤ), by positivity, ?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (y-x) 1).mp (by simpa using hy.le)
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at h
  change reduce y = reduce x at h
  change reduce y ∈ U
  rw [h]
  exact hx

theorem kernel_reduce (x : ℤ_[2]) (h : reduce x = 0) : ∃ n, x = 2 * n := by
  have hx : x ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 1) := h
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hx
  change (2 : ℤ_[2]) ∣ x
  simpa using hx

variable {G L : Type*} [Group G] [Group L] [TopologicalSpace L]
  (P : PathAction.Data G L ℤ_[2])

theorem kernel_closed : IsClosed {u | ∃ k, P.lifted.D u = 4 * k} := by
  have h : Continuous P.lifted.D := P.contD.comp continuous_subtype_val
  have e : {u | ∃ k, P.lifted.D u = 4 * k} =
      {u | ‖P.lifted.D u‖ ≤ ((2 : ℕ) : ℝ) ^ (-(2 : ℕ) : ℤ)} := by
    ext u
    simp only [Set.mem_ofPred_eq, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
    rw [show (((2 : ℕ) : ℤ_[2]) ^ 2) = 4 by norm_num]
    rfl
  rw [e]
  exact isClosed_le h.norm continuous_const

/-- The endpoint in the radical calculation is exactly the endpoint
of the real integral of §2. -/
def W : ℂ := SimplexParameter.w (Real.pi / 5)
def φ : ℂ := W ^ 2 + 1

theorem golden : φ ^ 2 = φ + 1 := by
  have he : φ = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    rw [φ, W, ← Complex.ofReal_pow, SimplexParameter.w_start,
      Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel]
  rw [he, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num) / 4

/-- The arithmetic elements σ and τ, the path decomposition on the
filled cover and the action on the two sheets of the square root.
We use a field map on ℂ extending the action on the algebraic endpoints. -/
structure Covers where
  σ : G
  τ : G
  epsσ : P.eps σ = 1
  epsτ : P.eps τ = -1
  chiσ : P.chi σ = 5
  chiτ : P.chi τ = 1
  ℓ : P.cover
  t : P.cover
  fill : P.liftDelta σ * t * ℓ⁻¹ ∈
    closure (Subgroup.normalClosure ({P.liftZero} : Set P.cover) : Set P.cover)
  reflect : P.lifted.D t = -P.lifted.D ℓ + 15 * P.lifted.A ℓ
  z : ℂ
  act : ℂ →+* ℂ
  fixW : act W = W
  eighth : z ^ 4 = -1
  fifth : act z = z ^ 5
  winding : L → ZMod 2
  continuous : Continuous winding
  add : ∀ u v, winding (u * v) = winding u + winding v
  zero : winding P.xZero = 0
  meridian : ∀ j, winding (P.x j) = if j = .p3 ∨ j = .p27 then 1 else 0
  switch : ∀ v : ℂ, v ^ 2 = 1 - φ * W + W ^ 2 →
    act v = if winding ℓ = 0 then v else -v

variable (C : Covers P)
include C

theorem shift : ∃ u, P.affine.c C.σ = 2 + 4 * u := by
  rw [P.affine_c]
  exact HalfTurn.shift P.lifted P.liftZero (P.liftDelta C.σ) C.ℓ C.t
    P.liftZero_D (kernel_closed P) C.fill C.reflect C.act φ W C.z
    golden (by rw [φ, add_sub_cancel_right])
    (by rw [φ, map_add, map_pow, C.fixW, map_one]) C.fixW C.eighth C.fifth
    (P.fiber reduce continuous_reduce kernel_reduce C.winding C.continuous
      C.add C.zero C.meridian C.ℓ C.act _ C.switch)

/-- Same spanning proof in ℚ₂ and after any embedding into ℂ. -/
theorem spans {F : Type*} [Field F] [CharZero F] (ι : ℤ_[2] →+* F)
    (hi : Function.Injective ι) : FixedLine.Spanning P.affine ι := by
  refine FixedLine.row_spans P.affine C.σ C.τ ?_ ?_ ?_
    (PadicInt.toZModPow 3) (shift P C) ι hi
  · rw [P.affine_s, C.epsσ, C.chiσ]; norm_num
  · rw [P.affine_s, C.epsτ, C.chiτ]; norm_num
  · rw [P.affine_t, C.chiσ]; norm_num

theorem spans₂ : FixedLine.Spanning P.affine (PadicInt.Coe.ringHom (p := 2)) :=
  spans P C _ (fun _ _ h => Subtype.ext h)

end Dyadic
