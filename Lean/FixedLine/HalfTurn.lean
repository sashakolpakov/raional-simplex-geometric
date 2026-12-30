import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Closure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The half-turn calculation in Section 4

The inputs come from the two covers in the paper. We work with the
group of lifted loops before filling (0,1). The path decomposition
after filling is recorded using the closed normal closure of the meridian. The
square-root cover identifies the parity of D with the action on
the two points of its fiber at 1. No comparison theorem is needed here.
-/

set_option autoImplicit false
namespace HalfTurn

variable {K R G : Type*} [Field K] [CommRing R] [Group G]

/-- An eighth root of unity gives a square root of 2, and the fifth
power action negates it. -/
theorem radical (σ : K →+* K) (z : K) (hz : z ^ 4 = -1) (hs : σ z = z ^ 5) :
    (z - z ^ 3) ^ 2 = 2 ∧ σ (z - z ^ 3) = -(z - z ^ 3) := by
  constructor
  · linear_combination (z ^ 2 - 2) * hz
  · have h : z ^ 5 = -z := by linear_combination z * hz
    rw [map_sub, map_pow, hs, h]
    ring

variable [NeZero (2 : K)]

/-- At u = 1, the square root of S is nonzero and changes sign. -/
theorem endpoint (σ : K →+* K) (φ W q : K)
    (hp : φ ^ 2 = φ + 1) (hw : W ^ 2 = φ - 1)
    (sp : σ φ = φ) (sw : σ W = W) (hq : q ^ 2 = 2) (sq : σ q = -q) :
    ∃ v : K, v ^ 2 = 1 - φ * W + W ^ 2 ∧ σ v ≠ v := by
  have hn : q ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hq
    exact two_ne_zero hq.symm
  have hdiff : φ - W ≠ 0 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination (φ + W) * h - hp + hw
    exact two_ne_zero h2
  refine ⟨(φ - W) / q, ?_, ?_⟩
  · rw [div_pow, hq]
    apply (div_eq_iff two_ne_zero).2
    linear_combination hp - hw
  · rw [map_div₀, map_sub, sp, sw, sq, div_neg]
    intro h
    have hzero : 2 * ((φ - W) / q) = 0 := by linear_combination -h
    exact mul_ne_zero two_ne_zero (div_ne_zero hdiff hn) hzero

/-- On y⁴ = r, A is divisible by 4. Equation (3) then makes D additive
modulo 4. We keep witnesses for divisibility in the coefficient ring. -/
structure LiftedLoops (G R : Type*) [Group G] [CommRing R] where
  A : G → R
  B : G → R
  D : G → R
  wind : ∀ a, ∃ k, A a = 4 * k
  concat : ∀ a b, D (a * b) = D a + D b + 30 * A a * B b
  base : D 1 = 0

variable (P : LiftedLoops G R)

lemma mod_four (a b : G) : ∃ k : R, P.D (a * b) = P.D a + P.D b + 4 * k := by
  obtain ⟨u, hu⟩ := P.wind a
  refine ⟨30 * u * P.B b, ?_⟩
  rw [P.concat, hu]
  ring

def kernel : Subgroup G where
  carrier := {a | ∃ k, P.D a = 4 * k}
  one_mem' := ⟨0, by rw [P.base, mul_zero]⟩
  mul_mem' := by
    rintro a b ⟨j, hj⟩ ⟨k, hk⟩
    obtain ⟨t, ht⟩ := mod_four P a b
    exact ⟨j + k + t, by rw [ht, hj, hk]; ring⟩
  inv_mem' := by
    rintro a ⟨j, hj⟩
    obtain ⟨t, ht⟩ := mod_four P a a⁻¹
    rw [mul_inv_cancel, P.base, hj] at ht
    exact ⟨-j - t, by linear_combination -ht⟩

theorem normal_kernel : (kernel P).Normal := by
  constructor
  rintro a ⟨j, hj⟩ b
  obtain ⟨x, hx⟩ := mod_four P b a
  obtain ⟨y, hy⟩ := mod_four P (b * a) b⁻¹
  obtain ⟨z, hz⟩ := mod_four P b b⁻¹
  rw [mul_inv_cancel, P.base] at hz
  exact ⟨x + y + j - z, by linear_combination hx + hy + hj - hz⟩

variable [TopologicalSpace G]

/-- Filling the meridian m kills its closed normal closure. The loop δ is
equal there to ℓ times the inverse of the transported reflection t. -/
theorem doubling (m δ ℓ t : G) (hm : P.D m = 0)
    (hclosed : IsClosed {a | ∃ k, P.D a = 4 * k})
    (hfill : δ * t * ℓ⁻¹ ∈ closure (Subgroup.normalClosure ({m} : Set G) : Set G))
    (hreflect : P.D t = -P.D ℓ + 15 * P.A ℓ) :
    ∃ k : R, P.D δ = 2 * P.D ℓ + 4 * k := by
  let _ := normal_kernel P
  have hsub : Subgroup.normalClosure ({m} : Set G) ≤ kernel P := by
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr ⟨0, by rw [hm, mul_zero]⟩
  have hk : IsClosed (kernel P : Set G) := hclosed
  obtain ⟨j, hj⟩ := closure_minimal (SetLike.coe_subset_coe.mpr hsub) hk hfill
  obtain ⟨a, ha⟩ := P.wind ℓ
  obtain ⟨x, hx⟩ := mod_four P δ t
  obtain ⟨y, hy⟩ := mod_four P (δ * t) ℓ⁻¹
  obtain ⟨z, hz⟩ := mod_four P ℓ ℓ⁻¹
  rw [mul_inv_cancel, P.base] at hz
  refine ⟨j - 15 * a - x - y + z, ?_⟩
  linear_combination hj - hy - hx - hreflect - 15 * ha + hz

/-- The last hypothesis says that the sign on the fiber of √S is
the parity character of D evaluated on the loop ℓ. -/
theorem shift (m δ ℓ t : G) (hm : P.D m = 0)
    (hclosed : IsClosed {a | ∃ k, P.D a = 4 * k})
    (hfill : δ * t * ℓ⁻¹ ∈ closure (Subgroup.normalClosure ({m} : Set G) : Set G))
    (hreflect : P.D t = -P.D ℓ + 15 * P.A ℓ)
    (σ : K →+* K) (φ W z : K)
    (hp : φ ^ 2 = φ + 1) (hw : W ^ 2 = φ - 1)
    (sp : σ φ = φ) (sw : σ W = W) (hz : z ^ 4 = -1) (sz : σ z = z ^ 5)
    (fiber : ∀ v : K, v ^ 2 = 1 - φ * W + W ^ 2 →
      ∃ n : R, (P.D ℓ = 2 * n ∧ σ v = v) ∨ (P.D ℓ = 2 * n + 1 ∧ σ v = -v)) :
    ∃ u : R, P.D δ = 2 + 4 * u := by
  obtain ⟨hq, sq⟩ := radical σ z hz sz
  obtain ⟨v, hv, hne⟩ := endpoint σ φ W _ hp hw sp sw hq sq
  obtain ⟨n, hp'⟩ := fiber v hv
  obtain ⟨k, hk⟩ := doubling P m δ ℓ t hm hclosed hfill hreflect
  rcases hp' with h | h
  · exact (hne h.2).elim
  · exact ⟨n + k, by rw [hk, h.1]; ring⟩

end HalfTurn

#print axioms HalfTurn.shift
