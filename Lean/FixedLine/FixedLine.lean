import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The commutator and the fixed line test

The geometric and Galois inputs are explicit hypotheses, as is the
implication from Corollary 7.2. The proof below checks the affine arithmetic,
the spanning condition over every finite-index subgroup and the inference
about the volume fraction. In the application R = ℤ₂, K = ℚ₂ and L = ℂ.
-/

set_option autoImplicit false

namespace FixedLine

variable {G R K L : Type*} [Group G] [CommRing R] [Field K] [CharZero K]
  [Field L] [CharZero L]

def comm (σ τ : G) : G := σ * τ * σ⁻¹ * τ⁻¹

theorem scale_comm (s : G →* R) (σ τ : G) : s (comm σ τ) = 1 := by
  unfold comm
  rw [map_mul, map_mul, map_mul]
  calc
    _ = s σ * s σ⁻¹ * (s τ * s τ⁻¹) := by ring
    _ = 1 := by simp only [← map_mul, mul_inv_cancel, map_one, mul_one]

/-- Both scales are multiplicative. The second coordinate of a row transforms
by d ↦ c(g) + s(g)d. The Tate coordinate transforms by t(g). -/
structure AffineData (G R : Type*) [Group G] [CommRing R] where
  s : G →* R
  t : G →* R
  c : G → R
  cocycle : ∀ g h, c (g * h) = c g + s g * c h

variable (D : AffineData G R) (σ τ : G)

theorem comm_shift (hs : D.s σ = 25) (ht : D.s τ = -1) :
    D.c (comm σ τ) = 2 * D.c σ + 24 * D.c τ := by
  have he : comm σ τ * (τ * σ) = σ * τ := by simp [comm, mul_assoc]
  have h := D.cocycle (comm σ τ) (τ * σ)
  rw [he, scale_comm, one_mul, D.cocycle, D.cocycle τ, hs, ht] at h
  rw [eq_sub_of_add_eq h.symm]
  ring

/-- The congruence c(σ) ≡ 2 mod 4 implies the commutator translates by
4 mod 8 regardless of c(τ). -/
theorem comm_mod_eight (hs : D.s σ = 25) (ht : D.s τ = -1)
    (red : R →+* ZMod 8) (hc : ∃ u : R, D.c σ = 2 + 4 * u) :
    red (D.c (comm σ τ)) = 4 := by
  obtain ⟨u, hu⟩ := hc
  rw [comm_shift D σ τ hs ht, hu]
  have he : 2 * (2 + 4 * u) + 24 * D.c τ = 4 + 8 * (u + 3 * D.c τ) := by ring
  rw [he, map_add, map_mul, map_ofNat, map_ofNat]
  rw [show (8 : ZMod 8) = 0 by decide +kernel, zero_mul, add_zero]

theorem shift_pow (δ : G) (h : D.s δ = 1) (n : ℕ) :
    D.c (δ ^ n) = (n : R) * D.c δ := by
  induction n with
  | zero =>
    have e := D.cocycle 1 1
    rw [one_mul, map_one, one_mul] at e
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact add_left_cancel (by rw [add_zero]; exact e.symm)
  | succ n ih =>
    rw [pow_succ, D.cocycle, ih, map_pow, h, one_pow, Nat.cast_succ]
    ring

/-- The annihilator of the orbit of (1,0,1) is zero after passage to
any finite-index subgroup. -/
def Spanning (ι : R →+* K) : Prop :=
  ∀ H : Subgroup G, H.index ≠ 0 → ∀ a b d : K,
    (∀ g ∈ H, a + b * ι (D.c g) + d * ι (D.t g) = 0) →
    a = 0 ∧ b = 0 ∧ d = 0

theorem row_spans (hs : D.s σ = 25) (ht : D.s τ = -1) (htate : D.t σ = 25)
    (red : R →+* ZMod 8) (hc : ∃ u : R, D.c σ = 2 + 4 * u)
    (ι : R →+* K) (hi : Function.Injective ι) :
    Spanning D ι := by
  have hshift : ι (D.c (comm σ τ)) ≠ 0 := by
    intro h
    have e := comm_mod_eight D σ τ hs ht red hc
    rw [hi (h.trans (map_zero ι).symm), map_zero] at e
    exact absurd e (by decide +kernel)
  intro H hH a b d h
  obtain ⟨n, hn, _, hδ⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hH (comm σ τ)
  obtain ⟨k, hk, _, hσ⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hH σ
  have e₀ := h _ H.one_mem
  have hc₀ := shift_pow D (comm σ τ) (scale_comm _ _ _) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at hc₀
  rw [hc₀, map_zero, mul_zero, add_zero, map_one, map_one, mul_one] at e₀
  have e₁ := h _ hδ
  rw [shift_pow D _ (scale_comm _ _ _), map_mul, map_natCast,
    map_pow, scale_comm, one_pow, map_one, mul_one] at e₁
  have hb : b = 0 := by
    rw [add_right_comm, e₀, zero_add] at e₁
    have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact (mul_eq_zero.mp e₁).resolve_right (mul_ne_zero hn' hshift)
  have e₂ := h _ hσ
  rw [hb, zero_mul, add_zero, map_pow, htate, map_pow, map_ofNat] at e₂
  have hd : d = 0 := by
    have hp : (25 : K)^k ≠ 1 := by
      have hp' : (25 : ℕ)^k ≠ 1 := (one_lt_pow₀ (by decide : (1 : ℕ) < 25) hk.ne').ne'
      exact_mod_cast hp'
    have he : d * ((25 : K)^k - 1) = 0 := by
      rw [mul_sub, mul_one, sub_eq_zero]
      exact add_left_cancel (e₂.trans e₀.symm)
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hp)
  rw [hd, add_zero] at e₀
  exact ⟨e₀, hb, hd⟩

/-- The specialized implication of OpenAI's fixed line test. -/
def FixedLineTest (ι : R →+* K) (J T : L) : Prop :=
  Spanning D ι → ∀ a b d : L, IsAlgebraic ℚ a → IsAlgebraic ℚ b →
    IsAlgebraic ℚ d → a + b * J + d * T = 0 → a = 0 ∧ b = 0 ∧ d = 0

/-- For P = π² the two period entries after 1 are J = -8V and T = -4P. -/
theorem volume_fraction (hs : D.s σ = 25) (ht : D.s τ = -1) (htate : D.t σ = 25)
    (red : R →+* ZMod 8) (hc : ∃ u : R, D.c σ = 2 + 4 * u)
    (ι : R →+* K) (hi : Function.Injective ι) (V P : L) (hP : P ≠ 0)
    (test : FixedLineTest D ι (-8 * V) (-4 * P)) :
    Transcendental ℚ (V / (2 * P)) := by
  intro h
  have hfour : IsAlgebraic ℚ (4 : L) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := L) 4)
  have he : (0 : L) + 1 * (-8 * V) + (-(4 * (V / (2 * P)))) * (-4 * P) = 0 := by
    field_simp
    ring
  have result := test (row_spans D σ τ hs ht htate red hc ι hi)
    _ _ _ isAlgebraic_zero isAlgebraic_one (hfour.mul h).neg he
  exact one_ne_zero result.2.1

end FixedLine

#print axioms FixedLine.comm_mod_eight
#print axioms FixedLine.row_spans
#print axioms FixedLine.volume_fraction
