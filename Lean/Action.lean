import FixedLine
import HalfTurn
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.ZMod

/-!
# From the meridians to the affine action (Section 3)

The geometric inputs give the loop coordinates of (3), the transformed
access paths and the action on the two winding numbers. For inertia we
only need the transformed meridian to lie in a conjugate of the closed
cyclic subgroup of the target meridian. The calculation of D on that
subgroup and extension from meridians to all loops are proved below.
-/

set_option autoImplicit false
namespace PathAction

/-- Labels and orders in the puncture table. The meridian at zero is separate. -/
inductive Puncture where
  | p0 | p3 | p5 | p10 | p12 | p15 | p18 | p20 | p25 | p27
  deriving DecidableEq

namespace Puncture

def index : Puncture → ℕ
  | p0 => 0 | p3 => 3 | p5 => 5 | p10 => 10 | p12 => 12
  | p15 => 15 | p18 => 18 | p20 => 20 | p25 => 25 | p27 => 27

def order : Puncture → ℤ
  | p0 | p10 | p20 => 2
  | p5 | p15 | p25 => -2
  | p12 | p18 => 1
  | p3 | p27 => -1

theorem odd_product (j : Puncture) :
    ((j.index : ℤ) * j.order) % 2 = 1 ↔ j = p3 ∨ j = p27 := by
  cases j <;> decide +kernel

end Puncture

/-- G acts on the full loop group L. For the paper R is the ring of
2-adic integers. The paths read from left to right, so the loop comparing
g(hα) with α is the product of g(δ_h) followed by δ_g. -/
structure Data (G L R : Type*) [Group G] [Group L] [CommRing R]
    [TopologicalSpace L] [TopologicalSpace R] where
  A : L → R
  B : L → R
  D : L → R
  contA : Continuous A
  contB : Continuous B
  contD : Continuous D
  A_mul : ∀ u v, A (u * v) = A u + A v
  B_mul : ∀ u v, B (u * v) = B u + B v
  concat : ∀ u v, D (u * v) = D u + D v + 30 * A u * B v
  x : Puncture → L
  xZero : L
  meridian_A : ∀ j, A (x j) = j.order
  meridian_B : ∀ j, B (x j) = 0
  meridian_D : ∀ j, D (x j) = -(j.index : R) * A (x j)
  zero_A : A xZero = 0
  zero_B : B xZero = 1
  zero_D : D xZero = 0
  dense : Dense (Subgroup.closure (insert xZero (Set.range x)) : Set L)
  eps : G →* R
  chi : G →* R
  kappa : G → R
  act : G → L →* L
  contAct : ∀ g, Continuous (act g)
  A_scale : ∀ g u, A (act g u) = eps g * chi g * A u
  B_scale : ∀ g u, B (act g u) = chi g * B u
  inertia : ∀ g j, ∃ (k : Puncture) (y p : L),
    act g (x j) = y * p * y⁻¹ ∧
    p ∈ closure (Subgroup.zpowers (x k) : Set L) ∧
    30 * B y = chi g * j.index - k.index - kappa g
  inertiaZero : ∀ g, ∃ y p : L, act g xZero = y * p * y⁻¹ ∧
    p ∈ closure (Subgroup.zpowers xZero : Set L) ∧ A y = 0
  delta : G → L
  delta_mul : ∀ g h, delta (g * h) = act g (delta h) * delta g
  delta_A : ∀ g, A (delta g) = 0

namespace Data
variable {G L R : Type*} [Group G] [Group L] [CommRing R]

private lemma additive_one {f : L → R} (hf : ∀ u v, f (u * v) = f u + f v) :
    f 1 = 0 := by
  have h := hf 1 1
  rw [one_mul] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

private lemma additive_inv {f : L → R} (hf : ∀ u v, f (u * v) = f u + f v)
    (u : L) : f u⁻¹ = -f u := by
  have h := hf u u⁻¹
  rw [mul_inv_cancel, additive_one hf] at h
  exact add_left_cancel (by rw [add_neg_cancel]; exact h.symm)

variable [TopologicalSpace L] [TopologicalSpace R] (P : Data G L R)

theorem D_one : P.D 1 = 0 := by
  have h := P.concat 1 1
  rw [one_mul, additive_one P.A_mul, mul_zero, zero_mul, add_zero] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

lemma A_conjugate (y p : L) : P.A (y * p * y⁻¹) = P.A p := by
  rw [P.A_mul, P.A_mul, additive_inv P.A_mul]
  ring

lemma D_conjugate (y p : L) :
    P.D (y * p * y⁻¹) = P.D p + 30 * (P.A y * P.B p - P.A p * P.B y) := by
  have h := P.concat y y⁻¹
  rw [mul_inv_cancel, P.D_one, additive_inv P.B_mul] at h
  rw [P.concat, P.concat, P.A_mul, additive_inv P.B_mul]
  linear_combination -h

/-- Evaluate the commutator by the cross term of (3). -/
lemma comm_D (u v : L) :
    P.D (FixedLine.comm u v) = 30 * (P.A u * P.B v - P.A v * P.B u) := by
  have h := P.concat v v⁻¹
  rw [mul_inv_cancel, P.D_one] at h
  unfold FixedLine.comm
  rw [P.concat, P.D_conjugate, P.A_conjugate]
  linear_combination -h

/-- Section 5 detects the double word on the commutator of the meridians
at p₁₂ and at zero. -/
theorem symbol : P.D (FixedLine.comm (P.x .p12) P.xZero) = 30 := by
  rw [P.comm_D, P.meridian_A, P.zero_B, P.zero_A]
  simp [Puncture.order]

/-- The constant function and the coordinates A,D are independent
after mapping to any field of characteristic zero. -/
theorem independent {K : Type*} [Field K] [CharZero K] (ι : R →+* K) (a b d : K)
    (h : ∀ u : L, a + b * ι (P.A u) + d * ι (P.D u) = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  have ha := h 1
  rw [additive_one P.A_mul, P.D_one, map_zero, mul_zero, mul_zero, add_zero, add_zero] at ha
  have hk : P.A (FixedLine.comm (P.x .p12) P.xZero) = 0 := by
    unfold FixedLine.comm
    rw [P.A_mul, P.A_conjugate, additive_inv P.A_mul, add_neg_cancel]
  have hd := h (FixedLine.comm (P.x .p12) P.xZero)
  rw [ha, hk, P.symbol, map_zero, map_ofNat, mul_zero, zero_add, zero_add] at hd
  have h30 : (30 : K) ≠ 0 := by exact_mod_cast (show (30 : ℕ) ≠ 0 by decide)
  have hd' := (mul_eq_zero.mp hd).resolve_right h30
  have hb := h (P.x .p12)
  rw [ha, hd', zero_mul, add_zero, zero_add, P.meridian_A] at hb
  simp [Puncture.order] at hb
  exact ⟨ha, hb, hd'⟩

/-- The subgroup of loops on the fourth-root cover. -/
def cover : Subgroup L where
  carrier := {u | ∃ k, P.A u = 4 * k}
  one_mem' := ⟨0, by rw [additive_one P.A_mul, mul_zero]⟩
  mul_mem' := by
    rintro u v ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, by rw [P.A_mul, hi, hj, mul_add]⟩
  inv_mem' := by
    rintro u ⟨i, hi⟩
    exact ⟨-i, by rw [additive_inv P.A_mul, hi, mul_neg]⟩

def lifted : HalfTurn.LiftedLoops P.cover R where
  A u := P.A u
  B u := P.B u
  D u := P.D u
  wind u := u.property
  concat u v := P.concat u v
  base := P.D_one

def liftZero : P.cover := ⟨P.xZero, 0, by rw [P.zero_A, mul_zero]⟩

def liftDelta (g : G) : P.cover := ⟨P.delta g, 0, by rw [P.delta_A, mul_zero]⟩

theorem liftZero_D : P.lifted.D P.liftZero = 0 := P.zero_D

/-- A continuous additive character vanishing on the meridians is zero. -/
private theorem dense_zero {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    (f : L → S) (hc : Continuous f) (hf : ∀ u v, f (u * v) = f u + f v)
    (h₀ : f P.xZero = 0) (hm : ∀ j, f (P.x j) = 0) (u : L) : f u = 0 := by
  let H : Subgroup L :=
    { carrier := {v | f v = 0}
      one_mem' := additive_one hf
      mul_mem' := by
        intro x y hx hy
        show f (x * y) = 0
        rw [hf, show f x = 0 from hx, show f y = 0 from hy, zero_add]
      inv_mem' := by
        intro x hx
        show f x⁻¹ = 0
        rw [additive_inv hf, show f x = 0 from hx, neg_zero] }
  have hs : Subgroup.closure (insert P.xZero (Set.range P.x)) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    rintro v (rfl | ⟨j, rfl⟩)
    · exact h₀
    · exact hm j
  have hclosed : IsClosed (H : Set L) := isClosed_eq hc continuous_const
  exact closure_minimal (SetLike.coe_subset_coe.mpr hs) hclosed (P.dense u)

/-- Winding modulo two around the two zeros of S equals the parity of D. -/
theorem parity (red : R →+* ZMod 2) (hred : Continuous red)
    (F : L → ZMod 2) (hc : Continuous F) (hf : ∀ u v, F (u * v) = F u + F v)
    (hzero : F P.xZero = 0)
    (hm : ∀ j, F (P.x j) = if j = .p3 ∨ j = .p27 then 1 else 0)
    (u : L) : red (P.D u) = F u := by
  apply sub_eq_zero.mp
  refine P.dense_zero (fun v => red (P.D v) - F v) ((hred.comp P.contD).sub hc) ?_ ?_ ?_ u
  · intro a b
    rw [P.concat, hf, map_add, map_add, map_mul, map_mul, map_ofNat]
    rw [show (30 : ZMod 2) = 0 by decide +kernel]
    ring
  · rw [P.zero_D, map_zero, hzero, sub_self]
  · intro j
    rw [P.meridian_D, P.meridian_A, hm, map_mul, map_neg, map_natCast, map_intCast]
    cases j <;> decide +kernel

/-- Convert the action on the fiber to the parity witness used by the half-turn. -/
theorem fiber {K : Type*} [Field K] (red : R →+* ZMod 2) (hred : Continuous red)
    (hker : ∀ x, red x = 0 → ∃ n, x = 2 * n)
    (F : L → ZMod 2) (hc : Continuous F) (hf : ∀ u v, F (u * v) = F u + F v)
    (hzero : F P.xZero = 0)
    (hm : ∀ j, F (P.x j) = if j = .p3 ∨ j = .p27 then 1 else 0)
    (ℓ : P.cover) (σ : K →+* K) (S : K)
    (hswitch : ∀ v : K, v ^ 2 = S → σ v = if F ℓ = 0 then v else -v) :
    ∀ v : K, v ^ 2 = S → ∃ n : R,
      (P.lifted.D ℓ = 2 * n ∧ σ v = v) ∨ (P.lifted.D ℓ = 2 * n + 1 ∧ σ v = -v) := by
  intro v hv
  have hp : red (P.lifted.D ℓ) = F ℓ := P.parity red hred F hc hf hzero hm ℓ
  have hs := hswitch v hv
  by_cases h : F ℓ = 0
  · obtain ⟨n, hn⟩ := hker _ (hp.trans h)
    exact ⟨n, Or.inl ⟨hn, by simpa [h] using hs⟩⟩
  · have h₁ : F ℓ = 1 :=
      (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide +kernel) _ h
    have hz : red (P.lifted.D ℓ - 1) = 0 := by rw [map_sub, map_one, hp, h₁, sub_self]
    obtain ⟨n, hn⟩ := hker _ hz
    exact ⟨n, Or.inr ⟨sub_eq_iff_eq_add.mp hn, by simpa [h] using hs⟩⟩

variable [IsTopologicalRing R] [T2Space R]

/-- On either axis of the winding coordinates the cross term vanishes.
A linear identity for D on a meridian then holds on its whole inertia group. -/
private lemma inertia_line (x p : L) (k : R) (F : L → R)
    (hF : ∀ u v, F (u * v) = F u + F v) (hc : Continuous F)
    (cross : ∀ u v, F u = 0 → F v = 0 → P.A u * P.B v = 0)
    (hx : F x = 0) (hd : P.D x = k * P.A x)
    (hp : p ∈ closure (Subgroup.zpowers x : Set L)) :
    F p = 0 ∧ P.D p = k * P.A p := by
  let H : Subgroup L :=
    { carrier := {u | F u = 0 ∧ P.D u = k * P.A u}
      one_mem' := ⟨additive_one hF, by rw [P.D_one, additive_one P.A_mul, mul_zero]⟩
      mul_mem' := by
        rintro u v ⟨hu, du⟩ ⟨hv, dv⟩
        refine ⟨by rw [hF, hu, hv, zero_add], ?_⟩
        rw [P.concat, du, dv, mul_assoc (30 : R), cross u v hu hv, mul_zero,
          add_zero, P.A_mul, mul_add]
      inv_mem' := by
        rintro u ⟨hu, du⟩
        have hi : F u⁻¹ = 0 := by rw [additive_inv hF, hu, neg_zero]
        refine ⟨hi, ?_⟩
        have h := P.concat u u⁻¹
        rw [mul_inv_cancel, P.D_one, du, mul_assoc (30 : R), cross u u⁻¹ hu hi,
          mul_zero, add_zero] at h
        rw [additive_inv P.A_mul, mul_neg]
        exact add_left_cancel (by rw [add_neg_cancel]; exact h.symm) }
  have hsub : Subgroup.zpowers x ≤ H := Subgroup.zpowers_le.mpr ⟨hx, hd⟩
  have hclosed : IsClosed (H : Set L) :=
    (isClosed_eq hc continuous_const).inter
      (isClosed_eq P.contD (continuous_const.mul P.contA))
  exact closure_minimal (SetLike.coe_subset_coe.mpr hsub) hclosed hp

theorem transformed_meridian (g : G) (j : Puncture) :
    P.D (P.act g (P.x j)) = P.eps g * P.chi g ^ 2 * P.D (P.x j) +
      P.eps g * P.chi g * P.kappa g * P.A (P.x j) := by
  obtain ⟨k, y, p, hy, hp, hB⟩ := P.inertia g j
  obtain ⟨hb, hd⟩ := P.inertia_line (P.x k) p _ P.B P.B_mul P.contB
    (fun _ _ _ hv => by rw [hv, mul_zero]) (P.meridian_B k) (P.meridian_D k) hp
  have ha := P.A_scale g (P.x j)
  rw [hy, P.A_conjugate] at ha
  rw [hy, P.D_conjugate, hd, hb, ha, P.meridian_D]
  linear_combination -(P.eps g * P.chi g * P.A (P.x j)) * hB

theorem transformed_zero (g : G) : P.D (P.act g P.xZero) = 0 := by
  obtain ⟨y, p, hy, hp, hA⟩ := P.inertiaZero g
  obtain ⟨ha, hd⟩ := P.inertia_line P.xZero p 0 P.A P.A_mul P.contA
    (fun _ _ hu _ => by rw [hu, zero_mul]) P.zero_A (by rw [P.zero_D, zero_mul]) hp
  rw [hy, P.D_conjugate, hd, ha, hA]
  ring

/-- The difference from the desired loop formula is an additive character. -/
def error (g : G) (u : L) : R :=
  P.D (P.act g u) - (P.eps g * P.chi g ^ 2 * P.D u + P.eps g * P.chi g * P.kappa g * P.A u)

omit [IsTopologicalRing R] [T2Space R] in
lemma error_mul (g : G) (u v : L) : P.error g (u * v) = P.error g u + P.error g v := by
  unfold error
  rw [map_mul, P.concat, P.concat, P.A_mul, P.A_scale, P.B_scale]
  ring

/-- All loops satisfy the formula because the meridians generate densely. -/
theorem loop_action (g : G) (u : L) :
    P.D (P.act g u) = P.eps g * P.chi g ^ 2 * P.D u +
      P.eps g * P.chi g * P.kappa g * P.A u := by
  have hc : Continuous (P.error g) := (P.contD.comp (P.contAct g)).sub
    ((continuous_const.mul P.contD).add (continuous_const.mul P.contA))
  have hzero : P.error g P.xZero = 0 := by
    unfold error
    rw [P.transformed_zero, P.zero_D, P.zero_A]
    ring
  exact sub_eq_zero.mp (P.dense_zero (P.error g) hc (P.error_mul g) hzero
    (fun j => sub_eq_zero.mpr (P.transformed_meridian g j)) u)

/-- The path formula displays the extra multiple of A before quotienting. -/
theorem path_action (g : G) (u : L) :
    P.D (P.act g u * P.delta g) =
      P.D (P.delta g) + P.eps g * P.chi g ^ 2 * P.D u +
        (P.eps g * P.chi g * P.kappa g + 30 * (P.eps g * P.chi g) * P.B (P.delta g)) * P.A u := by
  rw [P.concat, P.loop_action, P.A_scale]
  ring

theorem cocycle (g h : G) :
    P.D (P.delta (g * h)) =
      P.D (P.delta g) + P.eps g * P.chi g ^ 2 * P.D (P.delta h) := by
  rw [P.delta_mul, P.path_action, P.delta_A, mul_zero, add_zero]

/-- Equation (5) with the additional Tate coordinate. -/
def affine : FixedLine.AffineData G R where
  s := P.eps * P.chi ^ 2
  t := P.chi ^ 2
  c g := P.D (P.delta g)
  cocycle g h := by
    simpa only [MonoidHom.mul_apply, MonoidHom.pow_apply] using P.cocycle g h

theorem affine_s (g : G) : P.affine.s g = P.eps g * P.chi g ^ 2 := by
  simp only [affine, MonoidHom.mul_apply, MonoidHom.pow_apply]

theorem affine_t (g : G) : P.affine.t g = P.chi g ^ 2 := by
  simp only [affine, MonoidHom.pow_apply]

theorem affine_c (g : G) : P.affine.c g = P.lifted.D (P.liftDelta g) := rfl

end Data
end PathAction
