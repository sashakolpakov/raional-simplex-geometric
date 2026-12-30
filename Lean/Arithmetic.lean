module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Assembly
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# The fixed line implication for the three periods

We derive the implication used in §4 from the fixed part of OpenAI's
Theorem D. We work in a geometric ambient system, so the comparison
identities can be supplied on lifts of the three de Rham classes and the
row. There is no need to postulate rigidity for a new abstract quotient.
-/

public section
set_option autoImplicit false

open Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MumfordTate.D

namespace Periods

attribute [local instance] Deep.AbsoluteComparison.assembled G.ModelReady.assembled

theorem rigidity : D.TheoremD :=
  D.TheoremD.assemblyStep D.Claim.assembled

variable {n : Type} [DecidableEq n] [Fintype n] {K : IntermediateField ℚ ℂ}
  [NumberField K]

/-- Evaluation on a cycle. The comparison matrix on the dual is the
transpose of the integration matrix. -/
noncomputable def eval (X : Sys K n) (f w : n → ℂ) : ℂ :=
  f ⬝ᵥ (X.dual.P.val *ᵥ w)

/-- The rational kernel is stable after extension of scalars. The
linear functional in this application is evaluation itself. -/
theorem translate (X : Sys K n) (hX : Geometric Deep.comparisonPP K X)
    (f : n → ℂ) (hf : ∀ i, f i ∈ K) (v : n → ℚ) (σ : GK K)
    (hz : eval X f (ofRat v) = 0) :
    eval X f ((X.dual.rho ⟨2, Nat.prime_two⟩ σ).val *ᵥ ofRat v) = 0 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hD : ThmD X.dual := rigidity K X.dual (.dual hX)
  have hs := (hD.fixed f hf).2 p (X.dual.rho p σ)
    (subset_zClosure (Set.mem_range_self σ))
  have hm := hs (ofRat v) (Submodule.subset_span ⟨v, hz, rfl⟩)
  let L : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := eval X f
      map_add' := by intros; simp only [eval, mulVec_add, dotProduct_add]
      map_smul' := by intros; simp only [eval, mulVec_smul, dotProduct_smul, RingHom.id_apply] }
  have he : Submodule.span ℂ (ofRat '' {w : n → ℚ |
      f ⬝ᵥ (X.dual.P.val *ᵥ ofRat w) = 0}) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  exact he hm

variable {Γ R : Type*} [Group Γ] [CommRing R]

/-- Geometric comparison data for §5. For each field of coefficients one
can enlarge the field of definition. The three entries below are the row
(1,x,y) times the block matrix of (2) with its additional Tate period.
The arithmetic action is read after embedding its scalar field in ℂ. -/
structure Presentation (c t : Γ → R) (J T : ℂ) (a b d : ℂ) where
  field : IntermediateField ℚ ℂ
  [number : NumberField field]
  mem_a : a ∈ field
  mem_b : b ∈ field
  mem_d : d ∈ field
  idx : Type
  [dec : DecidableEq idx]
  [fin : Fintype idx]
  X : Sys field idx
  geometric : Geometric Deep.comparisonPP field X
  v : idx → ℚ
  forms : Fin 3 → idx → ℂ
  defined : ∀ j i, forms j i ∈ field
  initial : (fun i => eval X (forms i) (ofRat v)) = ![1, J, T]
  ι : R →+* ℂ
  injective : Function.Injective ι
  H : Subgroup Γ
  finite : H.index ≠ 0
  orbit : ∀ g ∈ H, ∃ σ : GK field,
    (fun i => eval X (forms i)
      ((X.dual.rho ⟨2, Nat.prime_two⟩ σ).val *ᵥ ofRat v)) =
    ![1, J + ι (c g) * (T / 30), ι (t g) * T]

def Compatible (c t : Γ → R) (J T : ℂ) : Prop :=
  ∀ a b d : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ b → IsAlgebraic ℚ d →
    Nonempty (Presentation c t J T a b d)

/-- The paper's fixed line test in exactly the instance used here.
The annihilator condition is expressed after extension to ℂ. -/
theorem fixedLine {c t : Γ → R} {J T : ℂ} (hT : T ≠ 0)
    (model : Compatible c t J T)
    (spans : ∀ ι : R →+* ℂ, Function.Injective ι →
      ∀ H : Subgroup Γ, H.index ≠ 0 → ∀ a b d : ℂ,
        (∀ g ∈ H, a + b * ι (c g) + d * ι (t g) = 0) →
        a = 0 ∧ b = 0 ∧ d = 0)
    (a b d : ℂ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hd : IsAlgebraic ℚ d) (hz : a + b * J + d * T = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨M⟩ := model a b d ha hb hd
  let _ := M.dec
  let _ := M.fin
  let _ := M.number
  let f := a • M.forms 0 + b • M.forms 1 + d • M.forms 2
  have hf : ∀ i, f i ∈ M.field := by
    intro i
    exact M.field.add_mem (M.field.add_mem (M.field.mul_mem M.mem_a (M.defined 0 i))
      (M.field.mul_mem M.mem_b (M.defined 1 i))) (M.field.mul_mem M.mem_d (M.defined 2 i))
  have val (w : M.idx → ℂ) (u v : ℂ)
      (e : (fun i => eval M.X (M.forms i) w) = ![1, u, v]) :
      eval M.X f w = a + b * u + d * v := by
    have h0 : eval M.X (M.forms 0) w = 1 := congrFun e 0
    have h1 : eval M.X (M.forms 1) w = u := congrFun e 1
    have h2 : eval M.X (M.forms 2) w = v := congrFun e 2
    unfold eval at *
    simp only [f, add_dotProduct, smul_dotProduct, smul_eq_mul, h0, h1, h2, mul_one]
  have he := (val _ _ _ M.initial).trans hz
  have h := spans M.ι M.injective M.H M.finite (a + b * J) (b * (T / 30)) (d * T) (by
    intro g hg
    obtain ⟨σ, hσ⟩ := M.orbit g hg
    have h := translate M.X M.geometric f hf M.v σ he
    rw [val _ _ _ hσ] at h
    linear_combination h)
  have hb0 := (mul_eq_zero.mp h.2.1).resolve_right (div_ne_zero hT (by norm_num))
  have hd0 := (mul_eq_zero.mp h.2.2).resolve_right hT
  exact ⟨by simpa [hb0] using h.1, hb0, hd0⟩

end Periods
