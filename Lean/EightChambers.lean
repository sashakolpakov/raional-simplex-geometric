module

public import EightChambers.AlgebraicLine
public import EightChambers.Faces
public import EightChambers.Jacobian
public import EightChambers.Parameter
public import EightChambers.Quotient
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation

/-!
# Eight chambers and a hyperbolic tetrahedron

The geometric construction of the pair and the evaluation of its periods
are supplied as explicit data. The comparison step is a theorem from the
imported OpenAI library, with no comparison hypothesis in the statement.
-/

public section

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate

namespace EightChambers

/-- Conjugacy of the two embeddings is automatic over an algebraic field. -/
theorem conjugate_embeddings {k : Type} [Field k] [Algebra ℚ k]
    [Algebra.IsAlgebraic ℚ k] (s t : k →+* ℂ) :
    ∃ σ : GalC, σ.toRingHom.comp s = t := by
  let f : k →ₐ[ℚ] ℂ := s.toRatAlgHom
  let e : k ≃ₐ[ℚ] f.fieldRange := AlgEquiv.ofInjectiveField f
  let : Algebra.IsAlgebraic ℚ f.fieldRange := e.isAlgebraic
  obtain ⟨u, hu⟩ := Fields.exists_extend (t.toRatAlgHom.comp e.symm.toAlgHom)
    (Or.inl (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  refine ⟨u.toRingEquiv, RingHom.ext fun x => ?_⟩
  have h := hu (e x)
  change u (e x : ℂ) = t (e.symm (e x)) at h
  rw [AlgEquiv.symm_apply_apply] at h
  exact h

/-- The implication from the two geometric period computations in
degree three to irrationality of the spherical volume fraction. -/
theorem irrational_volume_fraction
    {k : Type} [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    {X : Cell (SchFT k)} {s t : k →+* ℂ}
    (r : X.Frames s 3 (Fin 8)) (r' : X.Frames t 3 (Fin 8))
    (hd : r.d = r'.d) (j : Fin 8)
    (D : VolumeData (fun i => r.period⁻¹ i j) (fun i => r'.period⁻¹ i j)) :
    Irrational (sphericalVolume / (2 * Real.pi ^ 2)) := by
  by_contra h
  obtain ⟨σ, he⟩ := conjugate_embeddings s t
  exact D.obstruction (rational_period_multiples r r' .qbar_of_alg he hd j _ (D.source h))

open Matrix

/-- The extra geometric datum in Section 5 is that the vertex class
whose chamber evaluations are `corner` has algebraic de Rham coordinates. -/
theorem transcendental_volume_fraction
    {k : Type} [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    {X : Cell (SchFT k)} {s t : k →+* ℂ}
    (r : X.Frames s 3 (Fin 8)) (r' : X.Frames t 3 (Fin 8))
    (hd : r.d = r'.d) (j : Fin 8)
    (D : VolumeData (fun i => r.period⁻¹ i j) (fun i => r'.period⁻¹ i j))
    (hw : ∀ a, (r.period.val *ᵥ (fun b => (corner b : ℂ))) a ∈ qbar) :
    Transcendental ℚ (sphericalVolume / (2 * Real.pi ^ 2)) := by
  intro h
  obtain ⟨v, hv⟩ := D.column
  have hw0 : corner ≠ 0 := by
    intro h0
    have : (1 : ℚ) = 0 := congrFun h0 0
    exact one_ne_zero this
  have hc := projectiveIntegral_transcendental CurvePeriods.Approx.PiTranscendental.assembled
  apply parameter_irrational (irrational_volume_fraction r r' hd j D)
  exact algebraic_period_parameter r .qbar_of_alg j projectiveIntegral parameter
    v corner hc hw0 hv hw (parameter_algebraic h)

end EightChambers
