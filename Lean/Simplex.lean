import Arithmetic
import Cone
import Conclusion
import Dyadic
import Parameter
import Schlafli

/-!
# A geometric approach to the Rational Simplex Problem

The concrete normals, spherical volume, radial parameter and diameter
integral are defined in Lean. The remaining inputs in the final two
theorems are Schläfli's differential formula, the geometric data of
the covers and paths, and the compatible period presentation in §5.
-/

set_option autoImplicit false
noncomputable section

open Real Set Matrix SimplexGeometry SimplexParameter
namespace RationalSimplex

/-- Spherical volume along the one-angle deformation. -/
def V (x : ℝ) : ℝ := sphereVolume (normals (cos x))

/-- Length of edge 23 from the inverse Gram matrix of face normals. -/
def length23 (x : ℝ) : ℝ :=
  let M := (G (cos x))⁻¹
  arccos (M 2 3 / √(M 2 2 * M 3 3))

/-- The differential formula in §1 is the only derivative of a volume
taken as input. The parameter x is π minus the last dihedral angle. -/
def Schlafli : Prop :=
  ∀ x ∈ Ico (π / 5) (π / 2), HasDerivAt V (-(length23 x) / 2) x

/-- The oriented diameter representative of the period in (1).
Identifying this with the semicircle in the geometric presentation
is one of the written analytic steps. -/
def J : ℝ := ∫ t in w (π / 5)..-(w (π / 5)), SimplexAnalysis.integrand (π / 5) t

theorem period_eq (hs : Schlafli) : J = -8 * sphereVolume (normals a₀) := by
  refine SimplexAnalysis.period_eq _ _ {
    w := w
    param := param
    w_end := w_end
    w_diff := w_diff
    w_cont := w_cont
    deformation := rfl
    vol := V
    start := rfl
    collapse := by rw [V, Real.cos_pi_div_two, sphereVolume_zero]
    vol_cont := (sphereVolume_continuous.comp Real.continuous_cos).continuousOn
    schlafli := ?_ }
  intro x hx
  obtain ⟨ha, hb⟩ := parameter_bounds hx.1 hx.2
  have he : length23 x = SimplexAnalysis.edge x := congrArg arccos (edge_cos ha hb)
  rw [← he]
  exact hs x hx

variable {Γ L : Type*} [Group Γ] [Group L] [TopologicalSpace L]
  (P : PathAction.Data Γ L ℤ_[2]) (C : Dyadic.Covers P)

include C

/-- The paper's two conclusions for the concrete cone. The proof uses
the same loop coordinates both for the monodromy calculation and for
the row of the geometric period system. -/
theorem published (hs : Schlafli)
    (model : Periods.Compatible P.affine.c P.affine.t (J : ℂ) tate) :
    Result (sphereVolume (normals a₀)) := by
  apply rescale (period_eq hs)
  exact Periods.fixedLine tate_ne model (fun ι hi => Dyadic.spans P C ι hi)

/-- The negative answer, with unit face normals and angles in edge order.
The four halfspaces have independent normals. Their intersection with
the sphere is a nondegenerate spherical tetrahedron. -/
theorem counterexample (hs : Schlafli)
    (model : Periods.Compatible P.affine.c P.affine.t (J : ℂ) tate) :
    ∃ N : Matrix (Fin 4) (Fin 4) ℝ, IsUnit N ∧
      (∀ i, (Nᵀ * N) i i = 1) ∧ dihedral (Nᵀ * N) = angles ∧
      (∀ i, ∃ q : ℚ, dihedral (Nᵀ * N) i = (q : ℝ) * π) ∧
      ∀ q : ℚ, sphereVolume N / (2 * π ^ 2) ≠ (q : ℝ) := by
  obtain ⟨hu, he, hd⟩ := normals_spec parameter_bounds₀.1 parameter_bounds₀.2
  have hθ := (congrArg dihedral he).trans dihedral_gram
  refine ⟨normals a₀, hu, hd, hθ, by rw [hθ]; exact angles_rational, ?_⟩
  intro q h
  apply (published P C hs model).2
  rw [h]
  simpa using (isAlgebraic_algebraMap (A := ℝ) q)

end RationalSimplex
