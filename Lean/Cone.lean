import Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spherical volume in the cone model

The fraction of the unit sphere selected by four homogeneous inequalities
is the fraction of the Euclidean unit ball selected by the same inequalities.
We use this normalization to define spherical volume. At the collapsing
endpoint the cone lies on a coordinate line. Dominated convergence gives
continuity, including at that endpoint.
-/

set_option autoImplicit false
noncomputable section

open Matrix MeasureTheory Set Filter
open scoped Real Topology

namespace SimplexGeometry

def unitBall : Set (Fin 4 → ℝ) := {x | ∑ i, x i ^ 2 ≤ 1}

def sector (N : Matrix (Fin 4) (Fin 4) ℝ) : Set (Fin 4 → ℝ) :=
  {x | x ∈ unitBall ∧ ∀ i, 0 ≤ (Nᵀ *ᵥ x) i}

def sphereVolume (N : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  2 * π ^ 2 * volume.real (sector N) / volume.real unitBall

private def box : Set (Fin 4 → ℝ) := Icc (fun _ => -1) (fun _ => 1)

private theorem unitBall_mem_box (x) (hx : x ∈ unitBall) : x ∈ box := by
  have h (i : Fin 4) : (x i) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hx
  constructor <;> intro i <;> dsimp <;> nlinarith [h i]

/-- The normalization denominator is positive. The cube of side one
centered at zero is contained in the ball, which lies in the cube of side two. -/
theorem unitBall_pos : 0 < volume.real unitBall := by
  let lo := fun _ : Fin 4 => (-1/2 : ℝ)
  let hi := fun _ : Fin 4 => (1/2 : ℝ)
  have hsub : Icc lo hi ⊆ unitBall := by
    intro x hx
    have h (i : Fin 4) : x i ^ 2 ≤ 1/4 := by
      have h₁ : -1/2 ≤ x i := hx.1 i
      have h₂ : x i ≤ 1/2 := hx.2 i
      nlinarith
    change ∑ i, x i ^ 2 ≤ 1
    rw [Fin.sum_univ_four]
    linarith [h 0, h 1, h 2, h 3]
  have hfinite : volume unitBall ≠ ⊤ :=
    measure_ne_top_of_subset (fun {x} => unitBall_mem_box x) isCompact_Icc.measure_ne_top
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub hfinite)
  have hh : lo ≤ hi := fun _ => by norm_num [lo, hi]
  rw [measureReal_def, Real.volume_Icc_pi_toReal hh]
  norm_num [lo, hi, Fin.prod_univ_four]

theorem collapse_cone (x : Fin 4 → ℝ) (h : ∀ i, 0 ≤ ((normals 0)ᵀ *ᵥ x) i) :
    x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  norm_num [normals, Matrix.diagonal_mul, diagonalEntries, frame, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Matrix.cons_val] at h₀ h₁ h₂ h₃
  have hzero : (Real.sqrt 2)⁻¹ * x 1 = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hzero).resolve_left (by positivity), by linarith, by linarith⟩

theorem sphereVolume_zero : sphereVolume (normals 0) = 0 := by
  have hz : volume (sector (normals 0)) = 0 := by
    refine measure_mono_null ?_ (Measure.pi_hyperplane (fun _ : Fin 4 => (volume : Measure ℝ))
      (1 : Fin 4) 0)
    exact fun x hx => (collapse_cone x hx.2).1
  simp [sphereVolume, Measure.real, hz]

/-- No face degenerates into the whole ambient space, even at a = 0. -/
private theorem off_walls (a : ℝ) :
    ∀ᵐ x : Fin 4 → ℝ ∂volume, ∀ i, ((normals a)ᵀ *ᵥ x) i ≠ 0 := by
  refine ae_all_iff.mpr fun i => ?_
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ((normals a)ᵀ *ᵥ x) i
      map_add' := by intro x y; rw [Matrix.mulVec_add]; rfl
      map_smul' := by intro c x; rw [Matrix.mulVec_smul]; rfl }
  have hp : LinearMap.ker φ ≠ ⊤ := by
    intro h
    have hz : ![0, 0, 1, 1] ∈ LinearMap.ker φ := by rw [h]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hz
    fin_cases i <;> norm_num [φ, normals, Matrix.diagonal_mul, diagonalEntries, frame,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val] at hz
  exact compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume _ hp)

private theorem continuous_wall (x : Fin 4 → ℝ) (i : Fin 4) :
    Continuous (fun a => ((normals a)ᵀ *ᵥ x) i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, normals, Matrix.diagonal_mul]
  apply continuous_finsetSum
  intro j _
  fin_cases j <;> simp only [diagonalEntries] <;> fun_prop

private theorem sector_measurable (N : Matrix (Fin 4) (Fin 4) ℝ) :
    MeasurableSet (sector N) := by
  have hB : IsClosed unitBall := isClosed_le (by fun_prop) continuous_const
  have hw (i : Fin 4) : IsClosed {x | 0 ≤ (Nᵀ *ᵥ x) i} := by
    apply isClosed_le continuous_const
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have he : sector N = unitBall ∩ ⋂ i, {x | 0 ≤ (Nᵀ *ᵥ x) i} := by
    ext x
    simp only [sector, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [he]
  exact (hB.inter (isClosed_iInter hw)).measurableSet

private theorem sector_volume_continuous :
    Continuous fun a : ℝ => volume.real (sector (normals a)) := by
  let F := fun a : ℝ => (sector (normals a)).indicator (fun _ => (1 : ℝ))
  let B := box.indicator (fun _ => (1 : ℝ))
  have hb : Integrable B volume := by
    apply (integrable_indicator_iff (show MeasurableSet box from measurableSet_Icc)).2
    exact integrableOn_const isCompact_Icc.measure_ne_top
  have hbound (a x) : ‖F a x‖ ≤ B x := by
    by_cases h : x ∈ sector (normals a)
    · simp [F, B, h, unitBall_mem_box x h.1]
    · by_cases hx : x ∈ box <;> simp [F, B, h, hx]
  have hmeas (a) : AEStronglyMeasurable (F a) volume :=
    (measurable_const.indicator (sector_measurable _)).aestronglyMeasurable
  have he (a) : volume.real (sector (normals a)) = ∫ x, F a x :=
    (integral_indicator_one (sector_measurable _)).symm
  simp_rw [he]
  refine continuous_iff_continuousAt.mpr fun a => ?_
  refine tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall hmeas) (Eventually.of_forall fun b => ae_of_all _ (hbound b)) hb ?_
  filter_upwards [off_walls a] with x hx
  apply tendsto_nhds_of_eventually_eq
  have hs : ∀ᶠ b in 𝓝 a, ∀ i, (0 ≤ ((normals b)ᵀ *ᵥ x) i ↔ 0 ≤ ((normals a)ᵀ *ᵥ x) i) := by
    refine eventually_all.mpr fun i => ?_
    have ht := (continuous_wall x i).tendsto a
    rcases (hx i).lt_or_gt with hn | hp
    · filter_upwards [ht.eventually (gt_mem_nhds hn)] with b hb
      exact iff_of_false (not_le.mpr hb) (not_le.mpr hn)
    · filter_upwards [ht.eventually (lt_mem_nhds hp)] with b hb
      exact iff_of_true hb.le hp.le
  filter_upwards [hs] with b h
  have hm : x ∈ sector (normals b) ↔ x ∈ sector (normals a) :=
    and_congr_right' (forall_congr' h)
  by_cases hma : x ∈ sector (normals a) <;> simp [F, hm, hma]

theorem sphereVolume_continuous : Continuous fun a : ℝ => sphereVolume (normals a) :=
  (continuous_const.mul sector_volume_continuous).div_const _

end SimplexGeometry
