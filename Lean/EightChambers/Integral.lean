module

public import EightChambers.Geometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # The volume form in the affine simplex chart -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace EightChambers
open EightChambers.Geometry

abbrev Chart := Fin 3 → ℝ

def simplexDomain : Set Chart :=
  Icc 0 1 ∩ {x | ∑ i, x i ≤ 1}

def barycentric (x : Chart) : Fin 4 → ℝ :=
  Fin.cons (1 - ∑ i, x i) x

theorem barycentric_sum (x : Chart) : ∑ i, barycentric x i = 1 := by
  simp [Fin.sum_univ_succ, barycentric]

theorem barycentric_nonneg {x : Chart} (hx : x ∈ simplexDomain) :
    ∀ i, 0 ≤ barycentric x i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [barycentric] using sub_nonneg.mpr (show ∑ i, x i ≤ 1 from hx.2)
  · simpa [barycentric] using (show 0 ≤ x j from hx.1.1 j)

theorem simplex_compact : IsCompact simplexDomain := by
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

theorem simplex_measure_pos : 0 < volume simplexDomain := by
  let U : Set Chart := ⋂ i : Fin 3, {x | x i ∈ Ioo (0 : ℝ) (1 / 4)}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_apply i)
  have hn : U.Nonempty := by
    refine ⟨fun _ => 1 / 8, mem_iInter.mpr ?_⟩
    intro i
    change (1 / 8 : ℝ) ∈ Ioo 0 (1 / 4)
    norm_num
  refine lt_of_lt_of_le (ho.measure_pos volume hn) (measure_mono ?_)
  intro x hx
  have h (i : Fin 3) : 0 < x i ∧ x i < 1 / 4 := mem_iInter.mp hx i
  refine ⟨⟨fun i => (h i).1.le, fun i => ?_⟩, ?_⟩
  · change x i ≤ 1
    linarith [h i]
  · change ∑ i, x i ≤ 1
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]

def density (a : ℝ) (x : Chart) : ℝ :=
  1 / q a (barycentric x) ^ 2

def simplexIntegral (a : ℝ) : ℝ :=
  ∫ x in simplexDomain, density a x

theorem simplexIntegral_pos (a : ℝ)
    (hn : ∀ x ∈ simplexDomain, q a (barycentric x) ≠ 0) :
    0 < simplexIntegral a := by
  have hb : Continuous (barycentric : Chart → Fin 4 → ℝ) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [barycentric, Fin.cons_zero]
      fun_prop
    · simpa [barycentric] using (continuous_apply i : Continuous fun x : Chart => x i)
  have hc : Continuous (fun x => q a (barycentric x)) := by
    unfold q Matrix.mulVec dotProduct
    fun_prop
  have hp (x) (hx : x ∈ simplexDomain) : 0 < density a x :=
    one_div_pos.mpr (sq_pos_of_ne_zero (hn x hx))
  have hi : IntegrableOn (density a) simplexDomain volume := by
    apply ContinuousOn.integrableOn_compact simplex_compact
    exact continuousOn_const.div (hc.pow 2).continuousOn fun x hx => pow_ne_zero 2 (hn x hx)
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · exact lt_of_lt_of_le simplex_measure_pos
      (measure_mono fun x hx => ⟨(hp x hx).ne', hx⟩)
  · exact ae_restrict_of_forall_mem simplex_compact.measurableSet fun x hx => (hp x hx).le

theorem hyperbolic_integral_pos : 0 < simplexIntegral aMinus := by
  exact simplexIntegral_pos aMinus fun x hx =>
    (q_minus_neg_simplex (barycentric_nonneg hx) (barycentric_sum x)).ne

theorem spherical_integral_pos : 0 < simplexIntegral aPlus := by
  apply simplexIntegral_pos
  intro x _
  have h : barycentric x ≠ 0 := by
    intro he
    have ha := barycentric_sum x
    simp [he] at ha
  exact (q_plus_pos h).ne'

/-- The radial multiplier and its three partial derivatives act on the
columns consisting of a point and its three tangent vectors. -/
def radialFactor (s : ℝ) (d : Chart) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = j then s else if i = 0 then
    Fin.cases 0 d j else 0

/-- Derivatives of the radial multiplier have no effect on the determinant. -/
theorem radial_det (B T : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) (d : Chart) :
    (B * T * radialFactor s d).det = B.det * T.det * s ^ 4 := by
  have ht : (radialFactor s d).BlockTriangular id := by
    intro i j h
    change j < i at h
    have hn : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) h).ne'
    simp [radialFactor, h.ne', hn]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_of_isUpperTriangular ht]
  simp [radialFactor]

/-- Volume in the spherical chart, with the volume form of the paper. -/
def sphericalVolume : ℝ :=
  Real.sqrt (H aPlus).det * simplexIntegral aPlus

end EightChambers
