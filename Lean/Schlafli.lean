import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real integral in §§1–2

The parameter is x = π − θ₂₃. The functions below use the original
radial variable t, before scaling the diameter by W. At t = 0 the
arbitrary point value of the integrand does not affect the integral.
-/

set_option autoImplicit false

noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology

namespace SimplexAnalysis

def ratio (x t : ℝ) : ℝ :=
  (1 - t ^ 3) ^ 2 * (1 + 2 * cos x * t + t ^ 2) /
    ((1 + t ^ 3) ^ 2 * (1 - 2 * cos x * t + t ^ 2))

def integrand (x t : ℝ) : ℝ := log (ratio x t) / t

def radial (w : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..w x, integrand x t

def edge (x : ℝ) : ℝ := arccos (1 / (1 + 2 * cos x))

def kernel (x t : ℝ) : ℝ :=
  -2 * sin x * (1 / (1 + 2 * cos x * t + t ^ 2) + 1 / (1 - 2 * cos x * t + t ^ 2))

def angle (x t : ℝ) : ℝ := arctan (2 * sin x * t / (1 - t ^ 2))

variable {x t : ℝ}

lemma denominators (x : ℝ) (ht : 0 ≤ t) (hu : t < 1) :
    0 < 1 + 2 * cos x * t + t ^ 2 ∧ 0 < 1 - 2 * cos x * t + t ^ 2 := by
  have hs : 0 < (1 - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (neg_one_le_cos x) ht]
  · nlinarith [mul_le_mul_of_nonneg_right (cos_le_one x) ht]

lemma endpoint (ht : 0 ≤ t) (hu : t < 1)
    (hw : cos x * (1 - t ^ 2 + t ^ 4) = t ^ 2) : ratio x t = 1 := by
  have h := (denominators x ht hu).2
  unfold ratio
  apply (div_eq_one_iff_eq (by positivity)).2
  linear_combination 4 * t * (1 + t ^ 2) * hw

lemma integrand_even (x t : ℝ) : integrand x (-t) = integrand x t := by
  have h : ratio x (-t) = (ratio x t)⁻¹ := by
    unfold ratio
    rw [inv_div]
    congr 1 <;> ring
  rw [integrand, integrand, h, log_inv, neg_div_neg_eq]

/-- The arctangent in §2 is the length of the varying edge. -/
lemma angle_eq_edge (hx : x ∈ Ico (π / 5) (π / 2)) (ht : 0 ≤ t) (hu : t < 1)
    (hw : cos x * (1 - t ^ 2 + t ^ 4) = t ^ 2) : angle x t = edge x := by
  have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx.2⟩
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ (by linarith [hx.2, pi_pos])
  have hden : 0 < 1 - t ^ 2 := by nlinarith
  have id : 1 + (2 * sin x * t / (1 - t ^ 2)) ^ 2 = (1 + 2 * cos x) ^ 2 := by
    field_simp
    linear_combination 4 * t ^ 2 * sin_sq_add_cos_sq x - 4 * (1 + cos x) * hw
  have ha : 0 ≤ angle x t := arctan_nonneg.mpr (by positivity)
  have hb : angle x t ≤ π := (arctan_lt_pi_div_two _).le.trans (by linarith [pi_pos])
  unfold edge
  rw [← arccos_cos ha hb]
  congr 1
  rw [angle, cos_arctan, id, sqrt_sq (by positivity)]

/-- Primitive of the rational derivative kernel. -/
lemma primitive (x : ℝ) (ht : 0 ≤ t) (hu : t < 1) :
    HasDerivAt (fun u => -2 * angle x u) (kernel x t) t := by
  obtain ⟨hp, hm⟩ := denominators x ht hu
  have hden : 0 < 1 - t ^ 2 := by nlinarith
  have id : 1 + (2 * sin x * t / (1 - t ^ 2)) ^ 2 =
      (1 + 2 * cos x * t + t ^ 2) * (1 - 2 * cos x * t + t ^ 2) / (1 - t ^ 2) ^ 2 := by
    field_simp
    linear_combination 4 * t ^ 2 * sin_sq_add_cos_sq x
  have d := ((((hasDerivAt_id' t).const_mul (2 * sin x)).div
    (((hasDerivAt_id' t).pow 2).const_sub 1) hden.ne').arctan).const_mul (-2)
  unfold angle kernel
  convert d using 1
  simp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [id]
  field_simp
  ring

lemma integrate_kernel (hx : x ∈ Ico (π / 5) (π / 2)) (ht : 0 ≤ t) (hu : t < 1)
    (hw : cos x * (1 - t ^ 2 + t ^ 4) = t ^ 2) :
    (∫ u in (0 : ℝ)..t, kernel x u) = -2 * edge x := by
  have hd : ∀ u ∈ uIcc 0 t, HasDerivAt (fun v => -2 * angle x v) (kernel x u) u := by
    rw [uIcc_of_le ht]
    exact fun u h => primitive x h.1 (h.2.trans_lt hu)
  have hi : ContinuousOn (kernel x) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro u h
    obtain ⟨hp, hm⟩ := denominators x h.1 (h.2.trans_lt hu)
    unfold kernel
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable),
    angle_eq_edge hx ht hu hw]
  simp [angle]

lemma diameter (x t : ℝ) (h : IntervalIntegrable (integrand x) volume 0 t) :
    (∫ u in t..-t, integrand x u) = -2 * ∫ u in (0 : ℝ)..t, integrand x u := by
  have hi : IntervalIntegrable (integrand x) volume 0 (-t) := by
    simpa only [integrand_even, neg_zero] using
      (IntervalIntegrable.iff_comp_neg (by simp)).mp h
  have he : (∫ u in (0 : ℝ)..-t, integrand x u) = ∫ u in t..0, integrand x u := by
    simpa only [integrand_even, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := t) (b := 0) (integrand x)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h.symm hi, he,
    intervalIntegral.integral_symm]
  ring

/-- Differentiate the logarithm at each interior point of the radius. -/
lemma integrand_deriv (x : ℝ) (ht : 0 < t) (hu : t < 1) :
    HasDerivAt (fun y => integrand y t) (kernel x t) x := by
  obtain ⟨hp, hm⟩ := denominators x ht.le hu
  have hl : 0 < 1 - t ^ 3 := sub_pos.mpr (pow_lt_one₀ ht.le hu (by decide))
  have hc := ((hasDerivAt_cos x).const_mul 2).mul_const t
  have dn := ((hc.const_add 1).add_const (t ^ 2)).const_mul ((1 - t ^ 3) ^ 2)
  have dd := ((hc.const_sub 1).add_const (t ^ 2)).const_mul ((1 + t ^ 3) ^ 2)
  have dr := dn.div dd (by dsimp; positivity)
  have di := (dr.log (by simp only [Pi.div_apply]; positivity)).div_const t
  unfold integrand ratio kernel
  convert di using 1
  simp only [Pi.div_apply]
  field_simp
  ring

lemma kernel_bound (x : ℝ) {b : ℝ} (ht : 0 ≤ t) (hb : t ≤ b) (hu : b < 1) :
    ‖kernel x t‖ ≤ 4 / (1 - b) ^ 2 := by
  have hd : 0 < (1 - b) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu)
  have hm : (1 - b) ^ 2 ≤ (1 - t) ^ 2 := by gcongr
  have h₁ : (1 - b) ^ 2 ≤ 1 + 2 * cos x * t + t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (neg_one_le_cos x) ht]
  have h₂ : (1 - b) ^ 2 ≤ 1 - 2 * cos x * t + t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (cos_le_one x) ht]
  have hs := add_le_add (one_div_le_one_div_of_le hd h₁) (one_div_le_one_div_of_le hd h₂)
  obtain ⟨hp, hn⟩ := denominators x ht (hb.trans_lt hu)
  unfold kernel
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : 0 < 1 / (1 + 2 * cos x * t + t ^ 2) + 1 / (1 - 2 * cos x * t + t ^ 2))]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_one x) (by norm_num : (0 : ℝ) ≤ 2))
    hs (by positivity) (by positivity)
  convert h using 1
  ring

lemma fixed_deriv (x : ℝ) (ht : 0 ≤ t) (hu : t < 1)
    (hi : IntervalIntegrable (integrand x) volume 0 t) :
    HasDerivAt (fun y => ∫ u in (0 : ℝ)..t, integrand y u)
      (∫ u in (0 : ℝ)..t, kernel x u) x := by
  simp only [intervalIntegral.integral_of_le ht]
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand) (F' := kernel) (bound := fun _ => 4 / (1 - t) ^ 2)
    (s := Set.univ) (μ := volume.restrict (Ioc 0 t)) (Filter.univ_mem)
    ?_ hi.1 ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun y => by
      unfold integrand ratio
      exact Measurable.aestronglyMeasurable (by fun_prop)
  · unfold kernel
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact ha.mono fun u h y _ => kernel_bound y h.1.le h.2 hu
  · exact integrableOn_const (by simp)
  · exact ha.mono fun u h y _ => integrand_deriv y h.1 (h.2.trans_lt hu)

/-- The value chosen at zero does not matter. The secant slope has a
continuous extension there, given by the derivative of log R. -/
lemma integrable (x : ℝ) (ht : 0 ≤ t) (hu : t < 1) :
    IntervalIntegrable (integrand x) volume 0 t := by
  let f := fun y => log (ratio x y)
  have hd (u : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u < 1) : DifferentiableAt ℝ f u := by
    obtain ⟨hp, hm⟩ := denominators x hu₀ hu₁
    have hl : 0 < 1 - u ^ 3 := sub_pos.mpr (pow_lt_one₀ hu₀ hu₁ (by decide))
    unfold f ratio
    fun_prop (disch := positivity)
  have hc : ContinuousOn (dslope f 0) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro u h
    apply ContinuousAt.continuousWithinAt
    by_cases hz : u = 0
    · subst u
      exact continuousAt_dslope_same.mpr (hd _ le_rfl zero_lt_one)
    · exact (continuousAt_dslope_of_ne hz).mpr (hd _ h.1 (h.2.trans_lt hu)).continuousAt
  apply hc.intervalIntegrable.congr
  rw [uIoc_of_le ht]
  intro u h
  rw [dslope_of_ne _ h.1.ne', slope_def_field]
  have hf : f 0 = 0 := by simp [f, ratio]
  rw [hf, sub_zero, sub_zero]
  rfl

/-- On a short interval with a moving endpoint, a continuous integrand
vanishing at the endpoint gives no first-order contribution. -/
lemma moving_zero {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ} (hw : DifferentiableAt ℝ w x)
    (hc : ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (x, w x))
    (hzero : F x (w x) = 0) :
    HasDerivAt (fun y => ∫ t in w x..w y, F y t) 0 x := by
  have ho : (fun y => ∫ t in w x..w y, F y t) =o[𝓝 x] (fun y => w y - w x) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hs⟩ := Metric.continuousAt_iff.mp hc ε hε
    filter_upwards [Metric.ball_mem_nhds x hδ,
      hw.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (w x) hδ)] with y hy hw'
    rw [Real.norm_eq_abs (w y - w x)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have hd : dist (y,t) (x, w x) < δ := by
      rw [Prod.dist_eq]
      refine max_lt hy ?_
      have hb := Real.dist_left_le_of_mem_uIcc (uIoc_subset_uIcc ht)
      rw [dist_comm (w x) t, dist_comm (w x) (w y)] at hb
      exact hb.trans_lt hw'
    have he := hs hd
    simpa only [hzero, dist_zero_right] using he.le
  rw [hasDerivAt_iff_isLittleO]
  simpa only [intervalIntegral.integral_same, smul_zero, sub_zero] using
    ho.trans_isBigO hw.hasDerivAt.isBigO_sub

lemma radial_deriv (w : ℝ → ℝ) (hw : DifferentiableAt ℝ w x)
    (ht : 0 < w x) (hu : w x < 1) (hp : cos x * (1 - w x ^ 2 + w x ^ 4) = w x ^ 2) :
    HasDerivAt (radial w) (∫ t in (0 : ℝ)..w x, kernel x t) x := by
  have h₀ : integrand x (w x) = 0 := by
    rw [integrand, endpoint ht.le hu hp, log_one, zero_div]
  have hcont : ContinuousAt (fun p : ℝ × ℝ => integrand p.1 p.2) (x, w x) := by
    have hr : ContinuousAt (fun p : ℝ × ℝ => ratio p.1 p.2) (x, w x) := by
      have h := (denominators x ht.le hu).2
      unfold ratio
      fun_prop (disch := dsimp; positivity)
    exact (hr.log (show ratio x (w x) ≠ 0 by rw [endpoint ht.le hu hp]; norm_num)).div
      continuousAt_snd ht.ne'
  have d := (fixed_deriv x ht.le hu (integrable x ht.le hu)).add
    (moving_zero hw hcont h₀)
  rw [add_zero] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht hu)] with y hy
  have h₁ := integrable y ht.le hu
  have h₂ := integrable y hy.1.le hy.2
  exact (intervalIntegral.integral_add_adjacent_intervals h₁ (h₁.symm.trans h₂)).symm

/-- Parameter choice, continuity at collapse, and deformation of the
semicircle to the diameter in the original t-coordinate. -/
structure RadialData (J : ℝ) where
  w : ℝ → ℝ
  param : ∀ x ∈ Ico (π / 5) (π / 2),
    0 < w x ∧ w x < 1 ∧ cos x * (1 - w x ^ 2 + w x ^ 4) = w x ^ 2
  w_end : w (π / 2) = 0
  w_diff : ∀ x ∈ Ico (π / 5) (π / 2), DifferentiableAt ℝ w x
  w_cont : ContinuousOn w (Icc (π / 5) (π / 2))
  deformation : J = ∫ t in w (π / 5)..-(w (π / 5)), integrand (π / 5) t

/-- The coefficient of t in Rₓ(t) − 1 after clearing the denominator. -/
def factor (x t : ℝ) : ℝ :=
  4 * (1 + t ^ 2) * (cos x * (1 - t ^ 2 + t ^ 4) - t ^ 2) /
    ((1 + t ^ 3) ^ 2 * (1 - 2 * cos x * t + t ^ 2))

/-- A jointly continuous representative of the integrand near the
collapsing radius, using the extended secant slope of log at 1. -/
def regular (p : ℝ × ℝ) : ℝ :=
  factor p.1 p.2 * dslope log 1 (ratio p.1 p.2)

lemma regular_eq (x : ℝ) (ht : 0 < t) (hu : t < 1) :
    regular (x,t) = integrand x t := by
  have h : ratio x t - 1 = t * factor x t := by
    have hn := (denominators x ht.le hu).2
    unfold ratio factor
    rw [← mul_div_assoc, sub_eq_iff_eq_add, div_eq_iff (by positivity), add_mul,
      div_mul_cancel₀ _ (by positivity)]
    ring
  have hl := sub_smul_dslope log 1 (ratio x t)
  rw [h, smul_eq_mul, log_one, sub_zero] at hl
  unfold regular integrand
  dsimp
  rw [← hl, mul_assoc, mul_div_cancel_left₀ _ ht.ne']

set_option maxHeartbeats 500000 in
lemma regular_cont : ContinuousAt regular (π / 2, 0) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => ratio p.1 p.2) (π / 2, 0) := by
    unfold ratio
    fun_prop (disch := simp)
  have hm : ContinuousAt (dslope log 1) (ratio (π / 2) 0) := by
    have he : ratio (π / 2) 0 = 1 := by simp [ratio]
    rw [he, continuousAt_dslope_same]
    exact differentiableAt_log one_ne_zero
  have hp : ContinuousAt (fun p : ℝ × ℝ => factor p.1 p.2) (π / 2, 0) := by
    unfold factor
    fun_prop (disch := simp)
  have hd : ContinuousAt (fun p : ℝ × ℝ => dslope log 1 (ratio p.1 p.2)) (π / 2, 0) :=
    ContinuousAt.comp (x := (π / 2, (0 : ℝ))) (f := fun p : ℝ × ℝ => ratio p.1 p.2)
      (g := dslope log 1) hm hc
  exact hp.mul hd

lemma radial_continuous {J : ℝ} (h : RadialData J) :
    ContinuousOn (radial h.w) (Icc (π / 5) (π / 2)) := by
  intro x hx
  rcases hx.2.eq_or_lt with htop | hlt
  · subst x
    have ht : regular (π / 2, 0) = 0 := by simp [regular, factor]
    have h₀ : radial h.w (π / 2) = 0 := by simp [radial, h.w_end]
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hs⟩ := Metric.continuousAt_iff.mp regular_cont (ε / 2) (by positivity)
    obtain ⟨d, hd, hw⟩ := Metric.continuousWithinAt_iff.mp (h.w_cont _ hx) δ hδ
    refine ⟨min d δ, lt_min hd hδ, ?_⟩
    intro y hy hy'
    rcases hy.2.eq_or_lt with heq | hlt
    · subst y
      simpa using hε
    obtain ⟨hw₀, hw₁, _⟩ := h.param _ ⟨hy.1, hlt⟩
    have hwd := hw hy (lt_min_iff.mp hy').1
    rw [h.w_end] at hwd
    rw [h₀, dist_zero_right]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := h.w y) (f := integrand y) (C := ε / 2) ?_) ?_
    · rw [uIoc_of_le hw₀.le]
      intro t hmem
      have htd : dist t 0 < δ := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hmem.1]
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hw₀] at hwd
        exact hmem.2.trans_lt hwd
      have hp : dist (y,t) (π / 2, (0 : ℝ)) < δ := by
        rw [Prod.dist_eq]
        exact max_lt (lt_min_iff.mp hy').2 htd
      have ha := hs hp
      rw [ht, dist_zero_right, regular_eq y hmem.1 (hmem.2.trans_lt hw₁)] at ha
      exact ha.le
    · rw [sub_zero, abs_of_pos hw₀]
      nlinarith
  · obtain ⟨ht, hu, hp⟩ := h.param x ⟨hx.1, hlt⟩
    exact (radial_deriv h.w (h.w_diff x ⟨hx.1, hlt⟩) ht hu hp).continuousAt.continuousWithinAt

/-- The one-angle family and its Schläfli differential. -/
structure Data (V J : ℝ) extends RadialData J where
  vol : ℝ → ℝ
  start : vol (π / 5) = V
  collapse : vol (π / 2) = 0
  vol_cont : ContinuousOn vol (Icc (π / 5) (π / 2))
  schlafli : ∀ x ∈ Ico (π / 5) (π / 2), HasDerivAt vol (-(edge x) / 2) x

theorem radial_eq (V J : ℝ) (h : Data V J) : radial h.w (π / 5) = 4 * V := by
  have d : ∀ x ∈ Ico (π / 5) (π / 2),
      HasDerivWithinAt (fun y => radial h.w y - 4 * h.vol y) 0 (Ici x) x := by
    intro x hx
    obtain ⟨ht, hu, hw⟩ := h.param x hx
    have hd := (radial_deriv h.w (h.w_diff x hx) ht hu hw).sub ((h.schlafli x hx).const_mul 4)
    rw [integrate_kernel hx ht.le hu hw,
      show -2 * edge x - 4 * (-edge x / 2) = 0 by ring] at hd
    exact hd.hasDerivWithinAt
  have hb : π / 2 ∈ Icc (π / 5) (π / 2) := ⟨by linarith [pi_pos], le_rfl⟩
  have hzero : radial h.w (π / 2) = 0 := by simp [radial, h.w_end]
  have he := constant_of_has_deriv_right_zero
    ((radial_continuous h.toRadialData).sub (continuousOn_const.mul h.vol_cont)) d _ hb
  simp only [Pi.sub_apply, Pi.mul_apply] at he
  rw [hzero, h.collapse, h.start, mul_zero, sub_zero] at he
  exact sub_eq_zero.mp he.symm

theorem period_eq (V J : ℝ) (h : Data V J) : J = -8 * V := by
  have hx : π / 5 ∈ Ico (π / 5) (π / 2) := ⟨le_rfl, by linarith [pi_pos]⟩
  obtain ⟨ht, hu, _⟩ := h.param _ hx
  rw [h.deformation, diameter _ _ (integrable _ ht.le hu)]
  change -2 * radial h.w (π / 5) = _
  rw [radial_eq V J h]
  ring

end SimplexAnalysis
