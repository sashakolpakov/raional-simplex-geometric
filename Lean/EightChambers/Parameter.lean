module

public import EightChambers.Periods

/-! # The scalar and the last coordinate in Section 5 -/

@[expose] public section
noncomputable section
open EightChambers.Geometry Real

namespace EightChambers

theorem scale_algebraic : Real.sqrt (H aPlus).det ∈ algebraicClosure ℚ ℝ := by
  have hs : Real.sqrt 5 ∈ algebraicClosure ℚ ℝ := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    exact mem_algebraicClosure_iff.mp (ofNat_mem (algebraicClosure ℚ ℝ) 5)
  have ha : aPlus ∈ algebraicClosure ℚ ℝ :=
    div_mem (add_mem (one_mem _) hs) (ofNat_mem _ 4)
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Real.sq_sqrt det_H_plus_pos.le, ← inverse_G_plus, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, det_G]
  exact mem_algebraicClosure_iff.mp (inv_mem (mul_mem ha (sub_mem (one_mem _) ha)))

theorem projectiveIntegral_transcendental (hπ : Transcendental ℚ π) :
    (projectiveIntegral : ℂ) ∉ algebraicClosure ℚ ℂ := by
  intro h
  have hc : projectiveIntegral ∈ algebraicClosure ℚ ℝ :=
    (map_mem_algebraicClosure_iff Complex.ofRealHom.toRatAlgHom).mp h
  have hp := mul_mem hc scale_algebraic
  rw [projectiveIntegral, div_mul_cancel₀ _ (Real.sqrt_pos.mpr det_H_plus_pos).ne'] at hp
  exact hπ (IsAlgebraic.of_pow (by decide : 0 < 2) (mem_algebraicClosure_iff.mp hp))

/-- The last coordinate is twice the volume fraction since the first cycle
is the projective space, of volume half that of the sphere. -/
def parameter : ℝ := 2 * (sphericalVolume / (2 * π ^ 2))

theorem parameter_algebraic (h : IsAlgebraic ℚ (sphericalVolume / (2 * π ^ 2))) :
    (parameter : ℂ) ∈ algebraicClosure ℚ ℂ := by
  apply (map_mem_algebraicClosure_iff Complex.ofRealHom.toRatAlgHom
    (x := parameter)).mpr
  exact mul_mem (ofNat_mem _ 2) (mem_algebraicClosure_iff.mpr h)

theorem parameter_irrational (h : Irrational (sphericalVolume / (2 * π ^ 2))) :
    ¬ ∃ q : ℚ, (parameter : ℂ) = (q : ℂ) := by
  rintro ⟨q, hq⟩
  have he : parameter = (q : ℝ) := by exact_mod_cast hq
  apply h
  refine ⟨q / 2, ?_⟩
  push_cast
  rw [← he, parameter]
  ring

theorem VolumeData.column {x y : Fin 8 → ℂ} (D : VolumeData x y) :
    ∃ v : Fin 8 → ℚ, ∀ a, x a = ((v a : ℂ) + (parameter : ℂ) * (corner a : ℂ)) *
      (projectiveIntegral : ℂ) := by
  obtain ⟨v, _, hv⟩ := chamber_period_decomposition x (projectiveIntegral : ℂ)
    ⟨1, by simpa using D.projective⟩ (fun j => ⟨angleFraction j, D.lunes j⟩)
  have h₀ : simplexIntegral aPlus = parameter * projectiveIntegral := by
    unfold parameter sphericalVolume projectiveIntegral
    have hh := (Real.sqrt_pos.mpr det_H_plus_pos).ne'
    field_simp
  refine ⟨v, fun a => ?_⟩
  rw [hv a, D.simplex, h₀, Complex.ofReal_mul]
  ring

end EightChambers
