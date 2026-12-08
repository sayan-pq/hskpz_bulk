import AggarwalHuang.VerticalGraphSegmentCrossing
import AggarwalHuang.DysonMorseAscentDescentDistance
import AggarwalHuang.DysonSmallPhasePointLocalization
import AggarwalHuang.DysonBoundaryObservationPole

/-!
# A double graph-cut jump localizes both ascent points to their gap

An actual segment crossing and the proved Morse transversality suffice.
No ordering of the two descent graphs is assumed.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 600000

theorem dyson_double_graph_cut_jump_localizes {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : VerticalGraph)
    (hG₁ : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G₁.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G₁.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hG₂ : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G₂.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G₂.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    {z₁ z₂ : ℂ} (hUpper₁ : 0 < z₁.im) (hUpper₂ : 0 < z₂.im)
    (hSmall₁ : ‖z₁-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/12800)
    (hSmall₂ : ‖z₂-stieltjesSpectralPoint u₂ v₂‖ ≤ v₂/12800)
    (hZI₁ : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₁).im=
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im)
    (hZR₁ : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₁).re)
    (hZI₂ : (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₂).im=
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im)
    (hZR₂ : (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₂).re)
    (hJump₁ : ((G₁.path z₁.im).re < z₁.re) ≠ ((G₁.path z₂.im).re < z₂.re))
    (hJump₂ : ((G₂.path z₁.im).re < z₁.re) ≠ ((G₂.path z₂.im).re < z₂.re)) :
    ‖z₁-stieltjesSpectralPoint u₁ v₁‖ ≤ 3*‖z₁-z₂‖ ∧
      ‖z₂-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*‖z₁-z₂‖ ∧
      ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 7*‖z₁-z₂‖ := by
  obtain ⟨p₁,hp₁,hP₁,hD₁,-⟩ := G₁.exists_upper_point_of_cut_change hUpper₁ hUpper₂ hJump₁
  obtain ⟨p₂,hp₂,hP₂,-,hD₂⟩ := G₂.exists_upper_point_of_cut_change hUpper₁ hUpper₂ hJump₂
  have hPhase₁ := hG₁ p₁.im hp₁
  have hPhase₂ := hG₂ p₂.im hp₂
  rw [hP₁] at hPhase₁
  rw [hP₂] at hPhase₂
  have hOne := (dyson_small_ascent_distance_from_descent_level x ht hv₁ hMass₁ hSmall₁ hZI₁ hZR₁
    hPhase₁.1 hPhase₁.2).trans (mul_le_mul_of_nonneg_left
      (by simpa only [norm_sub_rev z₁ p₁] using hD₁) (by norm_num : (0:ℝ) ≤ 3))
  have hTwo := (dyson_small_ascent_distance_from_descent_level x ht hv₂ hMass₂ hSmall₂ hZI₂ hZR₂
    hPhase₂.1 hPhase₂.2).trans (mul_le_mul_of_nonneg_left
      (by simpa only [norm_sub_rev z₂ p₂] using hD₂) (by norm_num : (0:ℝ) ≤ 3))
  refine ⟨hOne,hTwo,?_⟩
  have hTri₁ := norm_sub_le_norm_sub_add_norm_sub (stieltjesSpectralPoint u₁ v₁) z₁
    (stieltjesSpectralPoint u₂ v₂)
  have hTri₂ := norm_sub_le_norm_sub_add_norm_sub z₁ z₂ (stieltjesSpectralPoint u₂ v₂)
  rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) z₁] at hTri₁
  linarith only [hTri₁,hTri₂,hOne,hTwo]

theorem dyson_small_phase_double_graph_cut_jump_localizes {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P q₁ q₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : VerticalGraph)
    (hG₁ : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G₁.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G₁.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hG₂ : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G₂.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G₂.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    {z₁ z₂ : ℂ} (hUpper₁ : 0 < z₁.im) (hUpper₂ : 0 < z₂.im)

    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hq₁ : 0 ≤ q₁) (hqP₁ : q₁ ≤ (P^2)⁻¹)
    (hq₂ : 0 ≤ q₂) (hqP₂ : q₂ ≤ (P^2)⁻¹)
    (hPhase₁ : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₁=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q₁:ℂ))
    (hPhase₂ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₂=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q₂:ℂ))
    (hJump₁ : ((G₁.path z₁.im).re < z₁.re) ≠ ((G₁.path z₂.im).re < z₂.re))
    (hJump₂ : ((G₂.path z₁.im).re < z₁.re) ≠ ((G₂.path z₂.im).re < z₂.re)) :
    ‖z₁-stieltjesSpectralPoint u₁ v₁‖ ≤ 3*‖z₁-z₂‖ ∧
      ‖z₂-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*‖z₁-z₂‖ ∧
      ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 7*‖z₁-z₂‖ ∧
      |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ 14*‖z₁-z₂‖ := by
  have hSmall₁ := dyson_small_phase_point_norm_sub_saddle_le (σ := 1) x ht hv₁ hMass₁ k₁ hBand₁
    hP (Or.inl rfl) hq₁ hqP₁ hUpper₁ (by simpa only [Complex.ofReal_one,mul_one] using hPhase₁)
  have hSmall₂ := dyson_small_phase_point_norm_sub_saddle_le (σ := 1) x ht hv₂ hMass₂ k₂ hBand₂
    hP (Or.inl rfl) hq₂ hqP₂ hUpper₂ (by simpa only [Complex.ofReal_one,mul_one] using hPhase₂)
  have hZI₁ : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₁).im=
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im := by
    rw [hPhase₁];simp only [Complex.add_im,Complex.ofReal_im,add_zero]
  have hZI₂ : (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₂).im=
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im := by
    rw [hPhase₂];simp only [Complex.add_im,Complex.ofReal_im,add_zero]
  have hZR₁ : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₁).re := by
    rw [hPhase₁];simp only [Complex.add_re,Complex.ofReal_re];linarith only [hq₁]
  have hZR₂ : (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₂).re := by
    rw [hPhase₂];simp only [Complex.add_re,Complex.ofReal_re];linarith only [hq₂]
  obtain ⟨hOne,hTwo,hCenters⟩ := dyson_double_graph_cut_jump_localizes x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hUpper₁ hUpper₂ hSmall₁ hSmall₂ hZI₁ hZR₁ hZI₂ hZR₂ hJump₁ hJump₂
  have hLip := abs_boundaryObservation_sub_le_two_re_subordination_sub
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
  rw [stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁,
    stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂] at hLip
  have hRe := Complex.abs_re_le_norm (stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂)
  simp only [Complex.sub_re] at hRe
  exact ⟨hOne,hTwo,hCenters,by linarith only [hLip,hRe,hCenters]⟩

theorem norm_dysonMorseCoordinate_le_four_gap {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v D : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {z : ℂ}
    (hSmall : ‖z-stieltjesSpectralPoint u v‖ ≤ v/12800)
    (hGap : ‖z-stieltjesSpectralPoint u v‖ ≤ 3*D) (hD : 0 ≤ D) :
    ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 4*D := by
  let s := stieltjesSpectralPoint u v
  have hs : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
  have hz : z ∈ Metric.ball s (v/400) := Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    linarith only [hSmall,hv])
  have h := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hz).1
  have hZero := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  change dysonSaddleMorseCoordinate x t u v s=0 at hZero
  rw [hZero,sub_zero] at h
  nlinarith only [h,hGap,hD]

end
end AggarwalHuang
