import AggarwalHuang.DysonMorseRayProjectionInjective
import AggarwalHuang.DysonArcProjectionLogDefect
import AggarwalHuang.DysonFreeConvolutionPhase

/-! # Actual local Morse prefixes have a bounded reflected pole defect

The bound holds at every upper point off the prefix image. All projection
and rotated-log estimates follow from the true inverse Morse chart.
-/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_nativeReflectedSimplePoleLogDefect_le_of_dysonMorse_prefix
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v a b : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    (hab : a ≤ b) (U : DysonContourArc a b) (ρ : ℝ → ℝ) {d : ℂ} (hd : d ≠ 0)
    (hρ : InjOn ρ (Icc a b))
    (hMap : ∀ q ∈ Icc a b,(ρ q:ℂ)*d ∈ closedBall 0 (v/1600))
    (hRay : ∀ q ∈ Icc a b,U.path q=G.symm ((ρ q:ℂ)*d))
    {z : ℂ} (hzUpper : 0 < z.im) (hNo : z ∉ U.path '' Icc a b) :
    ‖nativeReflectedSimplePoleLogDefect U z‖ ≤ 4*Real.pi := by
  have hInj := injOn_re_dysonSaddleMorse_inverse_ray x ht hv hMass hG hSrc hTarget hd
    (S:=ρ '' Icc a b) (by rintro q ⟨r,hr,rfl⟩;exact hMap r hr)
  have hProj : InjOn (fun q : ℝ => (U.path q/d).re) (Icc a b) := by
    intro p hp q hq he
    apply hρ hp hq
    apply hInj (mem_image_of_mem ρ hp) (mem_image_of_mem ρ hq)
    dsimp only at he ⊢
    rw [←hRay p hp,←hRay q hq]
    exact he
  have hUpper (q : ℝ) (hq : q ∈ Icc a b) : 0 < (U.path q).im := by
    have hW : U.path q ∈ ball (stieltjesSpectralPoint u v) (v/400) := by
      rw [hRay q hq,←hSrc]
      exact G.map_target (hTarget (hMap q hq))
    have hN : ‖U.path q-stieltjesSpectralPoint u v‖ < v/400 := by
      simpa only [mem_ball,dist_eq_norm] using hW
    have hI := Complex.abs_im_le_norm (U.path q-stieltjesSpectralPoint u v)
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hI
    linarith only [(abs_le.mp hI).1,hN,hv]
  exact norm_nativeReflectedSimplePoleLogDefect_le_four_pi_of_projection hab U d hd hProj hzUpper hUpper hNo

theorem norm_nativeReflectedSimplePoleLogDefect_le_of_dysonMorse_phase_prefix
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v a b : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    (hab : a ≤ b) (U : DysonContourArc a b) (ρ : ℝ → ℝ) {d : ℂ} (hd : d ≠ 0)
    (hMap : ∀ q ∈ Icc a b,(ρ q:ℂ)*d ∈ closedBall 0 (v/1600))
    (hRay : ∀ q ∈ Icc a b,U.path q=G.symm ((ρ q:ℂ)*d))
    (offset : ℂ)
    (hPhase : ∀ q ∈ Icc a b,finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)=offset+(q:ℂ))
    {z : ℂ} (hzUpper : 0 < z.im) (hNo : z ∉ U.path '' Icc a b) :
    ‖nativeReflectedSimplePoleLogDefect U z‖ ≤ 4*Real.pi := by
  have hρ : InjOn ρ (Icc a b) := by
    intro p hp q hq he
    have hPath : U.path p=U.path q := by rw [hRay p hp,hRay q hq,he]
    have h := congrArg (finiteDysonPhase t (dysonGraphEdge t x u v) x) hPath
    rw [hPhase p hp,hPhase q hq] at h
    exact Complex.ofReal_injective (add_left_cancel h)
  exact norm_nativeReflectedSimplePoleLogDefect_le_of_dysonMorse_prefix x ht hv hMass hG hSrc hTarget
    hab U ρ hd hρ hMap hRay hzUpper hNo

end
end AggarwalHuang
