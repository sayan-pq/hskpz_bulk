import AggarwalHuang.DysonMorseCoreHalfPhaseWindow
import AggarwalHuang.DysonMorseReverseHalfPhaseFrame
import AggarwalHuang.MorsePhaseCutoffCenterBudget

/-! # Forward and reverse local/far Morse frames from the actual half-phase window -/
namespace AggarwalHuang
open Set Complex Metric MeasureTheory
noncomputable section

structure DysonLocalFarMorseFrame {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ P : ℝ) where
  leftChart : OpenPartialHomeomorph ℂ ℂ
  rightChart : OpenPartialHomeomorph ℂ ℂ
  leftDirection : ℂ
  rightDirection : ℂ
  coefficient : ℝ
  radius : ℝ
  left_map : (leftChart : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁
  right_map : (rightChart : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂
  left_source : leftChart.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400)
  right_source : rightChart.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400)
  left_target : closedBall 0 (v₁/1600) ⊆ leftChart.target
  right_target : closedBall 0 (v₂/1600) ⊆ rightChart.target
  left_unit : ‖leftDirection‖=1
  directions_near : ‖rightDirection-leftDirection‖ ≤ (1/7:ℝ)
  right_norm : ‖rightDirection‖ ≤ (8/7:ℝ)
  coefficient_eq : coefficient=‖dysonSaddleHessian x u₁ v₁‖
  coefficient_pos : 0 < coefficient
  left_hessian : dysonSaddleHessian x u₁ v₁*leftDirection^2= -(coefficient:ℂ)
  right_hessian : dysonSaddleHessian x u₂ v₂*rightDirection^2= -(coefficient:ℂ)
  radius_eq : radius=Real.sqrt (2*(P^2)⁻¹/coefficient)
  radius_pos : 0 < radius
  scale : coefficient*radius^2/2=(P^2)⁻¹
  local_left : 10*radius ≤ v₁/6400
  local_right : 10*radius ≤ v₂/6400
  centers : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 10*radius
  core_cutoff : 100*(P^2)⁻¹ ≤ coefficient*(v₁/12800)^2/2
  local_in_core : 10*radius ≤ v₁/12800
  core_right : v₁/12800 ≤ v₂/6400

set_option maxHeartbeats 1000000 in
theorem exists_dysonLocalFarMorseFrame_of_core {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : closedBall 0 (v₁/1600) ⊆ G₁.target) (hTarget₂ : closedBall 0 (v₂/1600) ⊆ G₂.target)
    (d e : ℂ) (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hD : dysonSaddleHessian x u₁ v₁*d^2= -(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (hCore : 100*(P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₁ v₁‖*(v₁/12800)^2/2)
    (hDistance : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*P*(10000*P^10)⁻¹) :
    Nonempty (DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P) := by
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let r := Real.sqrt (2*(P^2)⁻¹/κ)
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hSq : r^2=2*(P^2)⁻¹/κ := Real.sq_sqrt (by positivity)
  have hScale : κ*r^2/2=(P^2)⁻¹ := by rw [hSq];field_simp [hκ.ne']
  have hκUpper : κ ≤ 2*P := (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hεr := inverse_square_le_morse_phase_radius hP1 hr.le hκUpper hScale
  have hCenter : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r :=
    hDistance.trans ((eight_count_polynomial_window_le_inverse_square hP1).trans hεr)
  have hLocalCore : 10*r ≤ v₁/12800 := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ 10*r) (by positivity : 0 ≤ v₁/12800)).mp
    apply (mul_le_mul_iff_left₀ hκ).mp
    change 100*(P^2)⁻¹ ≤ κ*(v₁/12800)^2/2 at hCore
    nlinarith only [hCore,hScale]
  have hIm := (Complex.abs_im_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)).trans hCenter
  have hIm' : |v₂-v₁| ≤ r := by simpa [stieltjesSpectralPoint] using hIm
  have hHeights : v₁ ≤ 2*v₂ := by
    have hLower := (abs_le.mp hIm').1
    linarith only [hLower,hLocalCore,hv₁]
  have hCoreRight : v₁/12800 ≤ v₂/6400 := by linarith only [hHeights]
  refine ⟨{
    leftChart := G₁
    rightChart := G₂
    leftDirection := d
    rightDirection := e
    coefficient := κ
    radius := r
    left_map := hG₁
    right_map := hG₂
    left_source := hSrc₁
    right_source := hSrc₂
    left_target := hTarget₁
    right_target := hTarget₂
    left_unit := hd
    directions_near := hNear
    right_norm := he
    coefficient_eq := rfl
    coefficient_pos := hκ
    left_hessian := hD
    right_hessian := hE
    radius_eq := rfl
    radius_pos := hr
    scale := hScale
    local_left := hLocalCore.trans (by linarith only [hv₁])
    local_right := hLocalCore.trans hCoreRight
    centers := hCenter.trans (by linarith only [hr])
    core_cutoff := hCore
    local_in_core := hLocalCore
    core_right := hCoreRight }⟩

set_option maxHeartbeats 1000000 in
theorem exists_dysonLocalFarMorseFrames_of_halfPhase_window {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹) :
    ∃ _F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P,
      ∃ _R : DysonLocalFarMorseFrame x t u₂ v₂ u₁ v₁ P,
        |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
        |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨hBand₁,hBand₂,hPoint⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hInv hab ha hb
  have hShift' : |a-b|=(10000*P^10)⁻¹ := by rwa [abs_sub_comm]
  rw [hShift'] at hPoint
  have hDistance : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*P*(10000*P^10)⁻¹ := by
    simpa only [norm_sub_rev] using hPoint
  obtain ⟨G₁,G₂,d,e,hG₁,hG₂,hSrc₁,hSrc₂,hTarget₁,hTarget₂,hd,hNear,he,hD,hE,hCore,-⟩ :=
    exists_dysonMorse_local_core_from_halfPhase_window x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂
      hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
  obtain ⟨F⟩ := exists_dysonLocalFarMorseFrame_of_core x ht hv₁ hMass₁ hP hInv
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ d e hd hNear he hD hE hCore hDistance
  obtain ⟨G₁',G₂',d',e',hG₁',hG₂',hSrc₁',hSrc₂',hTarget₁',hTarget₂',hd',hNear',he',hD',hE',hCore',-⟩ :=
    exists_dysonMorse_reverse_local_core_from_halfPhase_window x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂
      hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
  obtain ⟨R⟩ := exists_dysonLocalFarMorseFrame_of_core x ht hv₂ hMass₂ hP hInv
    G₁' G₂' hG₁' hG₂' hSrc₁' hSrc₂' hTarget₁' hTarget₂' d' e' hd' hNear' he' hD' hE' hCore' hPoint
  exact ⟨F,R,hBand₁,hBand₂⟩

end
end AggarwalHuang
