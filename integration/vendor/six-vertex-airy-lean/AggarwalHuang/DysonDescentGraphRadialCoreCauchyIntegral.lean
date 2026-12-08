import AggarwalHuang.DysonDescentGraphMorseCauchyIntegral
import AggarwalHuang.VerticalGraphCompactComplementPoleBound
import AggarwalHuang.DysonRadialMorseArmTransfer

/-! # A genuine native radial core has integrable local descent-graph Cauchy kernel -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonDescentGraphPhaseData.integrable_radial_core_height_image_cauchy {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁) (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    {K : ℝ} (hK : 0 < K) (hDirection : dysonSaddleHessian x u₁ v₁*d^2=(-K:ℂ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (k₂ : ℕ)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2)
    (hDirection₂ : dysonSaddleHessian x u₂ v₂*(I*e)^2=(K:ℂ))
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    {R : ℝ} (hR : 0 < R) (hSmall : ‖dysonSaddleHessian x u₂ v₂‖*R^2/2 ≤ K*ρ^2/2) :
    let h := fun p : ℝ => (dysonMorseRay G₁ d p).im
    IntegrableOn (fun p : ℝ×ℝ => ‖D.graph.path p.1-S p.2‖⁻¹)
      ((h '' Ioo (-ρ) ρ) ×ˢ Icc (-R) R) ((volume : Measure ℝ).prod volume) := by
  intro h
  let O := h '' Ioo (-ρ) ρ
  let Z := dysonMorseRay G₂ (I*e)
  let F := fun p : ℝ×ℝ => ‖D.graph.path p.1-Z p.2‖⁻¹
  let N := fun p : ℝ×ℝ => ‖D.graph.path p.1-S p.2‖⁻¹
  let H := ‖dysonSaddleHessian x u₂ v₂‖
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hNorm : H*‖I*e‖^2=K := dysonHessian_norm_mul_direction_norm_sq hK.le hDirection₂
  have hIe0 : I*e ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hNorm
    nlinarith only [hNorm,hK]
  have hC : ContinuousOn h (Icc (-ρ) ρ) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      (show ‖d‖ ≤ (8/7:ℝ) by rw [hd];norm_num) hρ₁ id continuous_id (fun _ hp => abs_le.mpr hp))
  have hInj := D.injOn_morseRay_height k₁ hBand₁ hG₁ hSrc₁ hTarget₁ hK hDirection
    (show ‖d‖ ≤ (8/7:ℝ) by rw [hd];norm_num) hρ hρ₁
  have hO : IsOpen O := isOpen_image_Ioo_of_continuousOn_injOn_Icc (neg_le_self hρ.le) hC hInj
  have hFI : IntegrableOn F (O ×ˢ Icc (-ρ) ρ) ((volume : Measure ℝ).prod volume) :=
    D.integrable_morse_height_image_cauchy x ht hv₁ hv₂ hMass₁ hMass₂ k₁ hBand₁
      G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hK hDirection hρ hρ₁ hρ₂ hCenters
  have hCoreSmall (r : ℝ) (hr : |r| ≤ R) : H*r^2/2 ≤ K*ρ^2/2 := by
    have hSq := (sq_le_sq₀ (abs_nonneg r) hR.le).mpr hr
    rw [sq_abs] at hSq
    have h := mul_le_mul_of_nonneg_left hSq hH.le
    exact (show H*r^2/2 ≤ H*R^2/2 by linarith only [h]).trans hSmall
  let arm := fun α : ℝ => {r : ℝ | 0 < α*r ∧ α*r ≤ R}
  have hArm (α : ℝ) (hα : α=1 ∨ α= -1) :
      IntegrableOn N (O ×ˢ arm α) ((volume : Measure ℝ).prod volume) := by
    have hαSq : α^2=1 := by rcases hα with rfl|rfl <;> norm_num
    have hαAbs : |α|=1 := by rcases hα with rfl|rfl <;> norm_num
    obtain ⟨ε,hε,hAt⟩ := exists_dyson_band_radial_arm_morse_coordinate x ht hv₂ hMass₂ k₂ hBand₂
      hG₂ hSrc₂ hTarget₂ hK hDirection₂ hIe hρ.le hρ₂
      (show 0 < K*ρ^2/2 by positivity) (le_refl _) hα S hS hUpper hPhase
    have hεα : ε*α=1 ∨ ε*α= -1 := by
      rcases hε with rfl|rfl <;> rcases hα with rfl|rfl <;> norm_num
    have hArmMeas : MeasurableSet (arm α) := by
      change MeasurableSet ({r : ℝ | 0 < α*r} ∩ {r : ℝ | α*r ≤ R})
      have hMul : Measurable (fun r : ℝ => α*r) := measurable_const.mul measurable_id
      exact (measurableSet_lt measurable_const hMul).inter (measurableSet_le hMul measurable_const)
    have hAbs (r : ℝ) (hr : r ∈ arm α) : |r| ≤ R := by
      have h : |α*r| ≤ R := by rw [abs_of_pos hr.1];exact hr.2
      simpa only [abs_mul,hαAbs,one_mul] using h
    have hMap : MapsTo (fun p : ℝ×ℝ => (p.1,(ε*α)*p.2/‖I*e‖)) (O ×ˢ arm α) (O ×ˢ Icc (-ρ) ρ) := by
      intro p hp
      exact ⟨hp.1,radial_morse_scaled_parameter_mem_Icc hH hK hNorm hρ.le (hCoreSmall p.2 (hAbs p.2 hp.2)) hεα⟩
    obtain ⟨hPull,_⟩ := morse_second_coordinate_pullback_integrable_norm_le_two hεα hIe0
      (hIe.trans (by norm_num)) (hO.measurableSet.prod hArmMeas) F hFI (le_refl _) hMap
    apply hPull.congr
    filter_upwards [ae_restrict_mem (hO.measurableSet.prod hArmMeas)] with p hp
    have hBind := hAt (α*p.2) hp.2.1 (hCoreSmall (α*p.2) (by rw [abs_mul,hαAbs,one_mul];exact hAbs p.2 hp.2))
    have hArg : α*(α*p.2)=p.2 := by
      calc
        _ = α^2*p.2 := by ring
        _ = _ := by rw [hαSq,one_mul]
    rw [hArg] at hBind
    dsimp only [F,N,Z]
    rw [hBind]
    simp only [mul_assoc]
  have hAxis : IntegrableOn N (O ×ˢ ({0}:Set ℝ)) ((volume : Measure ℝ).prod volume) := by
    apply IntegrableOn.of_measure_zero
    rw [Measure.prod_prod]
    simp
  have hUnion := ((hArm 1 (Or.inl rfl)).union (hArm (-1) (Or.inr rfl))).union hAxis
  apply hUnion.mono_set
  rintro ⟨y,r⟩ ⟨hy,hr⟩
  by_cases hz : r=0
  · exact Or.inr ⟨hy,hz⟩
  · left
    rcases lt_or_gt_of_ne hz with hn|hp
    · right
      refine ⟨hy,?_,?_⟩
      · change 0 < -1*r
        linarith only [hn]
      · change -1*r ≤ R
        linarith only [hr.1]
    · left
      refine ⟨hy,?_⟩
      change 0 < (1 : ℝ)*r ∧ (1 : ℝ)*r ≤ R
      simpa only [one_mul] using And.intro hp hr.2

end
end AggarwalHuang
