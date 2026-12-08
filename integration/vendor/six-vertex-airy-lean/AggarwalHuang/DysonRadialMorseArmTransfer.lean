import AggarwalHuang.DysonBandPhaseBranchMorseCoordinate
import AggarwalHuang.DysonRadialPhaseBranch
import AggarwalHuang.TwoParameterJacobian

/-! # Actual radial arms and their linear physical Morse coordinate -/
namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 1100000

theorem dysonHessian_norm_mul_direction_norm_sq {H e : ℂ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hDirection : H*e^2=(κ:ℂ)) :
    ‖H‖*‖e‖^2=κ := by
  have h := congrArg norm hDirection
  simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hκ] using h

theorem radial_morse_scaled_parameter_mem_Icc {H κ ρ r ε : ℝ} {e : ℂ}
    (hH : 0 < H) (hκ : 0 < κ) (hNorm : H*‖e‖^2=κ) (hρ : 0 ≤ ρ)
    (hPhase : H*r^2/2 ≤ κ*ρ^2/2) (hε : ε=1 ∨ ε= -1) :
    ε*r/‖e‖ ∈ Icc (-ρ) ρ := by
  have hePos : 0 < ‖e‖ := by
    by_contra h
    have hz : ‖e‖=0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    rw [hz] at hNorm
    nlinarith only [hNorm,hκ]
  have hSq : r^2 ≤ (‖e‖*ρ)^2 := by
    apply (mul_le_mul_iff_right₀ hH).mp
    rw [←hNorm] at hPhase
    nlinarith only [hPhase]
  have hAbs : |r| ≤ ‖e‖*ρ := (sq_le_sq₀ (abs_nonneg r) (mul_nonneg hePos.le hρ)).mp
    (by simpa only [sq_abs] using hSq)
  have hεAbs : |ε|=1 := by rcases hε with h|h <;> rw [h] <;> norm_num
  apply abs_le.mp
  rw [abs_div,abs_mul,hεAbs,one_mul,abs_of_pos hePos]
  exact (div_le_iff₀ hePos).mpr (by simpa only [mul_comm] using hAbs)

theorem exists_dyson_band_radial_arm_morse_coordinate {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v κ ρ Q α : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {e : ℂ}
    (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u v*e^2=(κ:ℂ))
    (he : ‖e‖ ≤ 8/7) (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400)
    (hQ : 0 < Q) (hQMax : Q ≤ κ*ρ^2/2) (hα : α=1 ∨ α= -1)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) :
    ∃ ε : ℝ,(ε=1 ∨ ε= -1) ∧ ∀ r : ℝ,0 < r →
      ‖dysonSaddleHessian x u v‖*r^2/2 ≤ Q →
      S (α*r)=dysonMorseRay G e (ε*r/‖e‖) := by
  let H := ‖dysonSaddleHessian x u v‖
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hNorm : H*‖e‖^2=κ := dysonHessian_norm_mul_direction_norm_sq hκ.le hDirection
  have hePos : 0 < ‖e‖ := by
    by_contra h
    have hz : ‖e‖=0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    rw [hz] at hNorm
    nlinarith only [hNorm,hκ]
  let T : ℝ → ℂ := fun r => S (α*r)
  have hT : Continuous T := hS.comp (continuous_const.mul continuous_id)
  have hαSq : α^2=1 := by rcases hα with h|h <;> rw [h] <;> norm_num
  have hPhaseT (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u v) x (T r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((H*r^2/2:ℝ):ℂ) := by
    simpa only [T,mul_pow,hαSq,one_mul,H] using hPhase (α*r)
  let W := dysonRadialPhaseBranch T hT H
  obtain ⟨hWU,hWP⟩ := dysonRadialPhaseBranch_properties x hv T hT (fun r => hUpper _) hPhaseT
  have hWP' (q : Ioi (0:ℝ)) :
      finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(1:ℂ) := by
    simpa only [mul_one] using hWP q
  obtain ⟨ε,hε,hRay⟩ := exists_dyson_band_phase_branch_morse_coordinate x ht hv hMass k hBand
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hG hSrc hTarget hκ
    (by simpa only [one_mul] using hDirection) he hρ hρMax hQ hQMax W hWU hWP'
  refine ⟨ε,hε,fun r hr hSmall => ?_⟩
  let q : Ioi (0:ℝ) := ⟨H*r^2/2,by change 0 < H*r^2/2;positivity⟩
  have hBind := hRay q hSmall
  have hAt : W q=T r := dysonRadialPhaseBranch_at_quadratic T hT hH hr
  rw [hAt] at hBind
  have hArg : 2*(H*r^2/2)/κ=(r/‖e‖)^2 := by
    rw [←hNorm]
    field_simp
  have hRoot : Real.sqrt (2*q.val/κ)=r/‖e‖ := by
    change Real.sqrt (2*(H*r^2/2)/κ)=r/‖e‖
    rw [hArg,Real.sqrt_sq (div_nonneg hr.le hePos.le)]
  rw [hRoot] at hBind
  simpa only [T,dysonMorseRay,mul_div_assoc] using hBind

section Linear
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem linear_second_coordinate_pullback_integrable_norm_le {c B : ℝ} (hc : c ≠ 0)
    {S T : Set (ℝ × ℝ)} (hS : MeasurableSet S) (F : ℝ × ℝ → 𝔼)
    (hF : IntegrableOn F T ((volume : Measure ℝ).prod volume))
    (hB : (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ B)
    (hMap : MapsTo (fun p : ℝ × ℝ => (p.1,c*p.2)) S T) :
    IntegrableOn (fun p : ℝ × ℝ => F (p.1,c*p.2)) S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,‖F (p.1,c*p.2)‖ ∂((volume : Measure ℝ).prod volume)) ≤ |c|⁻¹*B := by
  let Q : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,c*p.2)
  let D := twoParameterDerivative 1 c
  have hD (p : ℝ × ℝ) (hp : p ∈ S) : HasFDerivWithinAt Q D S p := by
    simpa only [Q,D,twoParameterDerivative,id_eq,mul_one,Prod.map_def,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
      (HasFDerivAt.prodMap p (hasDerivAt_id p.1).hasFDerivAt
        ((hasDerivAt_id p.2).const_mul c).hasFDerivAt).hasFDerivWithinAt (s:=S)
  have hInj : InjOn Q S := by
    intro p hp q hq heq
    dsimp only [Q] at heq
    have h1 := congrArg (fun z : ℝ × ℝ => z.1) heq
    have h2 := congrArg (fun z : ℝ × ℝ => z.2) heq
    exact Prod.ext h1 (mul_left_cancel₀ hc h2)
  have hSub : Q '' S ⊆ T := image_subset_iff.mpr hMap
  have hImage := hF.mono_set hSub
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod volume) hS hD hInj F).mp hImage
  change IntegrableOn (fun p => |D.toLinearMap.det| • F (Q p)) S _ at hI
  have hDet : D.toLinearMap.det=c := by simpa only [D,one_mul] using det_twoParameterDerivative 1 c
  rw [hDet] at hI
  have hAbs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hPull : IntegrableOn (fun p => F (Q p)) S ((volume : Measure ℝ).prod volume) := by
    have hUndo := hI.smul |c|⁻¹
    change Integrable (fun p => |c|⁻¹ • (|c| • F (Q p))) ((volume.prod volume).restrict S) at hUndo
    simpa only [IntegrableOn,smul_smul,inv_mul_cancel₀ hAbs,one_smul] using hUndo
  have hEq := integral_image_eq_integral_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod volume) hS hD hInj (fun p => ‖F p‖)
  change (∫ p in Q '' S,‖F p‖ ∂((volume : Measure ℝ).prod volume))=
    ∫ p in S,|D.toLinearMap.det| • ‖F (Q p)‖ ∂((volume : Measure ℝ).prod volume) at hEq
  rw [hDet,integral_smul] at hEq
  have hImageB : (∫ p in Q '' S,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ B :=
    (setIntegral_mono_set hF.norm (ae_of_all _ fun p => norm_nonneg (F p)) (ae_of_all _ fun _ hmem => hSub hmem)).trans hB
  refine ⟨hPull,?_⟩
  change (∫ p in S,‖F (Q p)‖ ∂((volume : Measure ℝ).prod volume)) ≤ _
  have hCancel : (∫ p in S,‖F (Q p)‖ ∂((volume : Measure ℝ).prod volume))=
      |c|⁻¹*(∫ p in Q '' S,‖F p‖ ∂((volume : Measure ℝ).prod volume)) := by
    rw [hEq,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hAbs,one_mul]
  rw [hCancel]
  exact mul_le_mul_of_nonneg_left hImageB (inv_nonneg.mpr (abs_nonneg c))

theorem morse_second_coordinate_pullback_integrable_norm_le_two
    {ε B : ℝ} {e : ℂ} (hε : ε=1 ∨ ε= -1) (he : e ≠ 0) (heNorm : ‖e‖ ≤ 2)
    {S T : Set (ℝ × ℝ)} (hS : MeasurableSet S) (F : ℝ × ℝ → 𝔼)
    (hF : IntegrableOn F T ((volume : Measure ℝ).prod volume))
    (hB : (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ B)
    (hMap : MapsTo (fun p : ℝ × ℝ => (p.1,ε*p.2/‖e‖)) S T) :
    IntegrableOn (fun p : ℝ × ℝ => F (p.1,ε*p.2/‖e‖)) S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,‖F (p.1,ε*p.2/‖e‖)‖ ∂((volume : Measure ℝ).prod volume)) ≤ 2*B := by
  have hεAbs : |ε|=1 := by rcases hε with h|h <;> rw [h] <;> norm_num
  have hεNe : ε ≠ 0 := by intro h; rw [h,abs_zero] at hεAbs; norm_num at hεAbs
  have heNe : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have hMap' : MapsTo (fun p : ℝ × ℝ => (p.1,(ε/‖e‖)*p.2)) S T := by
    simpa only [div_mul_eq_mul_div] using hMap
  obtain ⟨hI,hBound⟩ := linear_second_coordinate_pullback_integrable_norm_le
    (div_ne_zero hεNe heNe) hS F hF hB hMap'
  have hAbs : |ε/‖e‖|⁻¹=‖e‖ := by
    rw [abs_div,hεAbs,abs_of_nonneg (norm_nonneg e),one_div,inv_inv]
  rw [hAbs] at hBound
  have hB0 : 0 ≤ B := (integral_nonneg (fun p => norm_nonneg (F p))).trans hB
  refine ⟨?_,?_⟩
  · simpa only [div_mul_eq_mul_div] using hI
  · have h := hBound.trans (mul_le_mul_of_nonneg_right heNorm hB0)
    simpa only [div_mul_eq_mul_div] using h

end Linear
end
end AggarwalHuang
