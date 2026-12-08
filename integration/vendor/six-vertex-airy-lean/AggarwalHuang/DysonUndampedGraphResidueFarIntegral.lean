import AggarwalHuang.DysonUndampedCutFarGeometry
import AggarwalHuang.ExponentialCutoffLogPairMajorant
import AggarwalHuang.DysonBandGlobalSteepHeight
import AggarwalHuang.DysonSteepPhaseCycle

/-! # The actual undamped endpoint kernel on the far/far phase sector -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

def dysonUndampedGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s z₀ : ℂ) (p : ℝ×ℝ) : ℂ :=
  let w := positiveCurveExtension W s p.1
  let v := positiveCurveExtension Z s p.2
  (-(deriv (finiteDysonPhase t a x) w)⁻¹)*(deriv (finiteDysonPhase t a x) v)⁻¹*
    Complex.exp (finiteDysonPhase t a x w-finiteDysonPhase t a x v)*
    rationalArmLogCut w v z₀/(w-v)^2

theorem measurable_dysonUndampedGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s z₀ : ℂ) :
    Measurable (dysonUndampedGraphResiduePhaseKernel x t a W Z s z₀) := by
  have hW := measurable_positiveComplexCurveExtension W s
  have hZ := measurable_positiveComplexCurveExtension Z s
  have hD := measurable_deriv (finiteDysonPhase t a x)
  have hP := measurable_finiteDysonPhase x t a
  unfold dysonUndampedGraphResiduePhaseKernel rationalArmLogCut
  fun_prop

private theorem undamped_far_integral_log_budget {P : ℝ} (hP : 1000000 ≤ P) :
    160000000000000000*(dysonNearFarLogConstant P+2*dysonNearFarLogConstant P+30)^3*
      (1+|Real.log (100*(P^2)⁻¹)|)^4 ≤ 1000000000000000000000000000000000000*(Real.log P)^8 := by
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hL := dyson_log_two_le_log_count hP2
  have hL0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hQ : 0 < 100*(P^2)⁻¹ := by positivity
  have hQOne : 100*(P^2)⁻¹ ≤ 1 := by
    apply (mul_inv_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP,sq_nonneg (P-1000000)]
  have hLogQ : |Real.log (100*(P^2)⁻¹)| ≤ 2*Real.log P := by
    have hSmall : (P^2)⁻¹ ≤ 100*(P^2)⁻¹ := by
      have h := inv_nonneg.mpr (sq_nonneg P)
      linarith only [h]
    have h := Real.log_le_log (by positivity : 0 < (P^2)⁻¹) hSmall
    rw [Real.log_inv,Real.log_pow] at h
    rw [abs_of_nonpos (Real.log_nonpos hQ.le hQOne)]
    linarith only [h]
  obtain ⟨hC,hCB⟩ := dysonNearFarLogConstant_bounds hP2
  have hT0 : 0 ≤ dysonNearFarLogConstant P+2*dysonNearFarLogConstant P+30 := by linarith only [hC]
  have hTB : dysonNearFarLogConstant P+2*dysonNearFarLogConstant P+30 ≤ 30060*Real.log P := by
    linarith only [hCB,hL]
  have hB : 1+|Real.log (100*(P^2)⁻¹)| ≤ 4*Real.log P := by linarith only [hLogQ,hL]
  have hT3 := pow_le_pow_left₀ hT0 hTB 3
  have hB4 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log (100*(P^2)⁻¹)|) hB 4
  have hProd := mul_le_mul hT3 hB4
    (by positivity : 0 ≤ (1+|Real.log (100*(P^2)⁻¹)|)^4) (by positivity : 0 ≤ (30060*Real.log P)^3)
  have hScale := mul_le_mul_of_nonneg_left hProd (by norm_num : (0:ℝ) ≤ 160000000000000000)
  have hL7 : (Real.log P)^7 ≤ 2*(Real.log P)^8 := by
    have h := mul_le_mul_of_nonneg_right hL (pow_nonneg hL0 7)
    nlinarith only [h]
  have hPow : 0 ≤ (Real.log P)^8 := pow_nonneg hL0 8
  nlinarith only [hScale,hL7,hPow]

theorem dyson_undamped_graph_residue_far_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) :
    let F := dysonUndampedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁) W Z
      (stieltjesSpectralPoint u₁ v₁) z₀
    let μ := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
    Integrable F (μ.prod μ) ∧ (∫ p,‖F p‖ ∂μ.prod μ) ≤
      1000000000000000000000000000000000000*(Real.log P)^8 := by
  intro F μ
  let Q := 100*(P^2)⁻¹
  let C := dysonNearFarLogConstant P
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hQOne : Q ≤ 1 := by
    dsimp only [Q]
    apply (mul_inv_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP,sq_nonneg (P-1000000)]
  have hC : 0 ≤ C := le_trans (by norm_num : (0:ℝ) ≤ 11)
    (dysonNearFarLogConstant_bounds (show 2 ≤ P by linarith only [hP])).1
  have hWPhase' : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    intro q
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,sub_eq_add_neg] using hWPhase q
  have hZPhase' : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)*((1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_one,mul_one] using hZPhase
  have hWHeight (q : Ioi (0:ℝ)) : Real.sqrt t/8*Real.exp (-4*q.val) ≤ (W q).im := by
    have h := dyson_band_global_steep_branch_height_lower_bound x ht hv₁ hMass₁ k₁
      (hBand₁.trans (by norm_num)) (Or.inr rfl) W hWUpper hWPhase' hWEndpoint q
    have hPos : 0 ≤ Real.sqrt t*Real.exp (-4*q.val) := by positivity
    nlinarith only [h,hPos]
  have hZHeight (q : Ioi (0:ℝ)) : Real.sqrt t/8*Real.exp (-4*q.val) ≤ (Z q).im := by
    have h := dyson_band_global_steep_branch_height_lower_bound x ht hv₁ hMass₁ k₁
      (hBand₁.trans (by norm_num)) (Or.inl rfl) Z hZUpper hZPhase' hZEndpoint q
    have hPos : 0 ≤ Real.sqrt t*Real.exp (-4*q.val) := by positivity
    nlinarith only [h,hPos]
  have hMeas : Measurable F := measurable_dysonUndampedGraphResiduePhaseKernel x t _ W Z _ z₀
  have hBound (p : ℝ×ℝ) (hp : p ∈ Ioi Q ×ˢ Ioi Q) :
      ‖F p‖ ≤ 64*exponentialCutoffPoleWeight p.1*exponentialCutoffPoleWeight p.2*
        (1+(C+11*(p.1+p.2))^2)*
        (2*C+11*(p.1+p.2)+|Real.log (|p.1-0|)|+|Real.log (|p.2-0|)|) := by
    let q : Ioi (0:ℝ) := ⟨p.1,hQ.trans hp.1⟩
    let r : Ioi (0:ℝ) := ⟨p.2,hQ.trans hp.2⟩
    have hGeom := dyson_undamped_cut_far_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift hp.1.le hp.2.le (hWUpper q) (hZUpper r) hz₀
      (hWPhase q) (hZPhase r) hZ₀ (hWHeight q) (hZHeight r)
    have hReal : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)-
        finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r)).re= -p.1-p.2 := by
      rw [hWPhase,hZPhase]
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
      ring
    have hNorm : ‖F p‖=Real.exp (-p.1-p.2)*
        (‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) (W q))⁻¹‖*
         ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) (Z r))⁻¹‖/‖W q-Z r‖^2)*
        ‖rationalArmLogCut (W q) (Z r) z₀‖ := by
      dsimp only [F,dysonUndampedGraphResiduePhaseKernel]
      rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop]
      simp only [norm_div,norm_mul,norm_neg,norm_inv,norm_pow,Complex.norm_exp]
      rw [hReal]
      ring
    rw [hNorm]
    have hq0 : 0 < p.1 := q.prop
    have hr0 : 0 < p.2 := r.prop
    have hMultiply := mul_le_mul hGeom.2 hGeom.1 (norm_nonneg (rationalArmLogCut (W q) (Z r) z₀))
      (by positivity : 0 ≤ 64*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2))
    have hExpMultiply := mul_le_mul_of_nonneg_left hMultiply (Real.exp_nonneg (-p.1-p.2))
    have hEq : Real.exp (-p.1-p.2)*(64*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2)*
        (2*C+11*(p.1+p.2)))=
        64*exponentialCutoffPoleWeight p.1*exponentialCutoffPoleWeight p.2*
          (1+(C+11*(p.1+p.2))^2)*(2*C+11*(p.1+p.2)) := by
      unfold exponentialCutoffPoleWeight
      rw [show -p.1-p.2= -p.1+(-p.2) by ring,Real.exp_add]
      ring
    change _ ≤ Real.exp (-p.1-p.2)*(64*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2)*
      (2*C+11*(p.1+p.2))) at hExpMultiply
    rw [hEq] at hExpMultiply
    rw [←mul_assoc] at hExpMultiply
    apply hExpMultiply.trans
    apply mul_le_mul_of_nonneg_left
    · linarith only [abs_nonneg (Real.log (|p.1-0|)),abs_nonneg (Real.log (|p.2-0|))]
    · unfold exponentialCutoffPoleWeight
      have hq0 : 0 < p.1 := q.prop
      have hr0 : 0 < p.2 := r.prop
      positivity
  obtain ⟨hI,hB⟩ := exponentialCutoff_log_pair_integrable_integral_norm_le hQ hQOne hC
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC) (Or.inl rfl) (Or.inl rfl) F hMeas.aestronglyMeasurable hBound
  exact ⟨hI,hB.trans (undamped_far_integral_log_budget hP)⟩

end
end AggarwalHuang
