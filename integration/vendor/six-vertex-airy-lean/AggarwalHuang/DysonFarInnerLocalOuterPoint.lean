import AggarwalHuang.DysonLocalAscentFarDescentPoint
import AggarwalHuang.DysonFarGraphResiduePointBound
import AggarwalHuang.DysonWindowGraphResidueAnalyticCore
import AggarwalHuang.DysonMorseGraphResiduePointData

/-! # The original GR factor with a far descent and two local ascents -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

def dysonFarInnerLocalOuterKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b cL : ℝ) (W : ℝ → ℂ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (eW f₁ f₂ : Bool) (p : ℝ×(ℝ×ℝ)) : ℂ :=
  let Z₁ := dysonMorseRay G₁ (I*d)
  let Z₂ := dysonMorseRay G₂ (I*e)
  dysonConjugateIf eW (-(deriv (finiteDysonPhase t a x) (W p.1))⁻¹)*
    dysonConjugateIf f₁ (deriv Z₁ p.2.1)*dysonConjugateIf f₂ (deriv Z₂ p.2.2)*
      dysonSignedOriginalGraphResiduePointKernel x G t a b cL (W p.1) (Z₁ p.2.1) (Z₂ p.2.2) eW f₁ f₂

theorem dyson_far_inner_local_outer_point_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P cL q p₁ p₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₂ v₂| ≤ P) (hb : |dysonGraphEdge t x u₁ v₁| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P) (G : VerticalGraph)
    (hEven : ∀ y,(G.path (-y)).re=(G.path y).re) (hLine : cL < -(3*P))
    (hp₁ : |p₁| ≤ 10*F.radius) (hp₂ : |p₂| ≤ 10*F.radius)
    {w : ℂ} (hFar : 100*(P^2)⁻¹ ≤ q)
    (hWPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q:ℂ))
    (hWHeight : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im) (eW f₁ f₂ : Bool) :
    let Z₁ := dysonMorseRay F.leftChart (I*F.leftDirection)
    let Z₂ := dysonMorseRay F.rightChart (I*F.rightDirection)
    let K := dysonConjugateIf eW (-(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) w)⁻¹)*
      dysonConjugateIf f₁ (deriv Z₁ p₁)*dysonConjugateIf f₂ (deriv Z₂ p₂)*
        dysonSignedOriginalGraphResiduePointKernel x G t (dysonGraphEdge t x u₂ v₂)
          (dysonGraphEdge t x u₁ v₁) cL w (Z₁ p₁) (Z₂ p₂) eW f₁ f₂
    ‖K‖ ≤ (300000000000*(Real.log P)^2/F.radius)*halfExponentialQuarticPoleWeight q*
      (1000/F.radius+3*graphCutPoleWeight G (Z₁ p₁) (Z₂ p₂)) := by
  intro Z₁ Z₂ K
  let r := F.radius
  let ρ := 10*r
  let κ := F.coefficient
  let a := dysonGraphEdge t x u₂ v₂
  let b := dysonGraphEdge t x u₁ v₁
  let V := ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖
  let D₁ := ‖w-Z₁ p₁‖
  let D₂ := ‖w-Z₂ p₂‖
  let R := 24*‖dysonSaddleHessian x u₁ v₁‖*ρ+4/ρ+3*graphCutPoleWeight G (Z₁ p₁) (Z₂ p₂)
  have hr : 0 < r := F.radius_pos
  have hκ : 0 < κ := F.coefficient_pos
  have hρ : 0 < ρ := by dsimp only [ρ];positivity
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hPsmall : 100000 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hq : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hFar
  have hw : 0 < w.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*q)).trans_le hWHeight
  have hdU : ‖F.leftDirection‖ ≤ (8/7:ℝ) := by rw [F.left_unit];norm_num
  have hId : ‖I*F.leftDirection‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIe : ‖I*F.rightDirection‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using F.right_norm
  have hIdL : (6/7:ℝ) ≤ ‖I*F.leftDirection‖ := by rw [norm_mul,norm_I,F.left_unit];norm_num
  have hIeL : (6/7:ℝ) ≤ ‖I*F.rightDirection‖ := by
    simpa only [norm_mul,norm_I,one_mul] using norm_direction_lower_of_near_unit F.left_unit F.directions_near
  have hAsc₁ : dysonSaddleHessian x u₁ v₁*(I*F.leftDirection)^2=(κ:ℂ) := by
    rw [mul_pow,I_sq,show dysonSaddleHessian x u₁ v₁*((-1)*F.leftDirection^2)=
      -(dysonSaddleHessian x u₁ v₁*F.leftDirection^2) by ring,F.left_hessian,neg_neg]
  have hAsc₂ : dysonSaddleHessian x u₂ v₂*(I*F.rightDirection)^2=(κ:ℂ) := by
    rw [mul_pow,I_sq,show dysonSaddleHessian x u₂ v₂*((-1)*F.rightDirection^2)=
      -(dysonSaddleHessian x u₂ v₂*F.rightDirection^2) by ring,F.right_hessian,neg_neg]
  have hFar₁ := dysonMorse_local_ascent_far_descent_gaussian_point x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    (hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) hBand₂ hPsmall hN hT hInv hA hAP hX hb ha hShift
    F.leftChart F.left_map F.left_source F.left_target (I*F.leftDirection) hIdL hId hr hp₁ F.local_left
    F.coefficient_pos hAsc₁ F.scale w hFar hWPhase hWHeight
  have hFar₂ := dysonMorse_local_ascent_far_descent_gaussian_point x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂
    (hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) hBand₂ hPsmall hN hT hInv hA hAP hX ha ha
    (by simp only [sub_self,abs_zero];positivity) F.rightChart F.right_map F.right_source F.right_target
    (I*F.rightDirection) hIeL hIe hr hp₂ F.local_right F.coefficient_pos hAsc₂ F.scale w hFar hWPhase hWHeight
  have hN₁ : w ≠ Z₁ p₁ := by
    apply Ne.symm
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp hFar₁.1.ne')
  have hN₂ : w ≠ Z₂ p₂ := by
    apply Ne.symm
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp hFar₂.1.ne')
  have hPair : Real.exp (-q/2)*V*(D₁⁻¹*D₂⁻¹) ≤
      (3200000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q := by
    have hAM := reciprocal_pair_le_half_sum_squares (a:=D₁) (b:=D₂)
    have h := mul_le_mul_of_nonneg_left hAM (by dsimp only [V];positivity : 0 ≤ Real.exp (-q/2)*V)
    have h1 : Real.exp (-q/2)*V*(D₁⁻¹^2) ≤ (3200000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q := by
      simpa only [D₁,V,a,Z₁,norm_sub_rev,div_eq_mul_inv,inv_pow,dysonMorseRay] using hFar₁.2
    have h2 : Real.exp (-q/2)*V*(D₂⁻¹^2) ≤ (3200000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q := by
      simpa only [D₂,V,a,Z₂,norm_sub_rev,div_eq_mul_inv,inv_pow,dysonMorseRay] using hFar₂.2
    nlinarith only [h,h1,h2]
  have hReverse : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ ρ := by
    simpa only [norm_sub_rev,ρ,r] using F.centers
  obtain ⟨hBudget₁,hBudget₂⟩ := dysonLocalFarMorseFrame_analytic_phase_budgets x hP F
  have hData := dysonMorse_graph_residue_local_point_data x ht hv₂ hv₁ hMass₂ hMass₁
    F.rightChart F.leftChart F.right_map F.left_map F.right_source F.left_source F.right_target F.left_target
    F.right_norm hdU hρ F.local_right F.local_left hReverse hBudget₂ hBudget₁
    (0,(p₁,p₂)) ⟨⟨neg_nonpos.mpr hρ.le,hρ.le⟩,abs_le.mp hp₁,abs_le.mp hp₂⟩
  have hZ₁Height : ρ ≤ (Z₁ p₁).im := hData.1.2.1
  have hZ₂Height : ρ ≤ (Z₂ p₂).im := hData.1.2.2
  have hDD : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b (Z₁ p₁) (Z₂ p₂)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (Z₁ p₁)‖ ≤
        24*‖dysonSaddleHessian x u₁ v₁‖*ρ := hData.2.2.1
  have hB : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (Z₂ p₂)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (Z₁ p₁)‖ ≤ 3 := hData.2.2.2.1
  have hZ₂Phase := dysonMorseRay_phase_eq x ht hv₂ hMass₂ F.rightChart F.right_map F.right_source F.right_target
    hIe F.local_right hp₂
  rw [hAsc₂] at hZ₂Phase
  have hZ₂PhaseReal : finiteDysonPhase t a x (Z₂ p₂)-
      finiteDysonPhase t a x (stieltjesSpectralPoint u₂ v₂)=((κ*p₂^2/2:ℝ):ℂ) := by
    dsimp only [a,Z₂]
    push_cast
    exact hZ₂Phase
  have hZ₂Real : (finiteDysonPhase t a x (stieltjesSpectralPoint u₂ v₂)).re ≤
      (finiteDysonPhase t a x (Z₂ p₂)).re := by
    have h := congrArg Complex.re hZ₂PhaseReal
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    have hPos : 0 ≤ κ*p₂^2/2 := by positivity
    linarith only [h,hPos]
  have hAdecay : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (Z₂ p₂)‖ ≤ Real.exp (-q/2) := by
    rw [norm_div,norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t a hw,
      norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t a (hρ.trans_le hZ₂Height),←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hW := congrArg Complex.re hWPhase
    simp only [Complex.sub_re,Complex.ofReal_re] at hW
    change (finiteDysonPhase t a x w).re=(finiteDysonPhase t a x (stieltjesSpectralPoint u₂ v₂)).re-q at hW
    linarith only [hW,hZ₂Real,hq]
  have hNorm₁ := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ F.leftChart F.left_map F.left_source F.left_target
    hId F.local_left hp₁
  have hNorm₂ := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ F.rightChart F.right_map F.right_source F.right_target
    hIe F.local_right hp₂
  have hL₁ : cL < (Z₁ p₁).re := by
    have hS := norm_dysonSaddle_le_two_commonCap x ht hv₁ hMass₁ hX hP0.le hN hT hAP
    have hV := dysonSaddle_height_le_commonCap x ht hv₁ hMass₁ hP0.le hN hT
    have hTri := norm_sub_le_norm_sub_add_norm_sub (Z₁ p₁) (stieltjesSpectralPoint u₁ v₁) 0
    have hRe := Complex.abs_re_le_norm (Z₁ p₁)
    simp only [sub_zero] at hTri
    change ‖Z₁ p₁-stieltjesSpectralPoint u₁ v₁‖ ≤ (16/7:ℝ)*ρ at hNorm₁
    have hS' : ‖stieltjesSpectralPoint u₁ v₁‖ ≤ 2*P := hS
    have hLocal : ρ ≤ v₁/6400 := F.local_left
    linarith only [hLine,hS',hTri,hRe,(abs_le.mp hRe).1,hNorm₁,hLocal,hV,hv₁]
  have hL₂ : cL < (Z₂ p₂).re := by
    have hS := norm_dysonSaddle_le_two_commonCap x ht hv₂ hMass₂ hX hP0.le hN hT hAP
    have hV := dysonSaddle_height_le_commonCap x ht hv₂ hMass₂ hP0.le hN hT
    have hTri := norm_sub_le_norm_sub_add_norm_sub (Z₂ p₂) (stieltjesSpectralPoint u₂ v₂) 0
    have hRe := Complex.abs_re_le_norm (Z₂ p₂)
    simp only [sub_zero] at hTri
    change ‖Z₂ p₂-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*ρ at hNorm₂
    have hS' : ‖stieltjesSpectralPoint u₂ v₂‖ ≤ 2*P := hS
    have hLocal : ρ ≤ v₂/6400 := F.local_right
    linarith only [hLine,hS',hTri,hRe,(abs_le.mp hRe).1,hNorm₂,hLocal,hV,hv₂]
  have hPoint := norm_signed_original_graph_residue_point_le_outer_bound x G hEven t a b cL hρ
    hw.le hZ₁Height hZ₂Height hN₁ hN₂ hL₁ hL₂ hAdecay hDD hB eW f₁ f₂
  have hVel : ‖dysonConjugateIf eW (-(deriv (finiteDysonPhase t a x) w)⁻¹)*
      dysonConjugateIf f₁ (deriv Z₁ p₁)*dysonConjugateIf f₂ (deriv Z₂ p₂)‖ ≤ 9*V := by
    obtain ⟨D₁,hD₁,hD₁B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ F.leftChart F.left_map F.left_source
      F.left_target hId F.local_left hp₁
    obtain ⟨D₂,hD₂,hD₂B⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ F.rightChart F.right_map F.right_source
      F.right_target hIe F.local_right hp₂
    rw [norm_mul,norm_mul,norm_dysonConjugateIf,norm_dysonConjugateIf,norm_dysonConjugateIf,norm_neg,hD₁.deriv,hD₂.deriv]
    have h := mul_le_mul hD₁B hD₂B (norm_nonneg D₂) (by norm_num : (0:ℝ) ≤ 3)
    have h' := mul_le_mul_of_nonneg_left h (by dsimp only [V];positivity : 0 ≤ V)
    convert h' using 1 <;> dsimp only [V] <;> ring
  have hRnonneg : 0 ≤ R := by
    have hJ := graphCutPoleWeight_nonneg G (Z₁ p₁) (Z₂ p₂)
    dsimp only [R]
    positivity
  have hRbound : R ≤ 1000/r+3*graphCutPoleWeight G (Z₁ p₁) (Z₂ p₂) := by
    have hScale := F.scale
    have hκeq := F.coefficient_eq
    have hBase : 24*‖dysonSaddleHessian x u₁ v₁‖*ρ+4/ρ ≤ 1000/r := by
      apply (le_div_iff₀ hr).mpr
      rw [←hκeq]
      dsimp only [ρ,κ] at hScale ⊢
      have hCancel : 4/(10*r)*r=(2/5:ℝ) := by field_simp;ring
      nlinarith only [hScale,hε1,hCancel]
    dsimp only [R]
    linarith only [hBase]
  have hPoint' : ‖K‖ ≤ 2*Real.pi*9*(Real.exp (-q/2)*V*(D₁⁻¹*D₂⁻¹))*R := by
    have h := mul_le_mul hVel hPoint (norm_nonneg _) (by dsimp only [V];positivity : 0 ≤ 9*V)
    rw [←norm_mul] at h
    change ‖K‖ ≤ _ at h
    exact h.trans_eq (by dsimp only [D₁,D₂,R];ring)
  have hPi : 2*Real.pi*9 ≤ 72 := by linarith only [Real.pi_lt_four]
  calc
    _ ≤ 72*((3200000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q)*R :=
      hPoint'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hPi hPair (by dsimp only [V,D₁,D₂];positivity) (by norm_num)) hRnonneg)
    _ ≤ 72*((3200000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q)*
        (1000/r+3*graphCutPoleWeight G (Z₁ p₁) (Z₂ p₂)) :=
      mul_le_mul_of_nonneg_left hRbound (by have hQ := halfExponentialQuarticPoleWeight_nonneg hq.le;positivity)
    _ ≤ _ := by
      have hR' : 0 ≤ (Real.log P)^2/r*halfExponentialQuarticPoleWeight q*
          (1000/r+3*graphCutPoleWeight G (Z₁ p₁) (Z₂ p₂)) := by
        have hQ := halfExponentialQuarticPoleWeight_nonneg hq.le
        have hJ := graphCutPoleWeight_nonneg G (Z₁ p₁) (Z₂ p₂)
        positivity
      convert mul_le_mul_of_nonneg_right (by norm_num : (72:ℝ)*3200000000 ≤ 300000000000) hR' using 1 <;> ring

end
end AggarwalHuang
