import AggarwalHuang.DysonOppositeCapCrossAlgebra
import AggarwalHuang.DysonFarStripGaussianDecay
import AggarwalHuang.GaussianGraphTwoExteriorPoles

/-! # Source-derived Gaussian decay for the two opposite closing strips -/
namespace AggarwalHuang
open Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000

theorem norm_dyson_combined_cross_opposite_caps_le {n : ℕ}
    (x : Fin n → ℝ) {t a b L A : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hL : 4 ≤ L) (ha : 2*|a| ≤ L) (hb : 2*|b| ≤ L)
    (hSource : ∀ i,|x i| ≤ A) (hA : A+1 ≤ L)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB) (hGraphs : max (BA+1) (BB+1) ≤ L)
    (cR cL : ℝ) (z₁ z₂ : ℂ) (forward : Bool)
    (hOpp : if forward then z₁.re ≤ -L ∧ L ≤ z₂.re else L ≤ z₁.re ∧ z₂.re ≤ -L)
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR)
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (hY₁ : |z₁.im| ≤ 1) (hY₂ : |z₂.im| ≤ 1) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let NA := ∫ y,‖GA.velocity y*Fa (GA.path y)‖
    let NB := ∫ y,‖GB.velocity y*Fb (GB.path y)‖
    ‖dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂‖ ≤
      C*(NA+NB)*Real.exp (-L^2/(16*t)) := by
  intro Fa Fb C NA NB
  let Ja := gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂
  let Jb := gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂
  let E := Real.exp (-L^2/(16*t))
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hFar : L ≤ |z₁.re| ∧ L ≤ |z₂.re| := by
    cases forward <;> simp only [Bool.false_eq_true,if_false,if_true] at hOpp
    · exact ⟨hOpp.1.trans (le_abs_self _),by linarith only [hOpp.2,neg_le_abs z₂.re]⟩
    · exact ⟨by linarith only [hOpp.1,neg_le_abs z₁.re],hOpp.2.trans (le_abs_self _)⟩
  have hDistance : 1 ≤ ‖z₁-z₂‖ := by
    cases forward <;> simp only [Bool.false_eq_true,if_false,if_true] at hOpp
    · have h := Complex.re_le_norm (z₁-z₂)
      simp only [Complex.sub_re] at h
      linarith only [h,hOpp.1,hOpp.2,hL]
    · have h := Complex.re_le_norm (z₂-z₁)
      rw [norm_sub_rev] at h
      simp only [Complex.sub_re] at h
      linarith only [h,hOpp.1,hOpp.2,hL]
  have hNe : z₁ ≠ z₂ := by
    intro he
    rw [he,sub_self,norm_zero] at hDistance
    linarith only [hDistance]
  have hNodes (z : ℂ) (hz : L ≤ |z.re|) : ∀ i,z ≠ (x i:ℂ) := by
    intro i he
    have h := congrArg Complex.re he
    simp only [Complex.ofReal_re] at h
    rw [h] at hz
    linarith only [hz,hSource i,hA]
  have hNA : 0 ≤ NA := integral_nonneg (fun _ => norm_nonneg _)
  have hNB : 0 ≤ NB := integral_nonneg (fun _ => norm_nonneg _)
  have hJa : ‖Ja‖ ≤ NA :=
    (norm_integral_le_integral_norm _).trans (GA.gaussian_twoPole_exterior_integrable_integral_norm_le
      hBA hVA hMA (dysonStartingPolynomial x) ht a z₁ z₂
      (((le_max_left _ _).trans hGraphs).trans hFar.1)
      (((le_max_left _ _).trans hGraphs).trans hFar.2)).2
  have hJb : ‖Jb‖ ≤ NB :=
    (norm_integral_le_integral_norm _).trans (GB.gaussian_twoPole_exterior_integrable_integral_norm_le
      hBB hVB hMB (dysonStartingPolynomial x) ht b z₁ z₂
      (((le_max_right _ _).trans hGraphs).trans hFar.1)
      (((le_max_right _ _).trans hGraphs).trans hFar.2)).2
  have hInverse (z : ℂ) (hz : L ≤ |z.re|) (hy : |z.im| ≤ 1)
      (obs : ℝ) (hObs : 2*|obs| ≤ L) :
      ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t obs z)⁻¹‖ ≤ E := by
    have hZ : verticalLinePoint z.re z.im=z := by
      apply Complex.ext <;> simp only [verticalLinePoint_re,verticalLinePoint_im]
    have h := norm_inverse_gaussian_dyson_far_vertical_strip_le x ht obs z.re A z.im
      hSource (hA.trans hz) (hObs.trans hz) (hL.trans hz) hy
    rw [hZ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hSq := pow_le_pow_left₀ hL0 hz 2
    rw [sq_abs] at hSq
    have hDiv := div_le_div_of_nonneg_right hSq (by positivity : 0 ≤ 16*t)
    simpa only [neg_div] using neg_le_neg hDiv
  have hIa : ‖(Fa z₂)⁻¹‖ ≤ E := hInverse z₂ hFar.2 hY₂ a ha
  have hIb : ‖(Fb z₁)⁻¹‖ ≤ E := hInverse z₁ hFar.1 hY₁ b hb
  have hCoeff : ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2/(z₁-z₂)‖ ≤ C := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hDistance
  have hCoeffNeg : ‖-(2*Real.pi*I:ℂ)*(t:ℂ)^2/(z₁-z₂)‖ ≤ C := by
    simpa only [norm_div,norm_mul,norm_neg] using hCoeff
  have hBound (c R₁ R₂ I₁ I₂ : ℂ) (hc : ‖c‖ ≤ C)
      (hR₁ : ‖R₁‖ ≤ 1) (hR₂ : ‖R₂‖ ≤ 1) (hI₁ : ‖I₁‖ ≤ E) (hI₂ : ‖I₂‖ ≤ E) :
      ‖c*(Ja*R₁*I₁+Jb*R₂*I₂)‖ ≤ C*(NA+NB)*E := by
    have hTerm₁ : ‖Ja*R₁*I₁‖ ≤ NA*E := by
      rw [norm_mul,norm_mul]
      have h := mul_le_mul (mul_le_mul hJa hR₁ (norm_nonneg _) hNA) hI₁
        (norm_nonneg _) (mul_nonneg hNA zero_le_one)
      simpa only [mul_one] using h
    have hTerm₂ : ‖Jb*R₂*I₂‖ ≤ NB*E := by
      rw [norm_mul,norm_mul]
      have h := mul_le_mul (mul_le_mul hJb hR₂ (norm_nonneg _) hNB) hI₂
        (norm_nonneg _) (mul_nonneg hNB zero_le_one)
      simpa only [mul_one] using h
    have hSum : ‖Ja*R₁*I₁+Jb*R₂*I₂‖ ≤ (NA+NB)*E :=
      ((norm_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)).trans_eq (by ring)
    rw [norm_mul]
    exact (mul_le_mul hc hSum (norm_nonneg _) (norm_nonneg ((2*Real.pi*I:ℂ)*(t:ℂ)^2))).trans_eq (by ring)
  have hLeft (G : VerticalGraph) (B : ℝ) (hB : ∀ y,|(G.path y).re| ≤ B)
      (hBL : B+1 ≤ L) (z : ℂ) (hz : z.re ≤ -L) : z.re ≤ (G.path z.im).re := by
    linarith only [hz,hBL,(abs_le.mp (hB z.im)).1]
  have hRight (G : VerticalGraph) (B : ℝ) (hB : ∀ y,|(G.path y).re| ≤ B)
      (hBL : B+1 ≤ L) (z : ℂ) (hz : L ≤ z.re) : (G.path z.im).re < z.re := by
    linarith only [hz,hBL,(abs_le.mp (hB z.im)).2]
  have hGA : BA+1 ≤ L := (le_max_left _ _).trans hGraphs
  have hGB : BB+1 ≤ L := (le_max_right _ _).trans hGraphs
  have hMidLow : -L ≤ (a+b)/2 := by linarith only [neg_le_abs a,neg_le_abs b,ha,hb,hL0]
  have hMidHigh : (a+b)/2 ≤ L := by linarith only [le_abs_self a,le_abs_self b,ha,hb,hL0]
  cases forward
  · simp only [Bool.false_eq_true,if_false] at hOpp
    have hRatio₁ : ‖Fb z₂/Fa z₂‖ ≤ 1 := by
      rw [norm_dyson_gaussian_observation_ratio_eq_exp x ht a b z₂ (hNodes z₂ hFar.2),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hab) ht.le)
        (sub_nonpos.mpr (hOpp.2.trans hMidLow))
    have hRatio₂ : ‖Fa z₁/Fb z₁‖ ≤ 1 := by
      rw [norm_dyson_gaussian_observation_ratio_eq_exp x ht b a z₁ (hNodes z₁ hFar.1),Real.exp_le_one_iff]
      apply mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) ht.le)
      linarith only [hMidHigh,hOpp.1]
    have hEq := dyson_combined_cross_opposite_caps_eq x GA GB t a b cR cL z₁ z₂
      (hNodes z₁ hFar.1) (hNodes z₂ hFar.2) hNe hR₁ hR₂ hL₁ hL₂ false
      ⟨hRight GA BA hBA hGA z₁ hOpp.1,hRight GB BB hBB hGB z₁ hOpp.1,
        hLeft GA BA hBA hGA z₂ hOpp.2,hLeft GB BB hBB hGB z₂ hOpp.2⟩
    rw [hEq]
    exact hBound _ _ _ _ _ hCoeff hRatio₁ hRatio₂ hIb hIa
  · simp only [if_true] at hOpp
    have hEq := dyson_combined_cross_opposite_caps_eq x GA GB t a b cR cL z₁ z₂
      (hNodes z₁ hFar.1) (hNodes z₂ hFar.2) hNe hR₁ hR₂ hL₁ hL₂ true
      ⟨hLeft GA BA hBA hGA z₁ hOpp.1,hLeft GB BB hBB hGB z₁ hOpp.1,
        hRight GA BA hBA hGA z₂ hOpp.2,hRight GB BB hBB hGB z₂ hOpp.2⟩
    rw [hEq]
    simpa only [ite_true, mul_one] using hBound _ 1 1 _ _ hCoeffNeg (by norm_num) (by norm_num) hIa hIb

end
end AggarwalHuang
