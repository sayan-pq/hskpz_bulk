import AggarwalHuang.DysonCovarianceCombinedCrossIntegral
import AggarwalHuang.GaussianGraphCauchyBounds
import AggarwalHuang.DysonCriticalPhaseValueContinuity

/-! # The original combined cross kernel with its first pole on the left cap -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000

def gaussianGraphSinglePoleAbsoluteMass (G : VerticalGraph) (p : Polynomial ℂ)
    (t E : ℝ) (z : ℂ) : ℝ :=
  ∫ y,‖G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z))‖

theorem VerticalGraph.gaussian_twoPole_oneExterior_integral_norm_le
    (G : VerticalGraph) {B M D : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hV : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hD : 0 < D) (cap z : ℂ) (hExterior : B+D ≤ |cap.re|)
    (hZ : (G.path z.im).re ≠ z.re) (hNe : cap ≠ z) :
    ‖gaussianTwoPoleGraphIntegral G p t E cap z‖ ≤ gaussianGraphSinglePoleAbsoluteMass G p t E z/D := by
  have hDist (y : ℝ) : D ≤ ‖G.path y-cap‖ := by
    have hTri := abs_sub_abs_le_abs_sub cap.re (G.path y).re
    have hReal : D ≤ |(G.path y).re-cap.re| := by
      rw [abs_sub_comm]
      linarith only [hExterior,hB y,hTri]
    exact hReal.trans (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (G.path y-cap))
  have hCap : (G.path cap.im).re ≠ cap.re := by
    intro he
    have h := hB cap.im
    rw [he] at h
    linarith only [h,hExterior,hD]
  have hI := G.integrable_gaussian_twoPole hB hV hM p ht E cap z hCap hZ hNe
  have hSingle : Integrable (fun y => G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z))) := by
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hV hM p ht E z hZ 1
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y,‖G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z))‖/D :=
      integral_mono hI.norm (hSingle.norm.div_const D) (fun y => by
        have h := div_le_div_of_nonneg_left
          (norm_nonneg (G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z)))) hD (hDist y)
        simp only [norm_mul,norm_div] at h ⊢
        convert h using 1
        ring)
    _=_ := integral_div D _

theorem VerticalGraph.gaussian_singlePole_absoluteMass_le_of_distance
    (G : VerticalGraph) {B M d : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hV : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hd : 0 < d) (z : ℂ) (hDist : ∀ y,d ≤ ‖G.path y-z‖) :
    gaussianGraphSinglePoleAbsoluteMass G p t E z ≤
      (∫ y,‖G.velocity y*gaussianInverseHeatIntegrand p t E (G.path y)‖)/d := by
  have hZ : (G.path z.im).re ≠ z.re := by
    intro he
    have heq : G.path z.im=z := Complex.ext he (G.im_path z.im)
    have h := hDist z.im
    rw [heq,sub_self,norm_zero] at h
    exact hd.not_ge h
  have hI : Integrable (fun y => G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z))) := by
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hV hM p ht E z hZ 1
  have hN := G.integrable_gaussian_numerator hB hV hM p ht E
  apply (integral_mono hI.norm (hN.norm.div_const d) (fun y => ?_)).trans_eq (integral_div d _)
  have h := div_le_div_of_nonneg_left (norm_nonneg (G.velocity y*gaussianInverseHeatIntegrand p t E (G.path y))) hd (hDist y)
  simpa only [norm_mul,norm_div,mul_div_assoc] using h

theorem dyson_combined_cross_left_cap_first_eq {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ)
    (cap z : ℂ) (hCapNodes : ∀ i,cap ≠ (x i:ℂ)) (hZNodes : ∀ i,z ≠ (x i:ℂ))
    (hNe : cap ≠ z) (hCapA : cap.re ≤ (GA.path cap.im).re)
    (hCapB : cap.re ≤ (GB.path cap.im).re)
    (hRCap : cap.re < cR) (hRZ : z.re < cR) (hLCap : cL < cap.re) (hLZ : cL < z.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let Ja := gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a cap z
    let Jb := gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b cap z
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL cap z=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2/(cap-z)*
        (Ja/Fa z-Ja*(Fb z/Fa z)*(Fb cap)⁻¹*(if (GB.path z.im).re < z.re then 0 else 1)+
          Jb*(Fb cap)⁻¹*(if (GA.path z.im).re < z.re then 1 else 0)) := by
  intro Fa Fb Ja Jb
  unfold dysonCovarianceCombinedCrossOuterKernel
  rw [dysonCovarianceGraphResidueCrossOuterKernel_eq_left_cut_terms x GA GB t a b cL cap z
    hCapNodes hZNodes hNe hLCap hLZ,
    dysonCovarianceResidueGraphCrossOuterKernel_eq_right_cut_terms x GA GB t a b cR cap z
      hCapNodes hZNodes hNe hRCap hRZ]
  simp only [if_neg (not_lt_of_ge hCapA),if_neg (not_lt_of_ge hCapB),mul_zero,zero_sub]
  dsimp only [Fa,Fb,Ja,Jb]
  simp only [div_eq_mul_inv]
  ring

theorem norm_dyson_gaussian_observation_ratio_le_left {n : ℕ} (x : Fin n → ℝ)
    {t a b B : ℝ} (ht : 0 < t) (hab : b ≤ a) (z : ℂ)
    (hz : ∀ i,z ≠ (x i:ℂ)) (hReal : z.re ≤ B) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z‖ ≤
        Real.exp (((a-b)/t)*(B+|(a+b)/2|)) := by
  have hRatio := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t b a hz hz
  rw [finiteDysonPhase_observation_sub x ht b a] at hRatio
  simp only [←div_eq_mul_inv] at hRatio
  rw [←hRatio,Complex.norm_exp]
  have hRe : ((((a-b:ℝ):ℂ)/(t:ℂ)*(z-(((b+a)/2:ℝ):ℂ))).re)=
      ((a-b)/t)*(z.re-(b+a)/2) := by
    rw [←Complex.ofReal_div]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,zero_mul,sub_zero]
  rw [hRe]
  apply Real.exp_le_exp.mpr
  have hδ : 0 ≤ (a-b)/t := div_nonneg (sub_nonneg.mpr hab) ht.le
  exact mul_le_mul_of_nonneg_left (by
    have hNeg := neg_le_abs ((a+b)/2)
    linarith only [hReal,hNeg]) hδ

theorem norm_dyson_combined_cross_far_left_cap_first_le {n : ℕ}
    (x : Fin n → ℝ) {t a b L d : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hL : 0 < L) (hd : 0 < d) (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (cR cL : ℝ) (cap z : ℂ)
    (hCapNodes : ∀ i,cap ≠ (x i:ℂ)) (hZNodes : ∀ i,z ≠ (x i:ℂ))
    (hCapA : cap.re ≤ (GA.path cap.im).re) (hCapB : cap.re ≤ (GB.path cap.im).re)
    (hRCap : cap.re < cR) (hRZ : z.re < cR) (hLCap : cL < cap.re) (hLZ : cL < z.re)
    (hExtA : BA+L/2 ≤ |cap.re|) (hExtB : BB+L/2 ≤ |cap.re|)
    (hGap : L/2 ≤ ‖cap-z‖)
    (hDA : ∀ y,d ≤ ‖GA.path y-z‖) (hDB : ∀ y,d ≤ ‖GB.path y-z‖) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let R := Real.exp (((a-b)/t)*(BB+|(a+b)/2|))
    let NA := ∫ y,‖GA.velocity y*Fa (GA.path y)‖
    let NB := ∫ y,‖GB.velocity y*Fb (GB.path y)‖
    ‖dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL cap z‖ ≤
      (4*C/L^2)*(‖(Fa z)⁻¹‖*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+
        ‖(Fb cap)⁻¹‖*((R*NA+NB)/d)) := by
  intro Fa Fb C R NA NB
  let Ja := gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a cap z
  let Jb := gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b cap z
  let ρ := 2/L
  have hρ : 0 ≤ ρ := by dsimp only [ρ];positivity
  have hR : 0 ≤ R := Real.exp_nonneg _
  have hNe : cap ≠ z := by
    intro he
    rw [he,sub_self,norm_zero] at hGap
    linarith only [hGap,hL]
  have hOff (G : VerticalGraph) (hD : ∀ y,d ≤ ‖G.path y-z‖) : (G.path z.im).re ≠ z.re := by
    intro he
    have heq : G.path z.im=z := Complex.ext he (G.im_path z.im)
    have h := hD z.im
    rw [heq,sub_self,norm_zero] at h
    exact hd.not_ge h
  have hJa : ‖Ja‖ ≤ ρ*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z := by
    have h := GA.gaussian_twoPole_oneExterior_integral_norm_le hBA hVA hMA (dysonStartingPolynomial x) ht a
      (show 0 < L/2 by positivity) cap z hExtA (hOff GA hDA) hNe
    convert h using 1
    dsimp only [ρ]
    ring
  have hJb : ‖Jb‖ ≤ ρ*gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z := by
    have h := GB.gaussian_twoPole_oneExterior_integral_norm_le hBB hVB hMB (dysonStartingPolynomial x) ht b
      (show 0 < L/2 by positivity) cap z hExtB (hOff GB hDB) hNe
    convert h using 1
    dsimp only [ρ]
    ring
  have hMassA := GA.gaussian_singlePole_absoluteMass_le_of_distance hBA hVA hMA (dysonStartingPolynomial x) ht a hd z hDA
  have hMassB := GB.gaussian_singlePole_absoluteMass_le_of_distance hBB hVB hMB (dysonStartingPolynomial x) ht b hd z hDB
  have hJaRaw : ‖Ja‖ ≤ ρ*(NA/d) := hJa.trans (mul_le_mul_of_nonneg_left hMassA hρ)
  have hJbRaw : ‖Jb‖ ≤ ρ*(NB/d) := hJb.trans (mul_le_mul_of_nonneg_left hMassB hρ)
  have hEq := dyson_combined_cross_left_cap_first_eq x GA GB t a b cR cL cap z
    hCapNodes hZNodes hNe hCapA hCapB hRCap hRZ hLCap hLZ
  have hColor : ¬(GB.path z.im).re < z.re → ‖Fb z/Fa z‖ ≤ R := by
    intro hc
    exact norm_dyson_gaussian_observation_ratio_le_left x ht hab z hZNodes
      ((not_lt.mp hc).trans ((le_abs_self _).trans (hBB z.im)))
  let T0 := Ja/Fa z
  let T1 := Ja*(Fb z/Fa z)*(Fb cap)⁻¹*(if (GB.path z.im).re < z.re then 0 else 1)
  let T2 := Jb*(Fb cap)⁻¹*(if (GA.path z.im).re < z.re then 1 else 0)
  have hT0 : ‖T0‖=‖Ja‖*‖(Fa z)⁻¹‖ := by dsimp only [T0];rw [div_eq_mul_inv,norm_mul]
  have hT1 : ‖T1‖ ≤ ‖Ja‖*R*‖(Fb cap)⁻¹‖ := by
    by_cases hc : (GB.path z.im).re < z.re
    · simp only [T1,if_pos hc,mul_zero,norm_zero]
      positivity
    · simp only [T1,if_neg hc,mul_one,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hColor hc) (norm_nonneg _)) (norm_nonneg _)
  have hT2 : ‖T2‖ ≤ ‖Jb‖*‖(Fb cap)⁻¹‖ := by
    by_cases hc : (GA.path z.im).re < z.re
    · simp only [T2,if_pos hc,mul_one,norm_mul,le_refl]
    · simp only [T2,if_neg hc,mul_zero,norm_zero]
      positivity
  have hNum : ‖T0-T1+T2‖ ≤ ‖Ja‖*‖(Fa z)⁻¹‖+‖(Fb cap)⁻¹‖*(R*‖Ja‖+‖Jb‖) := by
    have h₁ := norm_add_le (T0-T1) T2
    have h₂ := norm_sub_le T0 T1
    rw [hT0] at h₂
    nlinarith only [h₁,h₂,hT1,hT2]
  have hMain : ‖Ja‖*‖(Fa z)⁻¹‖+‖(Fb cap)⁻¹‖*(R*‖Ja‖+‖Jb‖) ≤
      ρ*(‖(Fa z)⁻¹‖*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+
        ‖(Fb cap)⁻¹‖*((R*NA+NB)/d)) := by
    have h₁ := mul_le_mul_of_nonneg_right hJa (norm_nonneg ((Fa z)⁻¹))
    have h₂ := mul_le_mul_of_nonneg_left hJaRaw hR
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₂ hJbRaw) (norm_nonneg ((Fb cap)⁻¹))
    have h := add_le_add h₁ h₃
    convert h using 1
    ring
  have hCoeff : ‖-(2*Real.pi*I:ℂ)*(t:ℂ)^2/(cap-z)‖ ≤ C*ρ := by
    rw [norm_div]
    have hCEq : ‖-(2*Real.pi*I:ℂ)*(t:ℂ)^2‖=C := by simp only [C,norm_mul,norm_neg]
    rw [hCEq]
    have h := div_le_div_of_nonneg_left (norm_nonneg ((2*Real.pi*I:ℂ)*(t:ℂ)^2))
      (show 0 < L/2 by positivity) hGap
    convert h using 1
    dsimp only [ρ]
    ring
  change dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL cap z=
    (-(2*Real.pi*I:ℂ)*(t:ℂ)^2/(cap-z))*(T0-T1+T2) at hEq
  rw [hEq,norm_mul]
  have hFinal := mul_le_mul hCoeff (hNum.trans hMain) (norm_nonneg _)
    (mul_nonneg (norm_nonneg ((2*Real.pi*I:ℂ)*(t:ℂ)^2)) hρ)
  exact hFinal.trans_eq (by dsimp only [ρ];simp only [div_eq_mul_inv];ring)

end
end AggarwalHuang
