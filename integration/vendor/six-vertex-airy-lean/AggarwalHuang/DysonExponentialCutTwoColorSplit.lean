import AggarwalHuang.DysonGraphResidueBranchColorConversion
import AggarwalHuang.ExponentialLogGlobalBound

/-! # The damped primitive splits into the two original Gaussian colors exactly -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_normalized_exponential_cut_eq_two_original_colors {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) {w v : ℂ}
    (hw : ∀ i,w ≠ (x i:ℂ)) (hv : ∀ i,v ≠ (x i:ℂ)) (z : ℂ) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let δ := (a-b)/t
    (Fa w/Fb v*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)))*exponentialArmLogCut δ w v z=
      (Fb w/Fb v)*(exponentialLogPrimitive ((δ:ℂ)*(w-z))-exponentialLogPrimitive ((δ:ℂ)*(w-conj z)))-
      (Fa w/Fa v)*(exponentialLogPrimitive ((δ:ℂ)*(v-z))-exponentialLogPrimitive ((δ:ℂ)*(v-conj z))) := by
  intro Fa Fb δ
  have hFa : Fa w ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a w hw
  have hFb : Fb w ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b w hw
  have hwC := dyson_exponential_branch_coefficient_color_conversion x ht a b hw
  have hvC := dyson_exponential_branch_coefficient_color_conversion x ht a b hv
  change Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*(Fb w)⁻¹*Complex.exp ((δ:ℂ)*w)=(Fa w)⁻¹ at hwC
  change Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*(Fb v)⁻¹*Complex.exp ((δ:ℂ)*v)=(Fa v)⁻¹ at hvC
  have hWC : Fa w*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*Complex.exp ((δ:ℂ)*w)=Fb w := by
    calc
      _=Fa w*(Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*(Fb w)⁻¹*Complex.exp ((δ:ℂ)*w))*Fb w := by
        field_simp [hFb]
      _=Fa w*(Fa w)⁻¹*Fb w := by rw [hwC]
      _=_ := by rw [mul_inv_cancel₀ hFa,one_mul]
  unfold exponentialArmLogCut
  have hW : Fa w/Fb v*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*Complex.exp ((δ:ℂ)*w)=Fb w/Fb v := by
    calc
      _=(Fa w*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*Complex.exp ((δ:ℂ)*w))/Fb v := by ring
      _=_ := by rw [hWC]
  have hV : Fa w/Fb v*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*Complex.exp ((δ:ℂ)*v)=Fa w/Fa v := by
    calc
      _=Fa w*(Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*(Fb v)⁻¹*Complex.exp ((δ:ℂ)*v)) := by ring
      _=_ := by rw [hvC];rfl
  rw [mul_sub,←mul_assoc,←mul_assoc,hW,hV]

theorem norm_scaled_exponentialLogPrimitive_le_small_argument {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ≠ 0) (hSmall : ‖(δ:ℂ)*z‖ ≤ 1) :
    ‖exponentialLogPrimitive ((δ:ℂ)*z)‖ ≤ |Real.log δ|+|Real.log ‖z‖|+Real.pi+2 := by
  have hS := (norm_exponentialLogRemainder_le_two_mul hSmall).trans
    (mul_le_mul_of_nonneg_left hSmall (by norm_num : (0:ℝ)≤2))
  have hLog : ‖Complex.log ((δ:ℂ)*z)‖ ≤ |Real.log δ|+|Real.log ‖z‖|+Real.pi := by
    have h := Complex.norm_le_abs_re_add_abs_im (Complex.log ((δ:ℂ)*z))
    rw [Complex.log_re,Complex.log_im,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,
      Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hz)] at h
    have hA := abs_add_le (Real.log δ) (Real.log ‖z‖)
    have hArg := Complex.abs_arg_le_pi ((δ:ℂ)*z)
    linarith only [h,hA,hArg]
  exact (norm_add_le _ _).trans ((add_le_add hLog hS).trans_eq (by ring))

theorem norm_dyson_normalized_exponential_cut_le_two_color_endpoint_logs {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) {w v z : ℂ}
    (hw : ∀ i,w ≠ (x i:ℂ)) (hv : ∀ i,v ≠ (x i:ℂ))
    (hδ : 0 < (a-b)/t) (d₁ d₂ : ℂ)
    (hwz : w ≠ z) (hwzs : w ≠ conj z) (hvz : v ≠ z) (hvzs : v ≠ conj z)
    (hSmallW : ‖(((a-b)/t:ℝ):ℂ)*(w-z)‖ ≤ 1)
    (hSmallWS : ‖(((a-b)/t:ℝ):ℂ)*(w-conj z)‖ ≤ 1)
    (hSmallV : ‖(((a-b)/t:ℝ):ℂ)*(v-z)‖ ≤ 1)
    (hSmallVS : ‖(((a-b)/t:ℝ):ℂ)*(v-conj z)‖ ≤ 1) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let δ := (a-b)/t
    let K := fun F : ℂ → ℂ => d₁*d₂*(F w/F v)/(w-v)^2
    ‖d₁*d₂*(Fa w/Fb v*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)))*exponentialArmLogCut δ w v z/(w-v)^2‖ ≤
      ‖K Fb‖*(2*|Real.log δ|+|Real.log ‖w-z‖|+|Real.log ‖w-conj z‖|+2*Real.pi+4)+
      ‖K Fa‖*(2*|Real.log δ|+|Real.log ‖v-z‖|+|Real.log ‖v-conj z‖|+2*Real.pi+4) := by
  intro Fa Fb δ K
  let EW := exponentialLogPrimitive ((δ:ℂ)*(w-z))-exponentialLogPrimitive ((δ:ℂ)*(w-conj z))
  let EV := exponentialLogPrimitive ((δ:ℂ)*(v-z))-exponentialLogPrimitive ((δ:ℂ)*(v-conj z))
  have hW : ‖EW‖ ≤ 2*|Real.log δ|+|Real.log ‖w-z‖|+|Real.log ‖w-conj z‖|+2*Real.pi+4 := by
    have h₁ := norm_scaled_exponentialLogPrimitive_le_small_argument hδ (sub_ne_zero.mpr hwz) hSmallW
    have h₂ := norm_scaled_exponentialLogPrimitive_le_small_argument hδ (sub_ne_zero.mpr hwzs) hSmallWS
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hV : ‖EV‖ ≤ 2*|Real.log δ|+|Real.log ‖v-z‖|+|Real.log ‖v-conj z‖|+2*Real.pi+4 := by
    have h₁ := norm_scaled_exponentialLogPrimitive_le_small_argument hδ (sub_ne_zero.mpr hvz) hSmallV
    have h₂ := norm_scaled_exponentialLogPrimitive_le_small_argument hδ (sub_ne_zero.mpr hvzs) hSmallVS
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hPoint := dyson_normalized_exponential_cut_eq_two_original_colors x ht a b hw hv z
  change (Fa w/Fb v*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)))*exponentialArmLogCut δ w v z=
    (Fb w/Fb v)*EW-(Fa w/Fa v)*EV at hPoint
  have hEq : d₁*d₂*(Fa w/Fb v*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)))*exponentialArmLogCut δ w v z/(w-v)^2=
      K Fb*EW-K Fa*EV := by
    calc
      _=d₁*d₂*((Fa w/Fb v*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)))*exponentialArmLogCut δ w v z)/(w-v)^2 := by ring
      _=_ := by rw [hPoint];dsimp only [K];ring
  rw [hEq]
  exact (norm_sub_le _ _).trans (by
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hV (norm_nonneg _)))

end
end AggarwalHuang
