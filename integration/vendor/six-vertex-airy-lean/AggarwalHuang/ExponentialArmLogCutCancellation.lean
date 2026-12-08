import AggarwalHuang.CurveExponentialTwoPoleArm
import AggarwalHuang.VerticalCauchyProductIntegral

/-! # First-order cancellation in the actual exponential signed arm cut -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000

theorem exponentialArmLogCut_self (δ : ℝ) (v z : ℂ) : exponentialArmLogCut δ v v z=0 := by
  simp only [exponentialArmLogCut,sub_self]

theorem norm_exponentialArmLogCut_le_of_re_gap {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {w v z : ℂ} (hz : 0 ≤ z.im) (hW : R ≤ w.re-z.re) (hV : R ≤ v.re-z.re) :
    ‖exponentialArmLogCut δ w v z‖ ≤ Real.pi*Real.exp (δ*z.re)*‖w-v‖/R := by
  by_cases hWV : w=v
  · simp only [hWV,exponentialArmLogCut_self,norm_zero,sub_self,mul_zero,zero_div,le_refl]
  let γ := (VerticalGraph.vertical z.re).arc (-z.im) z.im
  have hab : -z.im ≤ z.im := by linarith only [hz]
  have hSlit (a : ℂ) (ha : R ≤ a.re-z.re) (u : ℝ) : a-verticalLinePoint z.re u ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.sub_re,verticalLinePoint_re]
    exact hR.trans_le ha
  have hEnds : γ.path z.im=z ∧ γ.path (-z.im)=conj z := by
    constructor
    · apply Complex.ext <;> simp [γ,VerticalGraph.arc,VerticalGraph.vertical]
    · apply Complex.ext <;> simp [γ,VerticalGraph.arc,VerticalGraph.vertical]
  have hEq := γ.exponential_twoPole_integral_eq_endpoints hab hδ w v hWV
    (fun u _ => hSlit w hW u) (fun u _ => hSlit v hV u)
  rw [hEnds.1,hEnds.2] at hEq
  have hRight : exponentialRationalTwoPolePrimitive δ w v z-
      exponentialRationalTwoPolePrimitive δ w v (conj z)=exponentialArmLogCut δ w v z/(w-v) := by
    dsimp only [exponentialRationalTwoPolePrimitive,exponentialArmLogCut]
    ring
  rw [hRight] at hEq
  have hB := norm_integral_vertical_exponential_twoPole_le (δ:=δ) hR hab w v hW hV
  change ‖γ.integral (fun ζ => Complex.exp ((δ:ℂ)*ζ)/((w-ζ)*(v-ζ)))‖ ≤ _ at hB
  rw [hEq,norm_div] at hB
  have hD : 0 < ‖w-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hWV)
  have h := (div_le_iff₀ hD).mp hB
  exact h.trans_eq (by ring)

theorem norm_velocity_exponentialArmLogCut_div_sq_le {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {w v z a b : ℂ} (hz : 0 ≤ z.im) (hW : R ≤ w.re-z.re) (hV : R ≤ v.re-z.re) :
    ‖a*b*exponentialArmLogCut δ w v z/(w-v)^2‖ ≤
      Real.pi*Real.exp (δ*z.re)*‖a‖*‖b‖/(R*‖w-v‖) := by
  by_cases hWV : w=v
  · simp only [hWV,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),div_zero,norm_zero,mul_zero,le_refl]
  have hD : 0 < ‖w-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hWV)
  rw [norm_div,norm_pow,norm_mul,norm_mul]
  have hNum := mul_le_mul_of_nonneg_left (norm_exponentialArmLogCut_le_of_re_gap hR hδ hz hW hV)
    (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  calc
    _ ≤ (‖a‖*‖b‖*(Real.pi*Real.exp (δ*z.re)*‖w-v‖/R))/‖w-v‖^2 :=
      div_le_div_of_nonneg_right hNum (sq_nonneg _)
    _ = _ := by field_simp

end
end AggarwalHuang
