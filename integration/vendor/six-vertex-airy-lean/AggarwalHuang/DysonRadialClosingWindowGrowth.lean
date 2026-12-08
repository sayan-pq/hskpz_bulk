import AggarwalHuang.DysonRadialEndpointPolynomialGrowth
import AggarwalHuang.DysonRadialWholeLengthBound
import AggarwalHuang.DysonMixedSteepSourceRadius

/-! # The actual common radial window satisfies the close-cap polynomial budget -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem dyson_radial_closing_window_polynomial_growth {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ue ve uo vo A : ℝ} (ht : 0 < t) (hve : 0 < ve) (hvo : 0 < vo)
    (hMass : dysonHeightMass x uo vo=t⁻¹) (hA : 0 ≤ A) (hSource : ∀ i,|x i| ≤ A)
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ue ve) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x ue ve) x (stieltjesSpectralPoint ue ve)+
        ((‖dysonSaddleHessian x ue ve‖*r^2/2:ℝ):ℂ))
    (So : ℝ → ℂ) (hSoD : Differentiable ℝ So) (hSoDC : Continuous (deriv So))
    (hSo0 : So 0=stieltjesSpectralPoint uo vo) (hSoU : ∀ r,0 < (So r).im)
    (hSoP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x uo vo) x (So r)=
      finiteDysonPhase t (dysonGraphEdge t x uo vo) x (stieltjesSpectralPoint uo vo)+
        ((‖dysonSaddleHessian x uo vo‖*r^2/2:ℝ):ℂ)) (left : Bool) :
    let Z := fun T => Se (if left then -T else T)
    let X := fun T => |(Z T).re|
    ∃ C : ℝ,0 < C ∧ Tendsto X atTop atTop ∧
      ∀ᶠ T in atTop,1 ≤ T ∧ 0 ≤ (Z T).im ∧ (Z T).im ≤ 1 ∧
        T^2 ≤ C*(1+X T)^2 ∧
        (∀ r : ℝ,|r| ≤ T → ‖So r‖ ≤ C*(1+X T)^2) ∧
        IntegrableOn (deriv So) (Icc (-T) T) volume ∧
        (∫ r in Icc (-T) T,‖deriv So r‖) ≤ C*(1+X T)^2 := by
  intro Z X
  obtain ⟨K,hK,hReal,hHeight,hParameter⟩ := dyson_radial_endpoint_real_growth_controls_parameter x ht hve A hSource
    Se hSe hSeU hSeP left
  obtain ⟨J,hJ,_,hLength⟩ := exists_dyson_radial_whole_deriv_length_bound x ht hvo hMass
    So hSoD hSoDC hSoU hSo0 hSoP
  let E := dysonGraphEdge t x uo vo
  let offset := finiteDysonPhase t E x (stieltjesSpectralPoint uo vo)
  let B := dysonPhasePairRadiusBase (m+1) t E A offset
  let κ := ‖dysonSaddleHessian x uo vo‖
  have hκ : 0 ≤ κ := norm_nonneg _
  let C := 1+|B|+κ*K+K+3*J*K
  have hC : 0 < C := by dsimp only [C];positivity
  have hCK : K ≤ C := by dsimp only [C];nlinarith only [abs_nonneg B,mul_nonneg hκ hK.le,mul_nonneg hJ.le hK.le]
  have hCN : |B|+κ*K ≤ C := by dsimp only [C];nlinarith only [hK,mul_nonneg hJ.le hK.le]
  have hCJ : 3*J*K ≤ C := by dsimp only [C];nlinarith only [abs_nonneg B,mul_nonneg hκ hK.le,hK]
  refine ⟨C,hC,hReal,?_⟩
  filter_upwards [hParameter,eventually_ge_atTop (1:ℝ),hHeight.eventually_le_const (by norm_num : (0:ℝ)<1)]
    with T hTBound hT1 hThin
  have hX : 0 ≤ X T := abs_nonneg _
  have hOne : 1 ≤ (1+X T)^2 := one_le_pow₀ (by linarith only [hX])
  have hXX : (X T)^2 ≤ (1+X T)^2 := by nlinarith only [hX]
  have hTBig : T^2 ≤ K*(1+X T)^2 := hTBound.trans (mul_le_mul_of_nonneg_left hXX hK.le)
  obtain ⟨hLI,hLB⟩ := hLength T (zero_le_one.trans hT1)
  refine ⟨hT1,(hSeU _).le,hThin,hTBig.trans (mul_le_mul_of_nonneg_right hCK (sq_nonneg _)),?_,hLI,?_⟩
  · intro r hr
    have hrSq := pow_le_pow_left₀ (abs_nonneg r) hr 2
    rw [sq_abs] at hrSq
    have hPoint := norm_steep_point_le_source_radius (σ:=1) x ht hA hSource
      (show 0 ≤ κ*r^2/2 by positivity) (by norm_num)
      (by simpa only [one_mul] using hSoP r)
    have hNorm : ‖So r‖ ≤ |B|+κ*r^2 := by
      change ‖So r‖ ≤ B+κ*r^2/2 at hPoint
      nlinarith only [hPoint,le_abs_self B,mul_nonneg hκ (sq_nonneg r)]
    have hParam := mul_le_mul_of_nonneg_left (hrSq.trans hTBig) hκ
    have hBase := mul_le_mul_of_nonneg_left hOne (abs_nonneg B)
    have hBound : ‖So r‖ ≤ (|B|+κ*K)*(1+X T)^2 := by nlinarith only [hNorm,hParam,hBase]
    exact hBound.trans (mul_le_mul_of_nonneg_right hCN (sq_nonneg _))
  · have hT2 : T ≤ T^2 := by nlinarith only [hT1,sq_nonneg (T-1)]
    have hLen := hLB.trans (mul_le_mul_of_nonneg_left (show 2*T+T^2 ≤ 3*T^2 by linarith only [hT2]) hJ.le)
    have hParam := mul_le_mul_of_nonneg_left hTBig (show 0 ≤ 3*J by positivity)
    have hBound : (∫ r in Icc (-T) T,‖deriv So r‖) ≤ (3*J*K)*(1+X T)^2 := by
      nlinarith only [hLen,hParam]
    exact hBound.trans (mul_le_mul_of_nonneg_right hCJ (sq_nonneg _))

end
end AggarwalHuang
