import AggarwalHuang.CircleVerticalTruncatedPole
import AggarwalHuang.CircleBulkTransversality
import AggarwalHuang.CircleVerticalGaussianPoleTruncation

/-!
# The square-root particle-count bound at transverse bulk crossings
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

def bulkCircleGaussianConstant (h : ℝ) : ℝ := 4+65536/h^4

theorem bulkCircleGaussianConstant_pos {h : ℝ} (hh : 0<h) :
    0<bulkCircleGaussianConstant h := by unfold bulkCircleGaussianConstant; positivity

theorem integrable_circleVerticalGaussianPole_bulk_and_integral_le
    {N v c r α h : ℝ} (hN : 1≤N) (hh : 0<h) (hv : h≤v)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hα : α∈Ioo 0 Real.pi)
    (hv₂ : h≤r*Real.sin α) (hc : |c-r*Real.cos α|≤h^2/32) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    Integrable (circleVerticalGaussianPole N v c r α) (μ.prod volume) ∧
      (∫ p : ℝ×ℝ, circleVerticalGaussianPole N v c r α p ∂μ.prod volume)≤
        bulkCircleGaussianConstant h*Real.sqrt N := by
  intro μ
  have hNPos : 0<N := by linarith only [hN]
  have hs : 0<Real.sqrt N := Real.sqrt_pos.mpr hNPos
  have hsOne : 1≤Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hrPos : 0<r := by linarith only [hr]
  have hSin : 0<Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hv₂Pos : 0<r*Real.sin α := mul_pos hrPos hSin
  let R := h^2/(32*Real.sqrt N)
  have hR : 0<R := by unfold R; positivity
  have hRHi : R≤h^2/32 := by
    unfold R
    apply (div_le_div_iff₀ (by positivity : 0<32*Real.sqrt N) (by norm_num : (0:ℝ)<32)).2
    have h := mul_le_mul_of_nonneg_left hsOne (sq_nonneg h)
    nlinarith only [h]
  have hCenter : (r*Real.cos α)^2+(r*Real.sin α)^2=r^2 := by
    nlinarith only [Real.sin_sq_add_cos_sq α]
  have hTrans := circle_vertical_transverse_of_bulk hrPos.le hrHi hh hv₂ hCenter hc hRHi
  obtain ⟨hPI,hPB⟩ := integrable_circleVerticalTruncatedPole_and_integral_le hrPos hR (half_pos hh)
    (fun θ _ hθ => hTrans θ hθ)
  obtain ⟨hJI,hJB⟩ := integrable_circleVerticalGaussianPole_of_truncated_pole hNPos (hh.trans_le hv)
    hrPos (by linarith only [hrHi]) hα hR (half_pos hh) hPI hPB
  refine ⟨hJI,hJB.trans ?_⟩
  have hNS : N/Real.sqrt N=Real.sqrt N :=
    (div_eq_iff hs.ne').2 (by nlinarith only [Real.sq_sqrt hNPos.le])
  have hNearEq : 8*Real.pi*N*R/(h/2)=(Real.pi*h/2)*Real.sqrt N := by
    calc
      _ = (Real.pi*h/2)*(N/Real.sqrt N) := by
        unfold R
        field_simp [hh.ne',hs.ne']
        ring
      _ = _ := by rw [hNS]
  have hhHi : h≤2 := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le_one α) hrPos.le
    linarith only [hv₂,h,hrHi]
  have hNear : 8*Real.pi*N*R/(h/2)≤4*Real.sqrt N := by
    rw [hNearEq]
    apply mul_le_mul_of_nonneg_right _ hs.le
    have h := mul_le_mul_of_nonneg_left hhHi Real.pi_pos.le
    nlinarith only [h,Real.pi_lt_four]
  have hDen : h^4≤h^2*v*(r*Real.sin α) := by
    have hp : h^2≤v*(r*Real.sin α) := by
      simpa only [pow_two] using mul_le_mul hv hv₂ hh.le (hh.trans_le hv).le
    have hMul := mul_le_mul_of_nonneg_left hp (sq_nonneg h)
    nlinarith only [hMul]
  have hFar : 2048/(R*v*(r*Real.sin α))≤(65536/h^4)*Real.sqrt N := by
    calc
      _ = (65536*Real.sqrt N)/(h^2*v*(r*Real.sin α)) := by
        unfold R
        field_simp [hh.ne',hs.ne',(hh.trans_le hv).ne',hrPos.ne',hSin.ne']
        ring
      _ ≤ (65536*Real.sqrt N)/h^4 := div_le_div_of_nonneg_left (by positivity) (pow_pos hh 4) hDen
      _ = _ := by ring
  exact (add_le_add hNear hFar).trans_eq (by unfold bulkCircleGaussianConstant; ring)

end
end AggarwalHuang
