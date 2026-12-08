import AggarwalHuang.CircleBulkGaussianPole
import AggarwalHuang.GaussianSeparatedPoleIntegral

/-!
# Inverse-separation decay at a transverse bulk crossing
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

def bulkCircleSeparatedConstant (h : ℝ) : ℝ := 4096/h^2+4*bulkCircleGaussianConstant h

theorem bulkCircleSeparatedConstant_pos {h : ℝ} (hh : 0<h) :
    0<bulkCircleSeparatedConstant h := by
  unfold bulkCircleSeparatedConstant
  have h := bulkCircleGaussianConstant_pos hh
  positivity

theorem integral_circleVerticalGaussianPole_bulk_separated_le
    {N v c r α h g : ℝ} (hN : 2≤N) (hh : 0<h) (hv : h≤v)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hα : α∈Ioo 0 Real.pi)
    (hv₂ : h≤r*Real.sin α) (hc : |c-r*Real.cos α|≤h^2/32)
    (hg : 0<g) (hGap : g≤|c-r*Real.cos α|) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    (∫ p : ℝ×ℝ, circleVerticalGaussianPole N v c r α p ∂μ.prod volume)≤
      bulkCircleSeparatedConstant h/g := by
  intro μ
  let A : Set (ℝ×ℝ) := {p | |r*Real.cos p.1-r*Real.cos α|≤g/2}
  let B : Set (ℝ×ℝ) := {p | g/2 < |r*Real.cos p.1-r*Real.cos α|}
  let F := A.indicator (circleVerticalGaussianPole N v c r α)
  let H := B.indicator (circleVerticalGaussianPole N v c r α)
  let D := 2*Real.exp (-(N*g^2/16))
  have hNPos : 0<N := by linarith only [hN]
  have hHalf : 1≤N/2 := by linarith only [hN]
  have hrPos : 0<r := by linarith only [hr]
  obtain ⟨hFI,hFB⟩ := integrable_circleVerticalGaussianPole_near_and_integral_le hNPos (hh.trans_le hv)
    hrPos (by linarith only [hrHi]) hα hg hGap
  obtain ⟨hHalfI,hHalfB⟩ := integrable_circleVerticalGaussianPole_bulk_and_integral_le
    hHalf hh hv hr hrHi hα hv₂ hc
  have hBm : MeasurableSet B := by apply measurableSet_lt; exact measurable_const; fun_prop
  have hHBound (p : ℝ×ℝ) : H p≤D*circleVerticalGaussianPole (N/2) v c r α p := by
    by_cases hp : p∈B
    · rw [show H p=circleVerticalGaussianPole N v c r α p from indicator_of_mem hp _]
      exact circleVerticalGaussianPole_far_le_half hNPos.le hrPos.le hg hp.le
    · rw [show H p=0 from indicator_of_notMem hp _]
      dsimp only [D]
      exact mul_nonneg (by positivity) (circleVerticalGaussianPole_nonneg (by linarith only [hN]) hrPos.le _ _ _ _)
  have hHNonneg (p : ℝ×ℝ) : 0≤H p := by
    by_cases hp : p∈B
    · rw [show H p=circleVerticalGaussianPole N v c r α p from indicator_of_mem hp _]
      exact circleVerticalGaussianPole_nonneg hNPos.le hrPos.le _ _ _ _
    · rw [show H p=0 from indicator_of_notMem hp _]
  have hHI : Integrable H (μ.prod volume) := (hHalfI.const_mul D).mono'
    (((measurable_circleVerticalGaussianPole _ _ _ _ _).indicator hBm).aestronglyMeasurable)
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hHNonneg p)]; exact hHBound p)
  have hHB : (∫ p : ℝ×ℝ, H p ∂μ.prod volume)≤4*bulkCircleGaussianConstant h/g := by
    have hInt := integral_mono_ae hHI (hHalfI.const_mul D) (ae_of_all _ hHBound)
    rw [integral_const_mul] at hInt
    have hMass : (∫ p : ℝ×ℝ, H p ∂μ.prod volume)≤D*(bulkCircleGaussianConstant h*Real.sqrt (N/2)) :=
      hInt.trans (mul_le_mul_of_nonneg_left hHalfB (by unfold D; positivity))
    apply hMass.trans
    apply (le_div_iff₀ hg).2
    have hDecay := gaussian_separation_linear_prefactor_le (show 0<N/2 by linarith only [hN]) hg
    have hDecay' : Real.sqrt (N/2)*g*Real.exp (-(N*g^2/16))≤2 := by
      have hArg : -(N/2)*g^2/8= -(N*g^2/16) := by ring
      rw [hArg] at hDecay
      exact hDecay
    have hC := bulkCircleGaussianConstant_pos hh
    have h := mul_le_mul_of_nonneg_left hDecay' (show 0≤2*bulkCircleGaussianConstant h by positivity)
    dsimp only [D]
    nlinarith only [h]
  have hSplit (p : ℝ×ℝ) : circleVerticalGaussianPole N v c r α p=F p+H p := by
    by_cases hp : |r*Real.cos p.1-r*Real.cos α|≤g/2
    · simp [F,H,A,B,hp,not_lt_of_ge hp]
    · simp [F,H,A,B,hp,lt_of_not_ge hp]
  rw [integral_congr_ae (ae_of_all _ hSplit),integral_add hFI hHI]
  have hNear : 4096/(g*v*(r*Real.sin α))≤(4096/h^2)/g := by
    have hDen : h^2≤v*(r*Real.sin α) := by
      simpa only [pow_two] using mul_le_mul hv hv₂ hh.le (hh.trans_le hv).le
    calc
      _ = (4096/(v*(r*Real.sin α)))/g := by ring
      _ ≤ (4096/h^2)/g := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hh) hDen) hg.le
  exact (add_le_add (hFB.trans hNear) hHB).trans_eq (by unfold bulkCircleSeparatedConstant; ring)

end
end AggarwalHuang
