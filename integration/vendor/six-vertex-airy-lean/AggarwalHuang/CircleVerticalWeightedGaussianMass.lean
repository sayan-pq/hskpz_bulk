import AggarwalHuang.CircleVerticalGaussianMass

/-!
# A first-moment Gaussian mass bound for the bulk count integrand
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem mul_exp_neg_quadratic_le_of_floor {N v h q : ℝ}
    (hN : 1≤N) (hh : 0<h) (hv : h≤v) (_hq : 0≤q) :
    q*Real.exp (-((N*v^2/128)*q^2))≤16/h := by
  have hV : h^2≤v^2 := pow_le_pow_left₀ hh.le hv 2
  have hNV : h^2≤N*v^2 := hV.trans (by nlinarith only [hN,sq_nonneg v])
  have hX : h*q/16≤Real.exp ((N*v^2/128)*q^2) := by
    have hExp := Real.add_one_le_exp ((N*v^2/128)*q^2)
    have hSquare := sq_nonneg (h*q/16-1)
    have hCoef := mul_le_mul_of_nonneg_right hNV (sq_nonneg q)
    nlinarith only [hExp,hSquare,hCoef]
  have hMul := mul_le_mul_of_nonneg_right hX (Real.exp_nonneg (-((N*v^2/128)*q^2)))
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hMul
  apply (le_div_iff₀ hh).2
  nlinarith only [hMul]

theorem weighted_verticalGaussian_le_half {N v h a : ℝ}
    (hN : 1≤N) (hh : 0<h) (hv : h≤v) (hvHi : v≤2) :
    (1+|a|)*Real.exp (-(N*v^2/64)*(|a|-v)^2)≤
      (3+16/h)*Real.exp (-((N/2)*v^2/64)*(|a|-v)^2) := by
  let q := |(|a|-v)|
  have hq : 0≤q := abs_nonneg _
  have hTri : |a|≤v+q := by
    have h := abs_sub_le (|a|) v 0
    simp only [sub_zero,abs_abs,abs_of_pos (hh.trans_le hv)] at h
    simpa only [add_comm] using h
  have hPoint := mul_exp_neg_quadratic_le_of_floor hN hh hv hq
  have hSq : q^2=(|a|-v)^2 := sq_abs _
  rw [hSq] at hPoint
  have hNP : 0≤N := by linarith only [hN]
  have hHalf : Real.exp (-((N/2)*v^2/64)*(|a|-v)^2)≤1 := Real.exp_le_one_iff.mpr (by
    have h := mul_nonneg (show 0≤(N/2)*v^2/64 by positivity)
      (sq_nonneg (|a|-v))
    nlinarith only [h])
  have hCoeff : (1+|a|)*Real.exp (-((N/2)*v^2/64)*(|a|-v)^2)≤3+16/h := by
    have hCompare : Real.exp (-((N/2)*v^2/64)*(|a|-v)^2)=Real.exp (-((N*v^2/128)*(|a|-v)^2)) := by
      congr 1
      ring
    rw [←hCompare] at hPoint
    have hMul := mul_le_mul_of_nonneg_right hTri
      (Real.exp_nonneg (-((N/2)*v^2/64)*(|a|-v)^2))
    have hV := mul_le_mul_of_nonneg_right hvHi
      (Real.exp_nonneg (-((N/2)*v^2/64)*(|a|-v)^2))
    nlinarith only [hMul,hV,hHalf,hPoint]
  have hExp : Real.exp (-(N*v^2/64)*(|a|-v)^2)=
      Real.exp (-((N/2)*v^2/64)*(|a|-v)^2)*Real.exp (-((N/2)*v^2/64)*(|a|-v)^2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [hExp,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hCoeff (Real.exp_nonneg _)

theorem integrable_circleVerticalGaussianMass_weighted_and_integral_le {N v r α h : ℝ}
    (hN : 2≤N) (hh : 0<h) (hv : h≤v) (hvHi : v≤2)
    (hr : 0<r) (hrHi : r≤2) (hα : α∈Ioo 0 Real.pi) (hv₂ : h≤r*Real.sin α) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let F (p : ℝ×ℝ) := (1+|p.2|)*circleVerticalGaussianMass N v r α p
    Integrable F (μ.prod volume) ∧
      (∫ p : ℝ×ℝ,F p ∂μ.prod volume)≤4096*(3+16/h)/h^2 := by
  intro μ F
  let C := 2*(3+16/h)
  have hC : 0≤C := by unfold C; positivity
  have hHalf : 0<N/2 := by linarith only [hN]
  obtain ⟨hGI,hGB⟩ := integrable_circleVerticalGaussianMass_and_integral_le hHalf (hh.trans_le hv) hr hrHi hα
  have hPoint (p : ℝ×ℝ) : F p≤C*circleVerticalGaussianMass (N/2) v r α p := by
    have hW := weighted_verticalGaussian_le_half (show 1≤N by linarith only [hN]) hh hv hvHi (a:=p.2)
    have hZ : Real.exp (-(N/2)*(r*Real.cos p.1-r*Real.cos α)^2)≤
        Real.exp (-((N/2)/2)*(r*Real.cos p.1-r*Real.cos α)^2) := by
      apply Real.exp_le_exp.mpr
      have h := mul_nonneg (show 0≤N by linarith only [hN]) (sq_nonneg (r*Real.cos p.1-r*Real.cos α))
      nlinarith only [h]
    unfold F circleVerticalGaussianMass
    calc
      _ = N*r*((1+|p.2|)*Real.exp (-(N*v^2/64)*(|p.2|-v)^2))*
          Real.exp (-(N/2)*(r*Real.cos p.1-r*Real.cos α)^2) := by ring
      _ ≤ N*r*((3+16/h)*Real.exp (-((N/2)*v^2/64)*(|p.2|-v)^2))*
          Real.exp (-((N/2)/2)*(r*Real.cos p.1-r*Real.cos α)^2) := by gcongr
      _ = _ := by unfold C; ring
  have hFN (p : ℝ×ℝ) : 0≤F p := by unfold F circleVerticalGaussianMass; positivity
  have hFM : Measurable F := by unfold F circleVerticalGaussianMass; fun_prop
  have hFI : Integrable F (μ.prod volume) := (hGI.const_mul C).mono' hFM.aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hFN p)]; exact hPoint p)
  refine ⟨hFI,(integral_mono_ae hFI (hGI.const_mul C) (ae_of_all _ hPoint)).trans ?_⟩
  rw [integral_const_mul]
  have hDen : h^2≤v*(r*Real.sin α) := by
    simpa only [pow_two] using mul_le_mul hv hv₂ hh.le (hh.trans_le hv).le
  calc
    _ ≤ C*(2048/(v*(r*Real.sin α))) := mul_le_mul_of_nonneg_left hGB hC
    _ ≤ C*(2048/h^2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hh) hDen) hC
    _ = _ := by unfold C; ring

end
end AggarwalHuang
