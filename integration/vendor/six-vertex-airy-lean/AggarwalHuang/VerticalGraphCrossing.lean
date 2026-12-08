import AggarwalHuang.VerticalGraphDslope

/-!
# Moving a second-order pole integral onto a vertical graph
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem integral_verticalGraph_doublePole_sub_eq
    (γ : VerticalGraph) {B : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℝ) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) (hc : z.re < c)
    (hVertical : Integrable (fun a : ℝ => f (verticalLinePoint c a)/(verticalLinePoint c a-z)^2))
    (hGraph : Integrable (fun a : ℝ => γ.velocity a*(f (γ.path a)/(γ.path a-z)^2)))
    {g : ℝ → ℝ} (hNeg : Tendsto g atBot (𝓝 0)) (hPos : Tendsto g atTop (𝓝 0))
    (hBound : ∀ u ∈ Icc (-(max B |c|)) (max B |c|), ∀ a : ℝ,
      ‖f (verticalLinePoint u a)‖ ≤ g a) :
    I*(∫ a : ℝ, f (verticalLinePoint c a)/(verticalLinePoint c a-z)^2)-
      (∫ a : ℝ, γ.velocity a*(f (γ.path a)/(γ.path a-z)^2)) =
        if (γ.path z.im).re < z.re then (2*Real.pi*I:ℂ)*deriv f z else 0 := by
  let V := VerticalGraph.vertical c
  let H := dslope (dslope f z) z
  let lo (n : ℕ) := z.im-(n:ℝ)
  let hi (n : ℕ) := z.im+(n:ℝ)
  let J (q : VerticalGraph) (h : ℂ → ℂ) (n : ℕ) :=
    ∫ a in lo n..hi n, q.velocity a*h (q.path a)
  let F (w : ℂ) := f w/(w-z)^2
  let P (w : ℂ) := (w-z)⁻¹
  let Q (w : ℂ) := ((w-z)^2)⁻¹
  have hV : (V.path z.im).re ≠ z.re := by
    simpa only [V,VerticalGraph.vertical,verticalLinePoint_re] using hc.ne'
  have hVR (a : ℝ) : |(V.path a).re| ≤ |c| := by simp [V,VerticalGraph.vertical]
  have hLow : Tendsto lo atTop atBot := tendsto_vertical_coord_neg z.im
  have hHigh : Tendsto hi atTop atTop := tendsto_vertical_coord_pos z.im
  have hRaw : Tendsto (fun n => J V F n-J γ F n) atTop
      (𝓝 (I*(∫ a : ℝ, f (verticalLinePoint c a)/(verticalLinePoint c a-z)^2)-
        (∫ a : ℝ, γ.velocity a*(f (γ.path a)/(γ.path a-z)^2)))) := by
    have hVInt : Integrable (fun a => V.velocity a*F (V.path a)) := hVertical.const_mul I
    have hL := (intervalIntegral_tendsto_integral hVInt hLow hHigh).sub
      (intervalIntegral_tendsto_integral hGraph hLow hHigh)
    simpa only [J,V,VerticalGraph.vertical,F,integral_const_mul] using hL
  have hH : Tendsto (fun n => J V H n-J γ H n) atTop (𝓝 0) := by
    have hL := (γ.tendsto_second_dslope_integral_sub_zero hB hf c z hNeg hPos hBound).neg
    simp only [neg_zero] at hL
    apply hL.congr
    intro n
    simp only [J,V,VerticalGraph.vertical,intervalIntegral.integral_const_mul]
    ring
  have hPP : Tendsto (fun n => J V P n-J γ P n) atTop
      (𝓝 ((Real.pi:ℂ)*I-
        (if z.re < (γ.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I)))) := by
    have hVL := V.tendsto_centered_inv_integral hVR z hV
    have hGL := γ.tendsto_centered_inv_integral hB z hz
    have hVc : z.re < (V.path z.im).re := by simpa only [V,VerticalGraph.vertical,verticalLinePoint_re] using hc
    simpa only [if_pos hVc,J,P,lo,hi] using hVL.sub hGL
  have hQQ : Tendsto (fun n => J V Q n-J γ Q n) atTop (𝓝 0) := by
    simpa only [sub_self,J,Q,lo,hi] using
      (V.tendsto_centered_inv_sq_integral z hV).sub (γ.tendsto_centered_inv_sq_integral z hz)
  have hFinite (n : ℕ) :
      J V F n-J γ F n =
        (J V H n-J γ H n)+deriv f z*(J V P n-J γ P n)+f z*(J V Q n-J γ Q n) := by
    have hInterval : lo n ≤ hi n := by dsimp only [lo,hi]; linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hVDecomp := V.integral_doublePole_decomposition hf z hV hInterval
    have hGDecomp := γ.integral_doublePole_decomposition hf z hz hInterval
    change J V F n = J V H n+deriv f z*J V P n+f z*J V Q n at hVDecomp
    change J γ F n = J γ H n+deriv f z*J γ P n+f z*J γ Q n at hGDecomp
    rw [hVDecomp,hGDecomp]
    ring
  have hSum := (hH.add (hPP.const_mul (deriv f z))).add (hQQ.const_mul (f z))
  have hValue :
      (0+deriv f z*((Real.pi:ℂ)*I-
        (if z.re < (γ.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I))))+f z*0 =
        if (γ.path z.im).re < z.re then (2*Real.pi*I:ℂ)*deriv f z else 0 := by
    by_cases h : (γ.path z.im).re < z.re
    · rw [if_pos h,if_neg h.not_gt]
      ring
    · have h' : z.re < (γ.path z.im).re := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hz)
      rw [if_neg h,if_pos h']
      ring
  rw [hValue] at hSum
  exact tendsto_nhds_unique hRaw (hSum.congr fun n => (hFinite n).symm)

end

end AggarwalHuang
