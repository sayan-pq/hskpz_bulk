import AggarwalHuang.DysonInnerPhaseBound
import AggarwalHuang.DysonContourArcs

/-!
# Exponentially small contributions away from the saddle
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem norm_dysonFarArcIntegral_le {a p b h Q : ℝ}
    (hap : a ≤ p) (hpb : p ≤ b) (hh : 0 < h) (γ : DysonContourArc a b)
    (hRe : ∀ s ∈ Icc a p, (γ.path s).re ≤ b)
    (Φ : ℂ → ℂ) (W : ℂ) (hW : W.re = 1)
    (hPhase : ∀ s ∈ Icc a p, Q ≤ (Φ ((γ.path s-(b:ℂ))/(h:ℂ))).re) :
    ‖∫ s in a..p, γ.velocity s*Complex.exp (-Φ ((γ.path s-(b:ℂ))/(h:ℂ)))/
      ((b:ℂ)+(h:ℂ)*W-γ.path s)‖ ≤
      (Real.exp (-Q)/h)*(∫ s in a..p, ‖γ.velocity s‖) := by
  let C := Real.exp (-Q)/h
  have hInt : IntervalIntegrable γ.velocity volume a p := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hap enorm_ne_top).mpr
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (hap.trans hpb) enorm_ne_top).mp
      γ.intervalIntegrable_velocity).mono_set (Icc_subset_Icc le_rfl hpb)
  have hBound : ∀ s ∈ Icc a p,
      ‖γ.velocity s*Complex.exp (-Φ ((γ.path s-(b:ℂ))/(h:ℂ)))/
        ((b:ℂ)+(h:ℂ)*W-γ.path s)‖ ≤ C*‖γ.velocity s‖ := by
    intro s hs
    have hDen : h ≤ ‖(b:ℂ)+(h:ℂ)*W-γ.path s‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,hW,mul_one]
      linarith [hRe s hs]
    rw [norm_div,norm_mul,Complex.norm_exp,Complex.neg_re]
    calc
      _ ≤ (‖γ.velocity s‖*Real.exp (-Q))/h :=
        div_le_div₀ (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hPhase s hs))) (norm_nonneg _))
          hh hDen
      _ = _ := by dsimp only [C]; ring
  have h := intervalIntegral.norm_integral_le_of_norm_le hap
    (ae_of_all _ fun s hs => hBound s (Ioc_subset_Icc_self hs)) (hInt.norm.const_mul C)
  simpa only [intervalIntegral.integral_const_mul] using h

theorem tendsto_dysonFarArcPrefactor_zero {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j => Real.exp (-c*criticalCount (m j))/dysonSaddleStep (m j)) atTop (𝓝 0) := by
  have hCount : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/3) c hc).comp (hCount.comp hm)
  refine h.congr ?_
  intro j
  simp only [Function.comp_def,dysonSaddleStep,criticalTimeScale,div_inv_eq_mul,mul_comm]

end

end AggarwalHuang
