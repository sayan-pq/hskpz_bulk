import AggarwalHuang.DysonReflectedAscentUniformTail

/-! # Reflected resolvent tails on the actual radial left ascent -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem eventually_dyson_radial_left_reflected_tail_integrable_bound
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (hSource : ∀ i,|x i| ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) (B : ℝ) :
    let W := dysonRadialPhaseBranch (fun r => S (-r))
      (hS.comp continuous_neg) ‖dysonSaddleHessian x u v‖
    let U := positiveCurveExtension W (stieltjesSpectralPoint u v)
    let V := fun q => (deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (U q))⁻¹
    (∀ᶠ a in atTop,0 < a ∧ ∀ w : ℂ,|w.re| ≤ B →
      IntegrableOn (fun q => V q/(w-U q)-conj (V q)/(w-conj (U q))) (Ioi a) volume ∧
      (∫ q in Ioi a,‖V q/(w-U q)-conj (V q)/(w-conj (U q))‖) ≤
        24*t*((m+1:ℕ):ℝ)*Real.pi/(-(U a).re)^2) ∧
    Tendsto (fun a => 24*t*((m+1:ℕ):ℝ)*Real.pi/(-(U a).re)^2) atTop (𝓝 0) := by
  intro W U V
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hNegPhase (r : ℝ) :
      finiteDysonPhase t (dysonGraphEdge t x u v) x (S (-r))=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
          ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) := by
    simpa only [neg_sq] using hPhase (-r)
  have hW := dysonRadialPhaseBranch_properties x hv (fun r => S (-r))
    (hS.comp continuous_neg) (fun r => hUpper (-r)) hNegPhase
  have hEnd := tendsto_dysonRadialPhaseBranch_left_real_end S hS hH hLeft
    (stieltjesSpectralPoint u v)
  have hCount : ((m+1:ℕ):ℝ) ≤ P := by simpa only [Nat.cast_add,Nat.cast_one,criticalCount] using hN
  refine ⟨?_,tendsto_reflected_ascent_left_tail_budget_zero U hEnd _⟩
  exact eventually_dyson_reflected_left_ascent_tail_integrable_bound x ht hv hMass
    (by linarith only [hP]) hCount hT hSource hE (phase_quarter_band_nonnegative k hBand)
      W hW.1 hW.2 hEnd B

end
end AggarwalHuang
