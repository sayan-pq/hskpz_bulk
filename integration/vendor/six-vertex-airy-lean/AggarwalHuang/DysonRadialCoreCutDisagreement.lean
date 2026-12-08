import AggarwalHuang.DysonResidueStripDiscrepancy
import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance
import AggarwalHuang.DysonResidueRadialCutoff

/-! # The true foreign core-cut error is supported inside one-thirtieth of its radius -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonDescentGraphPhaseData.foreign_core_cut_disagreement_radius
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D₂.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    (hRight : Tendsto (fun p => (S p).re) atTop atTop)
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot) (e : Bool) (p : ℝ)
    (hError : verticalGraphCutValue D₁.graph (dysonConjugateIf e (S p)) ≠ (if 0 < p then 1 else 0)) :
    |p| < dysonResidueRadialCutoff x u₂ v₂ P/30 := by
  let r := dysonResidueRadialCutoff x u₂ v₂ P
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u₂ hv₂
    (by linarith only [hP] : 0 < P)).1
  have hScale : ‖dysonSaddleHessian x u₂ v₂‖*r^2/2=(P^2)⁻¹ :=
    (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0 < P)).2
  have hκ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ :=
    (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hDifferent : ((D₁.graph.path (S p).im).re<(S p).re) ≠ ((D₂.graph.path (S p).im).re<(S p).re) := by
    intro he
    apply hError
    dsimp only [verticalGraphCutValue]
    simp only [D₁.graph_re_conjugateIf,re_dysonConjugateIf,he,hOwnCut p]
  have hSmall := dyson_radial_different_mixed_cuts_implies_small_phase x ht hv₁ hv₂ hMass₁ hMass₂
    hP hN hT hInv hA hAP hX ha hb hShift D₁.graph D₂.graph D₁.bounded_re D₂.bounded_re
    D₁.phase D₂.phase S hS hUpper hPhase hRight hLeft hDifferent
  have hSq : 1000*p^2 < r^2 := by
    apply (mul_lt_mul_iff_right₀ hκ).mp
    nlinarith only [hSmall,hScale]
  by_contra hBad
  have hLo : r ≤ 30*|p| := by linarith only [le_of_not_gt hBad]
  have hPow := pow_le_pow_left₀ hr.le hLo 2
  rw [mul_pow,sq_abs] at hPow
  nlinarith only [hSq,hPow,sq_nonneg p]

end
end AggarwalHuang
