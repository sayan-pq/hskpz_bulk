import AggarwalHuang.DysonRadialAscentHeightLevels

/-! # Exceptional levels on either finite closed radial arm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section

theorem dyson_closed_radial_arm_real_projection {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v r T : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (S : ℝ → ℂ) (hS : Continuous S)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot)
    (hRight : Tendsto (fun p => (S p).re) atTop atTop)
    (hr : 0 < r) (hrT : r ≤ T) (left : Bool) (c : ℝ) :
    MeromorphicOn (fun p => (S p).re)
      (uIcc (if left then -T else r) (if left then -r else T)) ∧
      ({p ∈ dysonClosedRadialArmInterval r T left | (S p).re=c} : Set ℝ).Countable ∧
      ∀ᵐ p ∂volume.restrict (dysonClosedRadialArmInterval r T left),(S p).re ≠ c := by
  cases left
  · exact dyson_radial_real_projection_meromorphic_countable_and_ae_ne x ht hv hMass S hS hUpper
      hPhase hLeft hRight hrT (Or.inr hr) c
  · exact dyson_radial_real_projection_meromorphic_countable_and_ae_ne x ht hv hMass S hS hUpper
      hPhase hLeft hRight (neg_le_neg hrT) (Or.inl (neg_neg_of_pos hr)) c

theorem dyson_distinct_closed_radial_arm_ae_avoids_whole_curve {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r T : ℝ}
    (ht : 0 < t) (hv₂ : 0 < v₂) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (S₁ S₂ : ℝ → ℂ) (hS₂ : Continuous S₂) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hr : 0 < r) (hrT : r ≤ T) (left : Bool) :
    ∀ᵐ q ∂volume.restrict (dysonClosedRadialArmInterval r T left),
      ∀ p : ℝ,S₁ p ≠ S₂ q := by
  cases left
  · exact dyson_distinct_radial_ascent_ae_avoids_whole_curve x ht hv₂ hMass₂ hObs S₁ S₂ hS₂ hUpper₂
      hPhase₁ hPhase₂ hrT (Or.inr hr)
  · exact dyson_distinct_radial_ascent_ae_avoids_whole_curve x ht hv₂ hMass₂ hObs S₁ S₂ hS₂ hUpper₂
      hPhase₁ hPhase₂ (neg_le_neg hrT) (Or.inl (neg_neg_of_pos hr))

end
end AggarwalHuang
