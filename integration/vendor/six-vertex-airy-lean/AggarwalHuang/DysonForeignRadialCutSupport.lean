import AggarwalHuang.DysonSourceLocalTinyFarExponentialIntegral

/-! # Global support of the actual foreign-minus-own radial cut -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem tiny_phase_implies_tiny_radial_parameter {κ r ε s : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hε : 0 < ε) (hScale : κ*r^2/2=ε)
    (hPhase : κ*s^2/2 < ε/1000) : |s| < r/30 := by
  have hTinyScale : κ*(r/30)^2/2=ε/900 := by nlinarith only [hScale]
  have hCompare : κ*s^2/2 < κ*(r/30)^2/2 := by
    rw [hTinyScale]
    linarith only [hPhase,hε]
  have hSquare : s^2 < (r/30)^2 := (mul_lt_mul_iff_left₀ hκ).mp (by linarith only [hCompare])
  exact (sq_lt_sq₀ (abs_nonneg s) (by positivity : 0 ≤ r/30)).mp (by simpa only [sq_abs] using hSquare)

theorem DysonDescentGraphPhaseData.foreign_radial_cut_discrepancy_support
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ s,0 < (S s).im)
    (hPhase : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (S s).im).re < (S s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (S s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (S s).re) atBot atBot) (g : Bool) {s : ℝ}
    (hNe : dysonForeignRadialCutDiscrepancy DB.graph S g s ≠ 0) :
    ‖dysonSaddleHessian x u₁ v₁‖*s^2/2 < (P^2)⁻¹/1000 ∧
      |s| < dysonResidueRadialCutoff x u₁ v₁ P/30 := by
  have hEven (y : ℝ) : (DB.graph.path (-y)).re=(DB.graph.path y).re := by rw [DB.reflection];rfl
  have hOwnValue : verticalGraphCutValue D.graph (S s)=(if 0 < s then 1 else 0) := by
    unfold verticalGraphCutValue
    simp only [hOwn]
  have hDifferent : ((DB.graph.path (S s).im).re < (S s).re) ≠
      ((D.graph.path (S s).im).re < (S s).re) := by
    intro hEq
    have hValues : verticalGraphCutValue DB.graph (S s)=verticalGraphCutValue D.graph (S s) := by
      unfold verticalGraphCutValue
      simp only [hEq]
    apply hNe
    unfold dysonForeignRadialCutDiscrepancy
    rw [verticalGraphCutValue_dysonConjugateIf DB.graph hEven,hValues,hOwnValue,sub_self]
  have hSmall := dyson_radial_different_mixed_cuts_implies_small_phase x ht hv₂ hv₁ hMass₂ hMass₁
    hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift)
    DB.graph D.graph DB.bounded_re D.bounded_re DB.phase D.phase S hS hUpper hPhase hRight hLeft hDifferent
  have hP0 : 0 < P := by linarith only [hP]
  have hH : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  exact ⟨hSmall,tiny_phase_implies_tiny_radial_parameter hH hr (by positivity) hScale hSmall⟩

theorem cut_weighted_product_extend_from_tiny_interval {ρ R : ℝ} (hρR : ρ ≤ R)
    (μ ν : Measure ℝ) {U : Set ℝ} (hU : MeasurableSet U)
    (τ : ℝ → ℂ) (K : ℝ×ℝ → ℂ) (hSupport : ∀ s,τ s ≠ 0 → |s| < ρ)
    (hI : IntegrableOn (fun p : ℝ×ℝ => τ p.1*K p) (Icc (-ρ) ρ ×ˢ U) (μ.prod ν)) :
    IntegrableOn (fun p : ℝ×ℝ => τ p.1*K p) (Icc (-R) R ×ˢ U) (μ.prod ν) ∧
      (∫ p in Icc (-R) R ×ˢ U,‖τ p.1*K p‖ ∂μ.prod ν)=
        (∫ p in Icc (-ρ) ρ ×ˢ U,‖τ p.1*K p‖ ∂μ.prod ν) ∧
      (∫ p in Icc (-R) R ×ˢ U,τ p.1*K p ∂μ.prod ν)=
        (∫ p in Icc (-ρ) ρ ×ˢ U,τ p.1*K p ∂μ.prod ν) := by
  have hSub : Icc (-ρ) ρ ×ˢ U ⊆ Icc (-R) R ×ˢ U := by
    intro p hp
    exact ⟨⟨by linarith only [hp.1.1,hρR],hp.1.2.trans hρR⟩,hp.2⟩
  have hZero (p : ℝ×ℝ) (hp : p ∈ (Icc (-R) R ×ˢ U) \ (Icc (-ρ) ρ ×ˢ U)) : τ p.1*K p=0 := by
    have hτ : τ p.1=0 := by
      by_contra hNe
      have hTiny := abs_lt.mp (hSupport p.1 hNe)
      exact hp.2 ⟨⟨hTiny.1.le,hTiny.2.le⟩,hp.1.2⟩
    rw [hτ,zero_mul]
  have hMeas : MeasurableSet (Icc (-R) R ×ˢ U) := measurableSet_Icc.prod hU
  refine ⟨hI.of_ae_diff_eq_zero hMeas.nullMeasurableSet (ae_of_all _ fun p hp => hZero p hp),?_,?_⟩
  · exact setIntegral_eq_of_subset_of_forall_diff_eq_zero hMeas hSub (fun p hp => by rw [hZero p hp,norm_zero])
  · exact setIntegral_eq_of_subset_of_forall_diff_eq_zero hMeas hSub hZero

end
end AggarwalHuang
