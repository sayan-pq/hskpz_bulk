import AggarwalHuang.ThreeCoordinatePoleShellIntegral

/-! # A source-controlled logarithmic sum of genuine three-dimensional pole shells -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem threeCoordinatePole_integrable_integral_norm_le_source_log
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {S : Set (ℝ×(ℝ×ℝ))} (hS : MeasurableSet S) (D₁ D₂ D₃ : ℝ×(ℝ×ℝ) → ℝ)
    (hD₁ : Measurable D₁) (hD₂ : Measurable D₂) (hD₃ : Measurable D₃)
    {A C δ R P k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (hδ : 0 < δ) (hδR : δ ≤ R) (hP : 2 ≤ P)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hLower : (140000*P^10)⁻¹ ≤ δ) (hUpper : R ≤ 4*P)
    {F : ℝ×(ℝ×ℝ) → 𝔼}
    (hM : AEStronglyMeasurable F (threeCoordinatePoleVolume.restrict S))
    (hTriangle : ∀ p ∈ S,0 ≤ D₁ p ∧ 0 ≤ D₂ p ∧ 0 ≤ D₃ p ∧
      D₁ p ≤ D₂ p+D₃ p ∧ D₂ p ≤ D₁ p+D₃ p ∧ D₃ p ≤ D₁ p+D₂ p)
    (hRadius : ∀ p ∈ S,δ ≤ threeCoordinatePoleRadius D₁ D₂ D₃ p ∧ threeCoordinatePoleRadius D₁ D₂ D₃ p ≤ R)
    (hCoord : ∀ p ∈ S,|p.1| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p ∧
      |p.2.1| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p ∧ |p.2.2| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p)
    (hPairs : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,
      (D₁ p)⁻¹ ≤ k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∧
      (D₂ p)⁻¹ ≤ k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∧
      (D₃ p)⁻¹ ≤ k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2))
    (hDom : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,‖F p‖ ≤ A/(D₁ p*D₂ p*D₃ p)) :
    IntegrableOn F S threeCoordinatePoleVolume ∧
      (∫ p in S,‖F p‖ ∂threeCoordinatePoleVolume) ≤ 26400*A*(k₁+k₂+k₃)*C^2*Real.log P := by
  let ρ := threeCoordinatePoleRadius D₁ D₂ D₃
  let μ := threeCoordinatePoleVolume.restrict S
  have hρ : Measurable ρ := hD₁.max (hD₂.max hD₃)
  have hShell (i : ℕ) :
      IntegrableOn (fun p => ‖F p‖) (dyadicShell ρ δ i) μ ∧
        (∫ p in dyadicShell ρ δ i,‖F p‖ ∂μ) ≤ 400*A*(k₁+k₂+k₃)*C^2 := by
    let T := S ∩ dyadicShell ρ δ i
    have hShellM : MeasurableSet (dyadicShell ρ δ i) := measurableSet_dyadicShell hρ δ i
    have hT : MeasurableSet T := hS.inter hShellM
    have hEq : μ.restrict (dyadicShell ρ δ i)=threeCoordinatePoleVolume.restrict T := by
      dsimp only [μ,T]
      rw [Measure.restrict_restrict hShellM,inter_comm]
    have hMT : AEStronglyMeasurable F (threeCoordinatePoleVolume.restrict T) :=
      hM.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hPairsT : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict T,
        (D₁ p)⁻¹ ≤ k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∧
        (D₂ p)⁻¹ ≤ k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∧
        (D₃ p)⁻¹ ≤ k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2) := by
      have h : ∀ᵐ p ∂μ.restrict (dyadicShell ρ δ i),
          (D₁ p)⁻¹ ≤ k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∧
          (D₂ p)⁻¹ ≤ k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∧
          (D₃ p)⁻¹ ≤ k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2) := ae_restrict_of_ae hPairs
      rwa [hEq] at h
    have hDomT : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict T,‖F p‖ ≤ A/(D₁ p*D₂ p*D₃ p) := by
      have h : ∀ᵐ p ∂μ.restrict (dyadicShell ρ δ i),‖F p‖ ≤ A/(D₁ p*D₂ p*D₃ p) := ae_restrict_of_ae hDom
      rwa [hEq] at h
    obtain ⟨hI,hB⟩ := threeCoordinatePole_shell_integrable_integral_norm_le hT D₁ D₂ D₃ hA hC
      (by positivity : 0 < δ*(2:ℝ)^i) hk₁ hk₂ hk₃ hMT
      (fun p hp => hTriangle p hp.1)
      (fun p hp => ⟨hp.2.1,by
        have h := hp.2.2.le
        change threeCoordinatePoleRadius D₁ D₂ D₃ p ≤ 2*(δ*2^i)
        exact h.trans_eq (by rw [pow_succ];ring)⟩)
      (fun p hp => hCoord p hp.1) hPairsT hDomT
    change Integrable _ (μ.restrict _) ∧ _
    rw [hEq]
    exact ⟨hI.norm,hB⟩
  obtain ⟨hI,hB⟩ := integrable_and_integral_le_core_log_of_dyadic_shell_bounds μ ρ hρ hP hδ hδR
    (by positivity : 0 ≤ 400*A*(k₁+k₂+k₃)*C^2) hLower hUpper
    ((ae_restrict_mem hS).mono hRadius) (fun i _ => (hShell i).1) (fun i _ => (hShell i).2)
  refine ⟨(integrable_norm_iff hM).mp hI,?_⟩
  exact hB.trans_eq (by ring)

end
end AggarwalHuang
