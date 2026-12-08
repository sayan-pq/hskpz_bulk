import AggarwalHuang.TriangleThreePoleInequality
import AggarwalHuang.ThreeCoordinatePlanarPoleIntegral
import AggarwalHuang.DyadicShellCoreLogBudget

/-! # Actual triple-pole shells controlled by concrete planar majorants -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

def threeCoordinatePoleRadius (D₁ D₂ D₃ : ℝ×(ℝ×ℝ) → ℝ) (p : ℝ×(ℝ×ℝ)) : ℝ :=
  max (D₁ p) (max (D₂ p) (D₃ p))

theorem threeCoordinatePole_shell_integrable_integral_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {S : Set (ℝ×(ℝ×ℝ))} (hS : MeasurableSet S) (D₁ D₂ D₃ : ℝ×(ℝ×ℝ) → ℝ)
    {A C r k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (hr : 0 < r) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    {F : ℝ×(ℝ×ℝ) → 𝔼}
    (hM : AEStronglyMeasurable F (threeCoordinatePoleVolume.restrict S))
    (hTriangle : ∀ p ∈ S,0 ≤ D₁ p ∧ 0 ≤ D₂ p ∧ 0 ≤ D₃ p ∧
      D₁ p ≤ D₂ p+D₃ p ∧ D₂ p ≤ D₁ p+D₃ p ∧ D₃ p ≤ D₁ p+D₂ p)
    (hRadius : ∀ p ∈ S,r ≤ threeCoordinatePoleRadius D₁ D₂ D₃ p ∧ threeCoordinatePoleRadius D₁ D₂ D₃ p ≤ 2*r)
    (hCoord : ∀ p ∈ S,|p.1| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p ∧
      |p.2.1| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p ∧ |p.2.2| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p)
    (hPairs : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,
      (D₁ p)⁻¹ ≤ k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∧
      (D₂ p)⁻¹ ≤ k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∧
      (D₃ p)⁻¹ ≤ k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2))
    (hDom : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,‖F p‖ ≤ A/(D₁ p*D₂ p*D₃ p)) :
    IntegrableOn F S threeCoordinatePoleVolume ∧
      (∫ p in S,‖F p‖ ∂threeCoordinatePoleVolume) ≤ 400*A*(k₁+k₂+k₃)*C^2 := by
  let L := 2*C*r
  let T := threeCoordinatePoleBox L
  let H := threeCoordinatePlanarPoleSum k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃
  have hL : 0 < L := by dsimp only [L];positivity
  have hSub : S ⊆ T := by
    intro p hp
    have h := mul_le_mul_of_nonneg_left (hRadius p hp).2 hC.le
    have hEq : C*(2*r)=L := by dsimp only [L];ring
    rw [hEq] at h
    exact ⟨abs_le.mp ((hCoord p hp).1.trans h),abs_le.mp ((hCoord p hp).2.1.trans h),
      abs_le.mp ((hCoord p hp).2.2.trans h)⟩
  obtain ⟨hHI,hHB⟩ := threeCoordinatePlanarPoleSum_integrable_integral_le hL hk₁ hk₂ hk₃ a₁ b₁ a₂ b₂ a₃ b₃
  have hNonneg (p : ℝ×(ℝ×ℝ)) : 0 ≤ H p :=
    threeCoordinatePlanarPoleSum_nonneg hk₁ hk₂ hk₃ _ _ _ _ _ _ p
  have hBound : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,‖F p‖ ≤ (A/r^2)*H p := by
    filter_upwards [ae_restrict_mem hS,hPairs,hDom] with p hp hPair hFp
    let M := threeCoordinatePoleRadius D₁ D₂ D₃ p
    have hMP : 0 < M := hr.trans_le (hRadius p hp).1
    obtain ⟨h₁,h₂,h₃,h₁₂,h₂₁,h₃₁⟩ := hTriangle p hp
    have hTri := inv_triangle_product_le_max_sq_inv_sum h₁ h₂ h₃ h₁₂ h₂₁ h₃₁
    have hSum : (D₁ p)⁻¹+(D₂ p)⁻¹+(D₃ p)⁻¹ ≤ H p := by
      dsimp only [H,threeCoordinatePlanarPoleSum]
      linarith only [hPair.1,hPair.2.1,hPair.2.2]
    have hInv := pow_le_pow_left₀ (inv_nonneg.mpr hMP.le) (inv_anti₀ hr (hRadius p hp).1) 2
    have hLast := mul_le_mul hInv hSum
      (by positivity : 0 ≤ (D₁ p)⁻¹+(D₂ p)⁻¹+(D₃ p)⁻¹) (by positivity : 0 ≤ r⁻¹^2)
    have hProduct : (D₁ p*D₂ p*D₃ p)⁻¹ ≤ r⁻¹^2*H p := hTri.trans hLast
    have hScaled := mul_le_mul_of_nonneg_left hProduct hA
    exact hFp.trans (by
      convert hScaled using 1
      · rw [div_eq_mul_inv]
      · rw [div_eq_mul_inv,inv_pow]
        ring)
  have hMajorFull : IntegrableOn (fun p => (A/r^2)*H p) T threeCoordinatePoleVolume := hHI.const_mul (A/r^2)
  have hMajor : IntegrableOn (fun p => (A/r^2)*H p) S threeCoordinatePoleVolume := hMajorFull.mono_set hSub
  have hI : IntegrableOn F S threeCoordinatePoleVolume := hMajor.mono' hM hBound
  have hCompare := integral_mono_ae hI.norm hMajor hBound
  rw [integral_const_mul] at hCompare
  have hSetCompare := setIntegral_mono_set hHI (ae_of_all _ hNonneg) (ae_of_all _ fun _ hmem => hSub hmem)
  have hWhole := mul_le_mul_of_nonneg_left (hSetCompare.trans hHB) (by positivity : 0 ≤ A/r^2)
  have hExact : (A/r^2)*(100*(k₁+k₂+k₃)*L^2)=400*A*(k₁+k₂+k₃)*C^2 := by
    dsimp only [L]
    field_simp [hr.ne']
    ring
  exact ⟨hI,hCompare.trans (hWhole.trans_eq hExact)⟩

end
end AggarwalHuang
