import AggarwalHuang.DysonMorseTriplePoleMoments

/-! # Three concrete planar pole majorants have quadratic triple-box moments -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

def threeCoordinatePoleVolume : Measure (ℝ×(ℝ×ℝ)) := (volume : Measure ℝ).prod (volume.prod volume)

def threeCoordinatePoleBox (R : ℝ) : Set (ℝ×(ℝ×ℝ)) :=
  Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)

def threeCoordinatePlanarPoleSum (k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (p : ℝ×(ℝ×ℝ)) : ℝ :=
  k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1)+
    k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2)+
    k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2)

theorem threeCoordinatePlanarPoleSum_nonneg {k₁ k₂ k₃ : ℝ}
    (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (p : ℝ×(ℝ×ℝ)) :
    0 ≤ threeCoordinatePlanarPoleSum k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃ p := by
  unfold threeCoordinatePlanarPoleSum simplePoleBoxKernel verticalPoleSlice
  positivity

theorem threeCoordinatePlanarPoleSum_integrable_integral_le {R k₁ k₂ k₃ : ℝ}
    (hR : 0 < R) (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    let H := threeCoordinatePlanarPoleSum k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃
    IntegrableOn H (threeCoordinatePoleBox R) threeCoordinatePoleVolume ∧
      (∫ p in threeCoordinatePoleBox R,H p ∂threeCoordinatePoleVolume) ≤ 100*(k₁+k₂+k₃)*R^2 := by
  intro H
  let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
  obtain ⟨hP₁,hB₁⟩ := integrable_simplePoleBoxKernel_and_integral_le hR a₁ b₁
  obtain ⟨hP₂,hB₂⟩ := integrable_simplePoleBoxKernel_and_integral_le hR a₂ b₂
  obtain ⟨hP₃,hB₃⟩ := integrable_simplePoleBoxKernel_and_integral_le hR a₃ b₃
  obtain ⟨hI₁,hE₁⟩ := triple_first_pair_lift_integrable_integral μ (simplePoleBoxKernel a₁ b₁) hP₁
  obtain ⟨hI₂,hE₂⟩ := triple_first_pair_lift_integrable_integral μ (simplePoleBoxKernel a₂ b₂) hP₂
  let E : (ℝ×(ℝ×ℝ)) ≃ᵐ (ℝ×(ℝ×ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm
  have hSwap : MeasurePreserving E (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ:=μ) (ν:=μ))
  have hI₂' : Integrable (fun p : ℝ×(ℝ×ℝ) => simplePoleBoxKernel a₂ b₂ (p.1,p.2.2)) (μ.prod (μ.prod μ)) := by
    exact hSwap.integrable_comp_of_integrable hI₂
  have hE₂' := hSwap.integral_comp' (fun p : ℝ×(ℝ×ℝ) => simplePoleBoxKernel a₂ b₂ (p.1,p.2.1))
  change (∫ p : ℝ×(ℝ×ℝ),simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∂μ.prod (μ.prod μ))=_ at hE₂'
  rw [hE₂] at hE₂'
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hI₃ : Integrable (fun p : ℝ×(ℝ×ℝ) => simplePoleBoxKernel a₃ b₃ p.2) (μ.prod (μ.prod μ)) := by
    simpa only [one_mul] using hOne.mul_prod hP₃
  have hE₃ := integral_prod_mul (μ:=μ) (ν:=μ.prod μ) (fun _ : ℝ => (1:ℝ)) (simplePoleBoxKernel a₃ b₃)
  simp only [one_mul,integral_const,smul_eq_mul,mul_one] at hE₃
  have hMass : μ.real univ=2*R := by
    dsimp only [μ]
    rw [measureReal_restrict_apply MeasurableSet.univ]
    simp only [univ_inter,Real.volume_real_Icc_of_le (neg_le_self hR.le)]
    ring
  rw [hMass] at hE₁ hE₂' hE₃
  have hT₁ : (∫ p : ℝ×(ℝ×ℝ),simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∂μ.prod (μ.prod μ)) ≤ 100*R^2 := by
    rw [hE₁]
    exact (mul_le_mul_of_nonneg_right hB₁ (by positivity : 0 ≤ 2*R)).trans_eq (by ring)
  have hT₂ : (∫ p : ℝ×(ℝ×ℝ),simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∂μ.prod (μ.prod μ)) ≤ 100*R^2 := by
    rw [hE₂']
    exact (mul_le_mul_of_nonneg_right hB₂ (by positivity : 0 ≤ 2*R)).trans_eq (by ring)
  have hT₃ : (∫ p : ℝ×(ℝ×ℝ),simplePoleBoxKernel a₃ b₃ p.2 ∂μ.prod (μ.prod μ)) ≤ 100*R^2 := by
    rw [hE₃]
    exact (mul_le_mul_of_nonneg_left hB₃ (by positivity : 0 ≤ 2*R)).trans_eq (by ring)
  have hIH : Integrable H (μ.prod (μ.prod μ)) :=
    ((hI₁.const_mul k₁).add (hI₂'.const_mul k₂)).add (hI₃.const_mul k₃)
  have hBH : (∫ p,H p ∂μ.prod (μ.prod μ)) ≤ 100*(k₁+k₂+k₃)*R^2 := by
    have h12 := integral_add (hI₁.const_mul k₁) (hI₂'.const_mul k₂)
    have h123 := integral_add ((hI₁.const_mul k₁).add (hI₂'.const_mul k₂)) (hI₃.const_mul k₃)
    simp only [Pi.add_apply] at h12 h123
    dsimp only [H,threeCoordinatePlanarPoleSum]
    rw [h123,h12,integral_const_mul,integral_const_mul,integral_const_mul]
    have hA := mul_le_mul_of_nonneg_left hT₁ h₁
    have hB := mul_le_mul_of_nonneg_left hT₂ h₂
    have hC := mul_le_mul_of_nonneg_left hT₃ h₃
    nlinarith only [hA,hB,hC]
  simpa only [IntegrableOn,threeCoordinatePoleVolume,threeCoordinatePoleBox,μ,Measure.prod_restrict] using And.intro hIH hBH

end
end AggarwalHuang
