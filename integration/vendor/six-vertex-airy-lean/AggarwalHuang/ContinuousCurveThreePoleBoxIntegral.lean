import AggarwalHuang.ThreeCoordinatePoleSourceLogIntegral
import AggarwalHuang.SetIntegralSupportTransfer

/-! # Local continuous curves suffice for the actual cut-supported triple-box bound -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def curveTripleDistance12 (W Z : ℝ → ℂ) (p : ℝ×(ℝ×ℝ)) : ℝ := ‖W p.1-Z p.2.1‖
def curveTripleDistance13 (W Z : ℝ → ℂ) (p : ℝ×(ℝ×ℝ)) : ℝ := ‖W p.1-Z p.2.2‖
def curveTripleDistance23 (W Z : ℝ → ℂ) (p : ℝ×(ℝ×ℝ)) : ℝ := ‖W p.2.1-Z p.2.2‖

theorem measurableSet_continuousCurve_cut_support (Z₁ Z₂ : ℝ → ℂ) {ρ : ℝ}
    (hZ₁ : ContinuousOn Z₁ (Icc (-ρ) ρ)) (hZ₂ : ContinuousOn Z₂ (Icc (-ρ) ρ))
    (χ : ℂ → ℂ) (hχ : Measurable χ) :
    MeasurableSet (threeCoordinatePoleBox ρ ∩ {p | χ (Z₁ p.2.1)-χ (Z₂ p.2.2) ≠ 0}) := by
  let Z₁₀ := (Icc (-ρ) ρ).piecewise Z₁ (fun _ => (0:ℂ))
  let Z₂₀ := (Icc (-ρ) ρ).piecewise Z₂ (fun _ => (0:ℂ))
  have hZ₁₀ : Measurable Z₁₀ := hZ₁.measurable_piecewise continuousOn_const measurableSet_Icc
  have hZ₂₀ : Measurable Z₂₀ := hZ₂.measurable_piecewise continuousOn_const measurableSet_Icc
  have hMeas : Measurable (fun p : ℝ×(ℝ×ℝ) => χ (Z₁₀ p.2.1)-χ (Z₂₀ p.2.2)) := by fun_prop
  have hB : MeasurableSet (threeCoordinatePoleBox ρ) := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hSM := hB.inter ((measurableSet_eq_fun hMeas (measurable_const : Measurable (fun _ : ℝ×(ℝ×ℝ) => (0:ℂ)))).compl)
  convert hSM using 1
  ext p
  by_cases hp : p ∈ threeCoordinatePoleBox ρ
  · simp only [mem_inter_iff,hp,true_and,mem_compl_iff,mem_setOf_eq]
    rw [show Z₁₀ p.2.1=Z₁ p.2.1 from if_pos hp.2.1,show Z₂₀ p.2.2=Z₂ p.2.2 from if_pos hp.2.2]
  · simp only [mem_inter_iff,hp,false_and]

theorem continuousCurve_threePole_full_box_integrable_integral_norm_le_source_log
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    (W Z₁ Z₂ : ℝ → ℂ) {ρ A C δ R P k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hW : ContinuousOn W (Icc (-ρ) ρ)) (hZ₁ : ContinuousOn Z₁ (Icc (-ρ) ρ))
    (hZ₂ : ContinuousOn Z₂ (Icc (-ρ) ρ)) (χ : ℂ → ℂ) (hχ : Measurable χ)
    (hA : 0 ≤ A) (hC : 0 < C) (hδ : 0 < δ) (hδR : δ ≤ R) (hP : 2 ≤ P)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hLower : (140000*P^10)⁻¹ ≤ δ) (hUpper : R ≤ 4*P) (F : ℝ×(ℝ×ℝ) → 𝔼) :
    let B := threeCoordinatePoleBox ρ
    let S := B ∩ {p | χ (Z₁ p.2.1)-χ (Z₂ p.2.2) ≠ 0}
    let D₁ := curveTripleDistance12 W Z₁
    let D₂ := curveTripleDistance13 W Z₂
    let D₃ := curveTripleDistance23 Z₁ Z₂
    AEStronglyMeasurable F (threeCoordinatePoleVolume.restrict B) →
    (∀ p ∈ S,δ ≤ threeCoordinatePoleRadius D₁ D₂ D₃ p ∧ threeCoordinatePoleRadius D₁ D₂ D₃ p ≤ R) →
    (∀ p ∈ S,|p.1| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p ∧
      |p.2.1| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p ∧ |p.2.2| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p) →
    (∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,
      (D₁ p)⁻¹ ≤ k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∧
      (D₂ p)⁻¹ ≤ k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∧
      (D₃ p)⁻¹ ≤ k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2)) →
    (∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,‖F p‖ ≤ A/(D₁ p*D₂ p*D₃ p)) →
    (∀ p ∈ B,p ∉ S → F p=0) →
    IntegrableOn F B threeCoordinatePoleVolume ∧
      (∫ p in B,‖F p‖ ∂threeCoordinatePoleVolume) ≤ 26400*A*(k₁+k₂+k₃)*C^2*Real.log P := by
  intro B S D₁ D₂ D₃ hM hRadius hCoord hPairs hDom hZero
  let J := Icc (-ρ) ρ
  let W₀ := J.piecewise W (fun _ => (0:ℂ))
  let Z₁₀ := J.piecewise Z₁ (fun _ => (0:ℂ))
  let Z₂₀ := J.piecewise Z₂ (fun _ => (0:ℂ))
  let E₁ := curveTripleDistance12 W₀ Z₁₀
  let E₂ := curveTripleDistance13 W₀ Z₂₀
  let E₃ := curveTripleDistance23 Z₁₀ Z₂₀
  have hW₀ : Measurable W₀ := hW.measurable_piecewise continuousOn_const measurableSet_Icc
  have hZ₁₀ : Measurable Z₁₀ := hZ₁.measurable_piecewise continuousOn_const measurableSet_Icc
  have hZ₂₀ : Measurable Z₂₀ := hZ₂.measurable_piecewise continuousOn_const measurableSet_Icc
  have hE₁ : Measurable E₁ := by
    change Measurable (fun p : ℝ×(ℝ×ℝ) => ‖W₀ p.1-Z₁₀ p.2.1‖)
    fun_prop
  have hE₂ : Measurable E₂ := by
    change Measurable (fun p : ℝ×(ℝ×ℝ) => ‖W₀ p.1-Z₂₀ p.2.2‖)
    fun_prop
  have hE₃ : Measurable E₃ := by
    change Measurable (fun p : ℝ×(ℝ×ℝ) => ‖Z₁₀ p.2.1-Z₂₀ p.2.2‖)
    fun_prop
  have hB : MeasurableSet B := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hWPoint (p : ℝ×(ℝ×ℝ)) (hp : p ∈ B) : W₀ p.1=W p.1 := by exact if_pos (show p.1 ∈ J from hp.1)
  have hZ₁Point (p : ℝ×(ℝ×ℝ)) (hp : p ∈ B) : Z₁₀ p.2.1=Z₁ p.2.1 := by exact if_pos (show p.2.1 ∈ J from hp.2.1)
  have hZ₂Point (p : ℝ×(ℝ×ℝ)) (hp : p ∈ B) : Z₂₀ p.2.2=Z₂ p.2.2 := by exact if_pos (show p.2.2 ∈ J from hp.2.2)
  have hDist (p : ℝ×(ℝ×ℝ)) (hp : p ∈ B) : E₁ p=D₁ p ∧ E₂ p=D₂ p ∧ E₃ p=D₃ p := by
    dsimp only [E₁,E₂,E₃,D₁,D₂,D₃,curveTripleDistance12,curveTripleDistance13,curveTripleDistance23]
    rw [hWPoint p hp,hZ₁Point p hp,hZ₂Point p hp]
    exact ⟨rfl,rfl,rfl⟩
  have hS : MeasurableSet S := measurableSet_continuousCurve_cut_support Z₁ Z₂ hZ₁ hZ₂ χ hχ
  have hSub : S ⊆ B := inter_subset_left
  have hM' := hM.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hRadius' (p : ℝ×(ℝ×ℝ)) (hp : p ∈ S) :
      δ ≤ threeCoordinatePoleRadius E₁ E₂ E₃ p ∧ threeCoordinatePoleRadius E₁ E₂ E₃ p ≤ R := by
    dsimp only [threeCoordinatePoleRadius]
    rw [(hDist p hp.1).1,(hDist p hp.1).2.1,(hDist p hp.1).2.2]
    exact hRadius p hp
  have hCoord' (p : ℝ×(ℝ×ℝ)) (hp : p ∈ S) :
      |p.1| ≤ C*threeCoordinatePoleRadius E₁ E₂ E₃ p ∧ |p.2.1| ≤ C*threeCoordinatePoleRadius E₁ E₂ E₃ p ∧
        |p.2.2| ≤ C*threeCoordinatePoleRadius E₁ E₂ E₃ p := by
    dsimp only [threeCoordinatePoleRadius]
    rw [(hDist p hp.1).1,(hDist p hp.1).2.1,(hDist p hp.1).2.2]
    exact hCoord p hp
  have hTriangle (p : ℝ×(ℝ×ℝ)) (_hp : p ∈ S) : 0 ≤ E₁ p ∧ 0 ≤ E₂ p ∧ 0 ≤ E₃ p ∧
      E₁ p ≤ E₂ p+E₃ p ∧ E₂ p ≤ E₁ p+E₃ p ∧ E₃ p ≤ E₁ p+E₂ p := by
    dsimp only [E₁,E₂,E₃,curveTripleDistance12,curveTripleDistance13,curveTripleDistance23]
    refine ⟨norm_nonneg _,norm_nonneg _,norm_nonneg _,?_,?_,?_⟩
    · have h := norm_add_le (W₀ p.1-Z₂₀ p.2.2) (Z₂₀ p.2.2-Z₁₀ p.2.1)
      rw [sub_add_sub_cancel,norm_sub_rev (Z₂₀ p.2.2) (Z₁₀ p.2.1)] at h
      exact h
    · have h := norm_add_le (W₀ p.1-Z₁₀ p.2.1) (Z₁₀ p.2.1-Z₂₀ p.2.2)
      rwa [sub_add_sub_cancel] at h
    · have h := norm_add_le (Z₁₀ p.2.1-W₀ p.1) (W₀ p.1-Z₂₀ p.2.2)
      rw [sub_add_sub_cancel,norm_sub_rev (Z₁₀ p.2.1) (W₀ p.1)] at h
      exact h
  have hPairs' : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,
      (E₁ p)⁻¹ ≤ k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∧
      (E₂ p)⁻¹ ≤ k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∧
      (E₃ p)⁻¹ ≤ k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2) := by
    filter_upwards [ae_restrict_mem hS,hPairs] with p hp h
    rwa [(hDist p hp.1).1,(hDist p hp.1).2.1,(hDist p hp.1).2.2]
  have hDom' : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,‖F p‖ ≤ A/(E₁ p*E₂ p*E₃ p) := by
    filter_upwards [ae_restrict_mem hS,hDom] with p hp h
    rwa [(hDist p hp.1).1,(hDist p hp.1).2.1,(hDist p hp.1).2.2]
  obtain ⟨hI,hBound⟩ := threeCoordinatePole_integrable_integral_norm_le_source_log hS E₁ E₂ E₃ hE₁ hE₂ hE₃
    hA hC hδ hδR hP hk₁ hk₂ hk₃ hLower hUpper hM' hTriangle hRadius' hCoord' hPairs' hDom'
  obtain ⟨hFinal,hEq⟩ := integrableOn_and_integral_norm_eq_of_zero_off_subset threeCoordinatePoleVolume hS hB hSub F hI hZero
  exact ⟨hFinal,hEq.trans_le hBound⟩


theorem continuousCurve_threePole_full_box_integrable_integral_norm_le_source_log_of_box_ae
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    (W Z₁ Z₂ : ℝ → ℂ) {ρ A C δ R P k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hW : ContinuousOn W (Icc (-ρ) ρ)) (hZ₁ : ContinuousOn Z₁ (Icc (-ρ) ρ))
    (hZ₂ : ContinuousOn Z₂ (Icc (-ρ) ρ)) (χ : ℂ → ℂ) (hχ : Measurable χ)
    (hA : 0 ≤ A) (hC : 0 < C) (hδ : 0 < δ) (hδR : δ ≤ R) (hP : 2 ≤ P)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hLower : (140000*P^10)⁻¹ ≤ δ) (hUpper : R ≤ 4*P) (F : ℝ×(ℝ×ℝ) → 𝔼) :
    let B := threeCoordinatePoleBox ρ
    let S := B ∩ {p | χ (Z₁ p.2.1)-χ (Z₂ p.2.2) ≠ 0}
    let D₁ := curveTripleDistance12 W Z₁
    let D₂ := curveTripleDistance13 W Z₂
    let D₃ := curveTripleDistance23 Z₁ Z₂
    AEStronglyMeasurable F (threeCoordinatePoleVolume.restrict B) →
    (∀ p ∈ S,δ ≤ threeCoordinatePoleRadius D₁ D₂ D₃ p ∧ threeCoordinatePoleRadius D₁ D₂ D₃ p ≤ R) →
    (∀ p ∈ S,|p.1| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p ∧
      |p.2.1| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p ∧ |p.2.2| ≤ C*threeCoordinatePoleRadius D₁ D₂ D₃ p) →
    (∀ᵐ p ∂threeCoordinatePoleVolume.restrict B,
      χ (Z₁ p.2.1)-χ (Z₂ p.2.2) ≠ 0 →
      (D₁ p)⁻¹ ≤ k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∧
      (D₂ p)⁻¹ ≤ k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∧
      (D₃ p)⁻¹ ≤ k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2)) →
    (∀ᵐ p ∂threeCoordinatePoleVolume.restrict B,χ (Z₁ p.2.1)-χ (Z₂ p.2.2) ≠ 0 → ‖F p‖ ≤ A/(D₁ p*D₂ p*D₃ p)) →
    (∀ p ∈ B,p ∉ S → F p=0) →
    IntegrableOn F B threeCoordinatePoleVolume ∧
      (∫ p in B,‖F p‖ ∂threeCoordinatePoleVolume) ≤ 26400*A*(k₁+k₂+k₃)*C^2*Real.log P := by
  intro B S D₁ D₂ D₃ hM hRadius hCoord hPairs hDom hZero
  have hS : MeasurableSet S := measurableSet_continuousCurve_cut_support Z₁ Z₂ hZ₁ hZ₂ χ hχ
  have hSub : S ⊆ B := inter_subset_left
  have hMeasure : threeCoordinatePoleVolume.restrict S ≤ threeCoordinatePoleVolume.restrict B :=
    Measure.restrict_mono hSub le_rfl
  have hPairs' : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,
      (D₁ p)⁻¹ ≤ k₁*simplePoleBoxKernel a₁ b₁ (p.1,p.2.1) ∧
      (D₂ p)⁻¹ ≤ k₂*simplePoleBoxKernel a₂ b₂ (p.1,p.2.2) ∧
      (D₃ p)⁻¹ ≤ k₃*simplePoleBoxKernel a₃ b₃ (p.2.1,p.2.2) := by
    filter_upwards [ae_restrict_mem hS,hPairs.filter_mono (ae_mono hMeasure)] with p hp h
    exact h hp.2
  have hDom' : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict S,‖F p‖ ≤ A/(D₁ p*D₂ p*D₃ p) := by
    filter_upwards [ae_restrict_mem hS,hDom.filter_mono (ae_mono hMeasure)] with p hp h
    exact h hp.2
  exact continuousCurve_threePole_full_box_integrable_integral_norm_le_source_log W Z₁ Z₂ hW hZ₁ hZ₂ χ hχ
    hA hC hδ hδR hP hk₁ hk₂ hk₃ hLower hUpper F hM hRadius hCoord hPairs' hDom' hZero

end
end AggarwalHuang
