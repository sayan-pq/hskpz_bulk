import AggarwalHuang.ExponentialQuarticPoleProduct
import AggarwalHuang.SimplePoleBoxIntegral

/-!
# Mixed local-box and far-phase integral bounds

The surviving local poles are unsquared. Their two- and three-variable
box integrals cancel the fixed local disk radius. The far weights use
the proved quartic exponential moments.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem integrable_and_integral_norm_le_prod_majorant
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {U : X → ℝ} {V : Y → ℝ} (hU : Integrable U μ) (hV : Integrable V ν)
    {F : X×Y → ℂ} (hF : AEStronglyMeasurable F (μ.prod ν)) {A : ℝ}
    (hBound : ∀ᵐ p ∂μ.prod ν,‖F p‖ ≤ A*U p.1*V p.2) :
    Integrable F (μ.prod ν) ∧
      (∫ p,‖F p‖ ∂μ.prod ν) ≤ A*(∫ x,U x ∂μ)*(∫ y,V y ∂ν) := by
  have hEnvelope : Integrable (fun p : X×Y => A*U p.1*V p.2) (μ.prod ν) := by
    have h := (hU.mul_prod hV).const_mul A
    simpa only [mul_assoc] using h
  have hI : Integrable F (μ.prod ν) := hEnvelope.mono' hF hBound
  refine ⟨hI,(integral_mono_ae hI.norm hEnvelope hBound).trans_eq ?_⟩
  have hEq : (fun p : X×Y => A*U p.1*V p.2)=(fun p : X×Y => A*(U p.1*V p.2)) := by
    funext p
    ring
  rw [hEq,integral_const_mul,integral_prod_mul]
  ring

theorem fourPole_one_local_box_integral_bound {P r A : ℝ}
    (hP : 2 ≤ P) (hr : 0 < r) (hA : 0 ≤ A)
    {F : ℝ×(ℝ×(ℝ×ℝ)) → ℂ} :
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    let G (p : ℝ×(ℝ×ℝ)) :=
      exponentialQuarticPoleWeight p.1*(exponentialQuarticPoleWeight p.2.1*exponentialQuarticPoleWeight p.2.2)
    AEStronglyMeasurable F (μ.prod (ν.prod (ν.prod ν))) →
    (∀ᵐ p ∂μ.prod (ν.prod (ν.prod ν)),‖F p‖ ≤ (A/r)*G p.2) →
    Integrable F (μ.prod (ν.prod (ν.prod ν))) ∧
      (∫ p,‖F p‖ ∂μ.prod (ν.prod (ν.prod ν))) ≤ 20*A*(182*Real.log P)^3 := by
  intro μ ν G hF hBound
  obtain ⟨hG,_,hGB⟩ := integrable_and_integral_exponentialQuarticPoleWeight_three hP
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hJ : (∫ _ : ℝ,(1:ℝ) ∂μ)=20*r := by
    rw [integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by linarith only [hr] : -(10*r) ≤ 10*r)]
    ring
  obtain ⟨hI,hB⟩ := integrable_and_integral_norm_le_prod_majorant μ (ν.prod (ν.prod ν))
    hOne hG hF (hBound.mono fun p hp => by simpa only [mul_one] using hp)
  rw [hJ,show A/r*(20*r)=20*A by field_simp [hr.ne']] at hB
  refine ⟨hI,hB.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hGB (by positivity : 0 ≤ 20*A)

theorem fourPole_two_same_side_local_box_integral_bound {P r A : ℝ}
    (hP : 2 ≤ P) (hr : 0 < r) (hA : 0 ≤ A)
    {F : (ℝ×ℝ)×(ℝ×ℝ) → ℂ} :
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    let G (p : ℝ×ℝ) := exponentialQuarticPoleWeight p.1*exponentialQuarticPoleWeight p.2
    AEStronglyMeasurable F ((μ.prod μ).prod (ν.prod ν)) →
    (∀ᵐ p ∂(μ.prod μ).prod (ν.prod ν),‖F p‖ ≤ (A/r^2)*G p.2) →
    Integrable F ((μ.prod μ).prod (ν.prod ν)) ∧
      (∫ p,‖F p‖ ∂(μ.prod μ).prod (ν.prod ν)) ≤ 400*A*(182*Real.log P)^2 := by
  intro μ ν G hF hBound
  obtain ⟨hG,_,hGB⟩ := integrable_and_integral_exponentialQuarticPoleWeight_two hP
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hTwo : Integrable (fun _ : ℝ×ℝ => (1:ℝ)) (μ.prod μ) := by
    simpa only [mul_one] using hOne.mul_prod hOne
  have hJ : (∫ _ : ℝ,(1:ℝ) ∂μ)=20*r := by
    rw [integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by linarith only [hr] : -(10*r) ≤ 10*r)]
    ring
  have hJJ : (∫ _ : ℝ×ℝ,(1:ℝ) ∂μ.prod μ)=400*r^2 := by
    have h := integral_prod_mul (μ := μ) (ν := μ) (fun _ : ℝ => (1:ℝ)) (fun _ : ℝ => (1:ℝ))
    simp only [mul_one,hJ] at h
    exact h.trans (by ring)
  obtain ⟨hI,hB⟩ := integrable_and_integral_norm_le_prod_majorant (μ.prod μ) (ν.prod ν)
    hTwo hG hF (hBound.mono fun p hp => by simpa only [mul_one] using hp)
  rw [hJJ,show A/r^2*(400*r^2)=400*A by field_simp [hr.ne']] at hB
  refine ⟨hI,hB.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hGB (by positivity : 0 ≤ 400*A)

theorem fourPole_two_adjacent_local_box_integral_bound {P r A : ℝ}
    (hP : 2 ≤ P) (hr : 0 < r) (hA : 0 ≤ A) (a b : ℝ)
    {F : (ℝ×ℝ)×(ℝ×ℝ) → ℂ} :
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    let G (p : ℝ×ℝ) := exponentialQuarticPoleWeight p.1*exponentialQuarticPoleWeight p.2
    AEStronglyMeasurable F ((μ.prod μ).prod (ν.prod ν)) →
    (∀ᵐ p ∂(μ.prod μ).prod (ν.prod ν),‖F p‖ ≤ (A/r)*simplePoleBoxKernel a b p.1*G p.2) →
    Integrable F ((μ.prod μ).prod (ν.prod ν)) ∧
      (∫ p,‖F p‖ ∂(μ.prod μ).prod (ν.prod ν)) ≤ 500*A*(182*Real.log P)^2 := by
  intro μ ν G hF hBound
  obtain ⟨hG,hGN,hGB⟩ := integrable_and_integral_exponentialQuarticPoleWeight_two hP
  obtain ⟨hK,hKB⟩ := integrable_simplePoleBoxKernel_and_integral_le (by positivity : 0 < 10*r) a b
  change Integrable (simplePoleBoxKernel a b) (μ.prod μ) at hK
  change (∫ p,simplePoleBoxKernel a b p ∂μ.prod μ) ≤ 50*(10*r) at hKB
  obtain ⟨hI,hB⟩ := integrable_and_integral_norm_le_prod_majorant (μ.prod μ) (ν.prod ν) hK hG hF hBound
  have hCompare := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hKB (by positivity : 0 ≤ A/r)) hGN
  have hLimit : A/r*(50*(10*r))=500*A := by
    field_simp [hr.ne']
    ring
  rw [hLimit] at hCompare
  refine ⟨hI,(hB.trans hCompare).trans ?_⟩
  exact mul_le_mul_of_nonneg_left hGB (by positivity : 0 ≤ 500*A)

theorem fourPole_three_local_box_integral_bound {P r A : ℝ}
    (hP : 2 ≤ P) (hr : 0 < r) (hA : 0 ≤ A) (a b c d : ℝ)
    {F : (ℝ×(ℝ×ℝ))×ℝ → ℂ} :
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    AEStronglyMeasurable F ((μ.prod (μ.prod μ)).prod ν) →
    (∀ᵐ p ∂(μ.prod (μ.prod μ)).prod ν,
      ‖F p‖ ≤ (A/r)*sharedVariablePoleBoxKernel a b c d p.1*exponentialQuarticPoleWeight p.2) →
    Integrable F ((μ.prod (μ.prod μ)).prod ν) ∧
      (∫ p,‖F p‖ ∂(μ.prod (μ.prod μ)).prod ν) ≤ 6000*A*(182*Real.log P) := by
  intro μ ν hF hBound
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hG := integrableOn_exponentialQuarticPoleWeight hε
  have hGN := integral_exponentialQuarticPoleWeight_nonneg hε
  have hGB := integral_exponentialQuarticPoleWeight_le_log hP
  obtain ⟨hK,hKB⟩ := integrable_sharedVariablePoleBoxKernel_and_integral_le (by positivity : 0 < 10*r) a b c d
  change Integrable (sharedVariablePoleBoxKernel a b c d) (μ.prod (μ.prod μ)) at hK
  change (∫ p,sharedVariablePoleBoxKernel a b c d p ∂μ.prod (μ.prod μ)) ≤ 600*(10*r) at hKB
  obtain ⟨hI,hB⟩ := integrable_and_integral_norm_le_prod_majorant (μ.prod (μ.prod μ)) ν hK hG hF hBound
  have hCompare := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hKB (by positivity : 0 ≤ A/r)) hGN
  have hLimit : A/r*(600*(10*r))=6000*A := by
    field_simp [hr.ne']
    ring
  rw [hLimit] at hCompare
  refine ⟨hI,(hB.trans hCompare).trans ?_⟩
  exact mul_le_mul_of_nonneg_left hGB (by positivity : 0 ≤ 6000*A)

end
end AggarwalHuang
