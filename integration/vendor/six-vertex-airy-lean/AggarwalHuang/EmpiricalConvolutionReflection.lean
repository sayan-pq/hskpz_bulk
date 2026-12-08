import AggarwalHuang.StieltjesConvolutionScaling
import AggarwalHuang.RandomEmpiricalConvolutionProfile
import AggarwalHuang.SmallSupportDysonLeftEdge
import AggarwalHuang.DysonConvolutionTailContinuity

/-!
# Reflection of the actual empirical semicircle convolution

The upper half-plane involution `w ↦ -conj w` intertwines the reflected
Stieltjes characteristic. Characteristic uniqueness therefore proves
reflection for the constructed measure itself. Empirical source
reflection and atomlessness give the exact complementary-tail identity.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem map_neg_ne_zero (μ : Measure ℝ) (hμ : μ ≠ 0) :
    μ.map (fun x : ℝ => -x) ≠ 0 := by
  apply Measure.measure_univ_ne_zero.mp
  rw [Measure.map_apply measurable_neg MeasurableSet.univ,preimage_univ]
  exact Measure.measure_univ_ne_zero.mpr hμ

theorem stieltjesTransform_map_neg_conj (μ : Measure ℝ) (w : ℂ) :
    stieltjesTransform (μ.map (fun x : ℝ => -x)) (-conj w)= -conj (stieltjesTransform μ w) := by
  simp only [stieltjesTransform,stieltjesPowerIntegral,stieltjesPowerIntegrand,pow_one]
  have hF : Measurable (fun x : ℝ => ((x:ℂ)-(-conj w))⁻¹) :=
    ((Complex.continuous_ofReal.sub continuous_const).measurable.inv)
  rw [integral_map measurable_neg.aemeasurable hF.aestronglyMeasurable]
  have hTerm (x : ℝ) : (((-x:ℝ):ℂ)-(-conj w))⁻¹= -conj (((x:ℂ)-w)⁻¹) := by
    rw [map_inv₀,map_sub,Complex.conj_ofReal,Complex.ofReal_neg]
    rw [show -(x:ℂ)- -conj w= -((x:ℂ)-conj w) by ring,inv_neg]
  simp_rw [hTerm]
  rw [integral_neg,integral_conj]

theorem stieltjesCharacteristic_map_neg_conj (μ : Measure ℝ) (τ : ℝ) (w : ℂ) :
    stieltjesCharacteristic (μ.map (fun x : ℝ => -x)) τ (-conj w)=
      -conj (stieltjesCharacteristic μ τ w) := by
  rw [stieltjesCharacteristic,stieltjesCharacteristic,stieltjesTransform_map_neg_conj]
  simp only [map_sub,map_mul,Complex.conj_ofReal]
  ring

theorem semicircleFreeConvolutionMeasure_map_neg
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x ∂μ,|x| ≤ R) :
    semicircleFreeConvolutionMeasure (μ.map (fun x : ℝ => -x)) (map_neg_ne_zero μ hμ) hτ=
      (semicircleFreeConvolutionMeasure μ hμ hτ).map (fun x : ℝ => -x) := by
  let μ' := μ.map (fun x : ℝ => -x)
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  have hR' : ∀ᵐ x ∂μ',|x| ≤ R := by
    rw [ae_map_iff measurable_neg.aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)]
    simpa only [abs_neg] using hR
  symm
  apply eq_semicircleFreeConvolutionMeasure_of_stieltjes_characteristic μ' _
    (map_neg_ne_zero μ hμ) hτ hR'
  intro z hz hCharacteristic
  let w := -conj z
  have hBack : -conj w=z := by simp [w]
  have hw : 0 < w.im := by simpa only [w,Complex.neg_im,Complex.conj_im,neg_neg] using hz
  have hCharacteristicEq : stieltjesCharacteristic μ' τ z= -conj (stieltjesCharacteristic μ τ w) := by
    rw [← hBack]
    exact stieltjesCharacteristic_map_neg_conj μ τ w
  have hPositive : 0 < (stieltjesCharacteristic μ τ w).im := by
    rw [hCharacteristicEq] at hCharacteristic
    simpa only [Complex.neg_im,Complex.conj_im,neg_neg] using hCharacteristic
  rw [hCharacteristicEq,stieltjesTransform_map_neg_conj,
    stieltjesTransform_semicircleFreeConvolutionMeasure_characteristic μ hμ hτ hR hw hPositive,
    ← hBack,stieltjesTransform_map_neg_conj]

theorem dysonEmpiricalLaw_reflectDysonSource {m : ℕ} (x : Fin (m+1) → ℝ) :
    (dysonEmpiricalLaw (reflectDysonSource x) : Measure ℝ)=
      (dysonEmpiricalLaw x : Measure ℝ).map (fun y : ℝ => -y) := by
  classical
  ext E hE
  rw [← ENNReal.ofReal_toReal (measure_ne_top (dysonEmpiricalLaw (reflectDysonSource x) : Measure ℝ) E),
    ← ENNReal.ofReal_toReal (measure_ne_top ((dysonEmpiricalLaw x : Measure ℝ).map (fun y : ℝ => -y)) E)]
  apply congrArg ENNReal.ofReal
  change (dysonEmpiricalLaw (reflectDysonSource x) : Measure ℝ).real E=
    (((dysonEmpiricalLaw x : Measure ℝ).map (fun y : ℝ => -y)) E).toReal
  rw [Measure.map_apply measurable_neg hE]
  change (dysonEmpiricalLaw (reflectDysonSource x) : Measure ℝ).real E=
    (dysonEmpiricalLaw x : Measure ℝ).real ((fun y : ℝ => -y) ⁻¹' E)
  rw [dysonEmpiricalLaw_real _ hE,dysonEmpiricalLaw_real _ (measurable_neg hE)]
  have hCard : (Finset.univ.filter (fun i : Fin (m+1) => reflectDysonSource x i ∈ E)).card=
      (Finset.univ.filter (fun i : Fin (m+1) => x i ∈ (fun y : ℝ => -y) ⁻¹' E)).card := by
    apply Finset.card_bij (fun i _ => i.rev)
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i _ j _ h
      exact Fin.rev_injective h
    · intro j hj
      refine ⟨j.rev,?_,by simp⟩
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _,?_⟩
      change -x j.rev.rev ∈ E
      rw [Fin.rev_rev]
      exact hj.2
  rw [hCard]

theorem empirical_semicircleFreeConvolutionMeasure_reflect {m : ℕ}
    (x : Fin (m+1) → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    semicircleFreeConvolutionMeasure (dysonEmpiricalLaw (reflectDysonSource x) : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero (reflectDysonSource x)) hτ=
      (semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero x) hτ).map (fun y : ℝ => -y) := by
  have h := semicircleFreeConvolutionMeasure_map_neg (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) hτ (ae_bound_dysonEmpiricalLaw (abs_le_empiricalSourceRadius x))
  simpa only [← dysonEmpiricalLaw_reflectDysonSource x] using h

theorem empirical_semicircleFreeConvolutionMeasure_reflected_tail {m : ℕ}
    (x : Fin (m+1) → ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    (semicircleFreeConvolutionMeasure (dysonEmpiricalLaw (reflectDysonSource x) : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero (reflectDysonSource x)) hτ).real (Ici s)=
      1-(semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero x) hτ).real (Ici (-s)) := by
  let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) hτ
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure _ _ hτ
    (ae_bound_dysonEmpiricalLaw (abs_le_empiricalSourceRadius x))
  have hMass : ν.real univ=1 := by
    rw [measureReal_def,semicircleFreeConvolutionMeasure_univ _ _ hτ
      (ae_bound_dysonEmpiricalLaw (abs_le_empiricalSourceRadius x)),measure_univ,ENNReal.toReal_one]
  have hPreimage : (fun y : ℝ => -y) ⁻¹' Ici s=Iic (-s) := by
    ext y
    simp only [mem_preimage,mem_Ici,mem_Iic]
    constructor <;> intro h <;> linarith only [h]
  rw [empirical_semicircleFreeConvolutionMeasure_reflect]
  change (ν.map (fun y : ℝ => -y)).real (Ici s)=1-ν.real (Ici (-s))
  rw [measureReal_def,Measure.map_apply measurable_neg measurableSet_Ici,hPreimage]
  change ν.real (Iic (-s))=1-ν.real (Ici (-s))
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,hMass]
  exact congrArg (fun r : ℝ => 1-r)
    (semicircleFreeConvolutionMeasure_real_Ioi_eq_Ici _ _ hτ (-s))

/-- The complementary-tail formula preserves the actual finite mass;
it applies directly to mass-scaled empirical profiles as well. -/
theorem semicircleFreeConvolutionMeasure_map_neg_tail
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x ∂μ,|x| ≤ R) (s : ℝ) :
    (semicircleFreeConvolutionMeasure (μ.map (fun x : ℝ => -x)) (map_neg_ne_zero μ hμ) hτ).real (Ici s)=
      μ.real univ-(semicircleFreeConvolutionMeasure μ hμ hτ).real (Ici (-s)) := by
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  have hMass : ν.real univ=μ.real univ := by
    rw [measureReal_def,semicircleFreeConvolutionMeasure_univ μ hμ hτ hR]
    rfl
  have hPreimage : (fun y : ℝ => -y) ⁻¹' Ici s=Iic (-s) := by
    ext y
    simp only [mem_preimage,mem_Ici,mem_Iic]
    constructor <;> intro h <;> linarith only [h]
  rw [semicircleFreeConvolutionMeasure_map_neg μ hμ hτ hR]
  change (ν.map (fun y : ℝ => -y)).real (Ici s)=μ.real univ-ν.real (Ici (-s))
  rw [measureReal_def,Measure.map_apply measurable_neg measurableSet_Ici,hPreimage]
  change ν.real (Iic (-s))=μ.real univ-ν.real (Ici (-s))
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,hMass]
  exact congrArg (fun r : ℝ => μ.real univ-r)
    (semicircleFreeConvolutionMeasure_real_Ioi_eq_Ici μ hμ hτ (-s))

end
end AggarwalHuang
