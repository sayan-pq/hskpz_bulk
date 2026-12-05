module

public import HalfSpaceKPZ.Probability.GaussianCappedTranslation

/-! # First moments from a small monotone Gaussian translation -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

/-- If a tiny translation improves the weight by its current force
times translation size, the force has a capped first-moment bound. -/
theorem integral_weight_mul_force_le_of_smallTranslation {v : ℝ≥0} (hv : 0 < v)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (w E : ℝ → ℝ) (mw : Measurable w) (mE : Measurable E)
    (hw : ∀ x, w x ∈ Icc 0 1) (hE : ∀ x, 0 ≤ E x) (hmon : Monotone w)
    (hJ : 0 < (gaussianReal 0 v).real (Icc (M+1) (M+2)))
    {S : Set ℝ} (mS : MeasurableSet S) (hS : S ⊆ Iic M)
    (hGain : ∀ x ∈ S, w x+δ*(w x*E x) ≤ w (x+δ)) :
    let γ := gaussianReal 0 v
    let K := (M+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / γ.real (Icc (M+1) (M+2))
    (∫ x in S, w x*E x ∂γ) ≤ (exp K-1+exp K*C)*(∫ x, w x ∂γ) := by
  intro γ K C
  let A := exp (δ*K)
  let Z := ∫ x, w x ∂γ
  let F (x : ℝ) := w x*E x
  have iW : Integrable w γ := Integrable.of_bound mw.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw x).1]; exact (hw x).2)
  have iWδ : Integrable (fun x ↦ w (x+δ)) γ :=
    Integrable.of_bound (mw.comp (measurable_id.add_const _)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw (x+δ)).1]; exact (hw (x+δ)).2)
  have iF : Integrable (S.indicator F) γ := by
    apply Integrable.of_bound ((mw.mul mE).indicator mS).aestronglyMeasurable δ⁻¹
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      change ‖w x*E x‖ ≤ δ⁻¹
      rw [Real.norm_of_nonneg (mul_nonneg (hw x).1 (hE x))]
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hδ).2
      have h := (hGain x hx).trans (hw (x+δ)).2
      change w x+δ*F x ≤ 1 at h
      linarith only [h,(hw x).1,mul_comm δ (F x)]
    · rw [indicator_of_notMem hx,norm_zero]
      exact inv_nonneg.mpr hδ.le
  have hL : (∫ x in Iic M, w x ∂γ)+δ*(∫ x in S,F x ∂γ) ≤ ∫ x in Iic M, w (x+δ) ∂γ := by
    have hInd : (∫ x in Iic M, S.indicator F x ∂γ) = ∫ x in S,F x ∂γ := by
      rw [integral_indicator mS,Measure.restrict_restrict mS,inter_eq_left.mpr hS]
    rw [← hInd,← integral_const_mul,← integral_add iW.integrableOn (iF.integrableOn.const_mul δ)]
    apply setIntegral_mono_on (iW.integrableOn.add (iF.integrableOn.const_mul _))
      iWδ.integrableOn measurableSet_Iic
    intro x _
    change w x+δ*S.indicator F x ≤ w (x+δ)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact hGain x hx
    · rw [indicator_of_notMem hx,mul_zero,add_zero]
      exact hmon (le_add_of_nonneg_right hδ.le)
  have hU : (∫ x in Iic M,w (x+δ) ∂γ) ≤ A*((∫ x in Iic M,w x ∂γ)+C*δ*Z) := by
    simpa only [A,K,C,γ,Z,← mul_div_assoc] using
      integral_gaussianReal_capped_add_const_le hv hδ.le hδ₁ w mw hw hmon hJ
  have hK : 0 ≤ K := div_nonneg (by positivity) (NNReal.coe_nonneg _)
  have hC : 0 ≤ C := div_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) hJ.le
  have hZ : 0 ≤ Z := integral_nonneg fun x ↦ (hw x).1
  have hA₁ : A ≤ exp K := exp_le_exp.mpr (mul_le_of_le_one_left hK hδ₁)
  have hAδ : A-1 ≤ δ*(exp K-1) := by
    have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ K) (sub_nonneg.mpr hδ₁) hδ.le
      (sub_add_cancel (1:ℝ) δ)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
    change exp (δ*K)-1 ≤ _
    linarith only [h]
  change (∫ x in S,F x ∂γ) ≤ (exp K-1+exp K*C)*Z
  apply (mul_le_mul_iff_right₀ hδ).1
  have h := hL.trans hU
  let U := ∫ x in Iic M,w x ∂γ
  have hU₀ : 0 ≤ U := integral_nonneg fun x ↦ (hw x).1
  have hUZ : U ≤ Z := setIntegral_le_integral iW (ae_of_all _ fun x ↦ (hw x).1)
  calc
    _ ≤ (A-1)*U+A*(C*δ*Z) := by
      change U+δ*(∫ x in S,F x ∂γ) ≤ A*(U+C*δ*Z) at h
      linarith only [h]
    _ ≤ δ*(exp K-1)*Z + exp K*(C*δ*Z) :=
      add_le_add (mul_le_mul hAδ hUZ hU₀ (mul_nonneg hδ.le (sub_nonneg.mpr (one_le_exp_iff.mpr hK))))
        (mul_le_mul_of_nonneg_right hA₁ (mul_nonneg (mul_nonneg hC hδ.le) hZ))
    _ = _ := by ring

/-- Integrated capped force moment with an arbitrary independent
residual coordinate. -/
theorem integrableOn_and_integral_weight_mul_force_le_of_smallTranslation_prod {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] {v : ℝ≥0} (hv : 0 < v)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (w E : X × ℝ → ℝ) (mw : Measurable w) (mE : Measurable E)
    (hw : ∀ z, w z ∈ Icc 0 1) (hE : ∀ z, 0 ≤ E z)
    (hmon : ∀ x, Monotone (fun y ↦ w (x,y)))
    (hJ : 0 < (gaussianReal 0 v).real (Icc (M+1) (M+2)))
    {S : Set (X × ℝ)} (mS : MeasurableSet S)
    (hGain : ∀ᵐ x ∂ρ, ∀ y, (x,y) ∈ S → y ≤ M ∧
      w (x,y)+δ*(w (x,y)*E (x,y)) ≤ w (x,y+δ)) :
    let γ := gaussianReal 0 v
    let K := (M+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / γ.real (Icc (M+1) (M+2))
    IntegrableOn (fun z ↦ w z*E z) S (ρ.prod γ) ∧
    (∫ z in S, w z*E z ∂ρ.prod γ) ≤ (exp K-1+exp K*C)*(∫ z, w z ∂ρ.prod γ) := by
  intro γ K C
  let A := exp K-1+exp K*C
  let F (z : X × ℝ) := w z*E z
  have iW : Integrable w (ρ.prod γ) := Integrable.of_bound mw.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hw z).1]; exact (hw z).2)
  have mLift : Measurable (fun z : X × ℝ ↦ w (z.1,z.2+δ)) :=
    mw.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  have mEv : MeasurableSet {z : X × ℝ | z ∈ S → w z+δ*F z ≤ w (z.1,z.2+δ)} := by
    rw [show {z : X × ℝ | z ∈ S → w z+δ*F z ≤ w (z.1,z.2+δ)} =
      Sᶜ ∪ {z | w z+δ*F z ≤ w (z.1,z.2+δ)} by ext z; simp [or_iff_not_imp_left]]
    exact mS.compl.union (measurableSet_le (mw.add ((mw.mul mE).const_mul _)) mLift)
  have hEv : ∀ᵐ z ∂ρ.prod γ, z ∈ S → w z+δ*F z ≤ w (z.1,z.2+δ) := by
    apply (Measure.ae_prod_iff_ae_ae mEv).2
    filter_upwards [hGain] with x hx
    exact ae_of_all _ fun y hy ↦ (hx y hy).2
  have iF : Integrable (S.indicator F) (ρ.prod γ) := by
    apply Integrable.of_bound ((mw.mul mE).indicator mS).aestronglyMeasurable δ⁻¹
    filter_upwards [hEv] with z hz
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]
      change ‖w z*E z‖ ≤ δ⁻¹
      rw [Real.norm_of_nonneg (mul_nonneg (hw z).1 (hE z)),inv_eq_one_div]
      apply (le_div_iff₀ hδ).2
      have h₀ := (hz h).trans (hw (z.1,z.2+δ)).2
      change w z+δ*(w z*E z) ≤ 1 at h₀
      linarith only [h₀,(hw z).1,mul_comm δ (w z*E z)]
    · rw [indicator_of_notMem h,norm_zero]
      exact inv_nonneg.mpr hδ.le
  refine ⟨(integrable_indicator_iff mS).1 iF,?_⟩
  change (∫ z in S, F z ∂ρ.prod γ) ≤ A*(∫ z, w z ∂ρ.prod γ)
  rw [← integral_indicator mS,integral_prod _ iF,integral_prod _ iW,← integral_const_mul]
  apply integral_mono_ae iF.integral_prod_left (iW.integral_prod_left.const_mul _)
  filter_upwards [hGain] with x hx
  let Cₓ := Prod.mk x ⁻¹' S
  let Wₓ (y : ℝ) := w (x,y)
  let Eₓ (y : ℝ) := E (x,y)
  have mC : MeasurableSet Cₓ := measurable_prodMk_left mS
  have mW : Measurable Wₓ := mw.comp measurable_prodMk_left
  have mE' : Measurable Eₓ := mE.comp measurable_prodMk_left
  have e (y : ℝ) : S.indicator F (x,y) = Cₓ.indicator (fun y ↦ Wₓ y*Eₓ y) y := by
    by_cases h : y ∈ Cₓ
    · rw [indicator_of_mem h,indicator_of_mem (show (x,y) ∈ S from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show (x,y) ∉ S from h)]
  simp_rw [e]
  rw [integral_indicator mC]
  exact integral_weight_mul_force_le_of_smallTranslation hv hM hδ hδ₁ Wₓ Eₓ mW mE'
    (fun _ ↦ hw _) (fun _ ↦ hE _) (hmon x) hJ mC (fun y hy ↦ (hx y hy).1) (fun y hy ↦ (hx y hy).2)

end HalfSpaceKPZ
