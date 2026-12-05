module

public import HalfSpaceKPZ.Probability.BrownianSoftMidpointFiber

/-! # Small translations of a weighted Gaussian below a fixed cap -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

/-- The translated Gaussian charge on a capped interval is dominated by
the original Gaussian with an explicit density ratio. -/
theorem map_gaussianReal_restrict_Iic_add_const_le {v : ℝ≥0} (hv : 0 < v)
    {M δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ((gaussianReal 0 v).restrict (Iic M)).map (·+δ) ≤
      ENNReal.ofReal (exp (δ*(M+1)/(v:ℝ))) • (gaussianReal 0 v).restrict (Iic (M+δ)) := by
  let F (y : ℝ) := y+δ
  let S := Iic (M+δ)
  have mF : Measurable F := measurable_id.add_const _
  have hF : F ⁻¹' S = Iic M := by ext y; simp [F,S]
  change ((gaussianReal 0 v).restrict (Iic M)).map F ≤ _
  rw [← hF,← Measure.restrict_map mF (measurableSet_Iic (a := M+δ))]
  have hMap : (gaussianReal 0 v).map F = gaussianReal δ v := by
    simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := v) δ)
  rw [hMap,gaussianReal_of_var_ne_zero _ hv.ne',gaussianReal_of_var_ne_zero _ hv.ne',
    restrict_withDensity measurableSet_Iic,restrict_withDensity measurableSet_Iic,
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iic (a := M+δ))] with y hy
  have hV : 0 < (v:ℝ) := hv
  have hY : y ≤ M+1 := (show y ≤ M+δ from hy).trans (add_le_add_right hδ₁ _)
  have hExp : -(y-δ)^2/(2*(v:ℝ)) ≤ δ*(M+1)/(v:ℝ) + (-y^2/(2*(v:ℝ))) := by
    rw [show δ*(M+1)/(v:ℝ) = (2*δ*(M+1))/(2*(v:ℝ)) by ring,← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hY),sq_nonneg δ]) (by positivity)
  simp only [Pi.smul_apply,smul_eq_mul,gaussianPDF,gaussianPDFReal_def,sub_zero]
  rw [← ENNReal.ofReal_mul (exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hExp) (inv_nonneg.mpr (sqrt_nonneg _))

/-- A small translation of a monotone weighted Gaussian below a cap has
a first-order upper bound relative to the total weighted Gaussian mass. -/
theorem integral_gaussianReal_capped_add_const_le {v : ℝ≥0} (hv : 0 < v)
    {M δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (w : ℝ → ℝ) (mw : Measurable w) (hw : ∀ x, w x ∈ Icc 0 1) (hmon : Monotone w)
    (hJ : 0 < (gaussianReal 0 v).real (Icc (M+1) (M+2))) :
    let γ := gaussianReal 0 v
    let A := exp (δ*(M+1)/(v:ℝ))
    let C := (√(2*π*(v:ℝ)))⁻¹ / γ.real (Icc (M+1) (M+2))
    (∫ x in Iic M, w (x+δ) ∂γ) ≤
      A*((∫ x in Iic M, w x ∂γ)+C*δ*(∫ x, w x ∂γ)) := by
  intro γ A C
  let I₀ := Iic M
  let I₁ := Ioc M (M+δ)
  let J := Icc (M+1) (M+2)
  let Z := ∫ x, w x ∂γ
  let F (x : ℝ) := x+δ
  have mF : Measurable F := measurable_id.add_const _
  have iW : Integrable w γ := Integrable.of_bound mw.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw x).1]; exact (hw x).2)
  have hZ : 0 ≤ Z := integral_nonneg fun x ↦ (hw x).1
  have hA : 0 ≤ A := exp_nonneg _
  have hInt : (∫ x in I₀, w (x+δ) ∂γ) ≤ A*(∫ x in Iic (M+δ), w x ∂γ) := by
    let G := (γ.restrict I₀).map F
    have hG : G ≤ ENNReal.ofReal A • γ.restrict (Iic (M+δ)) :=
      map_gaussianReal_restrict_Iic_add_const_le hv hδ hδ₁
    change (∫ x, w (F x) ∂γ.restrict I₀) ≤ _
    rw [← integral_map mF.aemeasurable mw.aestronglyMeasurable]
    change (∫ x, w x ∂G) ≤ _
    have hW := integral_mono_measure hG (ae_of_all _ fun x ↦ (hw x).1)
      (iW.integrableOn.smul_measure (ENNReal.ofReal_ne_top (r := A)) :
        Integrable w (ENNReal.ofReal A • γ.restrict (Iic (M+δ))))
    simpa only [integral_smul_measure,ENNReal.toReal_ofReal hA,smul_eq_mul] using hW
  have hStrip (x : ℝ) (hx : x ∈ I₁) : w x ≤ Z / γ.real J := by
    apply (le_div_iff₀ hJ).2
    rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    refine (setIntegral_mono_on (integrable_const _) iW.integrableOn measurableSet_Icc (fun y hy ↦ ?_)).trans
      (setIntegral_le_integral iW (ae_of_all _ fun y ↦ (hw y).1))
    exact hmon ((show x ≤ M+δ from hx.2).trans ((add_le_add_right hδ₁ _).trans hy.1))
  have hVol : γ.real I₁ ≤ ((√(2*π*(v:ℝ)))⁻¹)*δ := by
    have hMass := (measure_mono (μ := γ) (show I₁ ⊆ Icc M (M+δ) from fun _ hy ↦ ⟨hy.1.le,hy.2⟩)).trans
      (gaussianReal_Icc_le_length 0 hv M (M+δ))
    have e : M+δ-M = δ := by ring
    rw [e] at hMass
    simpa only [Measure.real,ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) hδ)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
  have hStripe : (∫ x in I₁, w x ∂γ) ≤ C*δ*Z := by
    refine (setIntegral_mono_on iW.integrableOn (integrable_const _) measurableSet_Ioc hStrip).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    have h := mul_le_mul_of_nonneg_right hVol (div_nonneg hZ hJ.le)
    convert h using 1
    unfold C
    ring
  have e : Iic (M+δ) = I₀ ∪ I₁ := by
    ext x
    change x ≤ M+δ ↔ x ≤ M ∨ M < x ∧ x ≤ M+δ
    constructor
    · intro h
      exact (le_or_gt x M).elim Or.inl (fun h' ↦ Or.inr ⟨h',h⟩)
    · rintro (h|h)
      · exact h.trans (le_add_of_nonneg_right hδ)
      · exact h.2
  have hDisj : Disjoint I₀ I₁ := by
    exact disjoint_left.mpr fun x hx hy ↦ hy.1.not_ge hx
  refine hInt.trans ?_
  rw [e,setIntegral_union hDisj measurableSet_Ioc iW.integrableOn iW.integrableOn]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hStripe) hA

/-- A relative weight gain on a capped midpoint event controls its mass
using the difference between a Gaussian and a small translation. -/
theorem setIntegral_weight_le_of_smallTranslation_gain {v : ℝ≥0} (hv : 0 < v)
    {M δ B : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 1 < B)
    (w : ℝ → ℝ) (mw : Measurable w) (hw : ∀ x, w x ∈ Icc 0 1) (hmon : Monotone w)
    (hJ : 0 < (gaussianReal 0 v).real (Icc (M+1) (M+2)))
    {S : Set ℝ} (mS : MeasurableSet S) (hS : S ⊆ Iic M)
    (hGain : ∀ x ∈ S, B*w x ≤ w (x+δ)) :
    let γ := gaussianReal 0 v
    let K := (M+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / γ.real (Icc (M+1) (M+2))
    (∫ x in S, w x ∂γ) ≤ (δ*(exp K-1+exp K*C)/(B-1))*(∫ x, w x ∂γ) := by
  intro γ K C
  let A := exp (δ*K)
  let Z := ∫ x, w x ∂γ
  have iW : Integrable w γ := Integrable.of_bound mw.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw x).1]; exact (hw x).2)
  have iWδ : Integrable (fun x ↦ w (x+δ)) γ :=
    Integrable.of_bound (mw.comp (measurable_id.add_const _)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw (x+δ)).1]; exact (hw (x+δ)).2)
  have hL : (∫ x in Iic M, w x ∂γ)+(B-1)*(∫ x in S,w x ∂γ) ≤
      ∫ x in Iic M, w (x+δ) ∂γ := by
    have hInd : (∫ x in Iic M, S.indicator w x ∂γ) = ∫ x in S,w x ∂γ := by
      rw [integral_indicator mS,Measure.restrict_restrict mS,inter_eq_left.mpr hS]
    rw [← hInd,← integral_const_mul,← integral_add iW.integrableOn ((iW.integrableOn.indicator mS).const_mul (B-1))]
    apply setIntegral_mono_on (iW.integrableOn.add ((iW.integrableOn.indicator mS).const_mul _))
      iWδ.integrableOn measurableSet_Iic
    intro x _
    change w x+(B-1)*S.indicator w x ≤ w (x+δ)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have h := hGain x hx
      linarith only [h]
    · rw [indicator_of_notMem hx,mul_zero,add_zero]
      exact hmon (le_add_of_nonneg_right hδ)
  have hU : (∫ x in Iic M,w (x+δ) ∂γ) ≤ A*((∫ x in Iic M,w x ∂γ)+C*δ*Z) := by
    simpa only [A,K,C,γ,Z,← mul_div_assoc] using
      integral_gaussianReal_capped_add_const_le hv hδ hδ₁ w mw hw hmon hJ
  have hK : 0 ≤ K := div_nonneg (by positivity) (NNReal.coe_nonneg _)
  have hC : 0 ≤ C := div_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) hJ.le
  have hZ : 0 ≤ Z := integral_nonneg fun x ↦ (hw x).1
  have hA₀ : 1 ≤ A := one_le_exp_iff.mpr (mul_nonneg hδ hK)
  have hA₁ : A ≤ exp K := exp_le_exp.mpr (mul_le_of_le_one_left hK hδ₁)
  have hAδ : A-1 ≤ δ*(exp K-1) := by
    have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ K) (sub_nonneg.mpr hδ₁) hδ
      (sub_add_cancel (1:ℝ) δ)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
    change exp (δ*K)-1 ≤ _
    linarith only [h]
  have hMass : (B-1)*(∫ x in S,w x ∂γ) ≤ δ*(exp K-1+exp K*C)*Z := by
    have hE := hL.trans hU
    let U := ∫ x in Iic M,w x ∂γ
    have hU₀ : 0 ≤ U := integral_nonneg fun x ↦ (hw x).1
    have hUZ : U ≤ Z := setIntegral_le_integral iW (ae_of_all _ fun x ↦ (hw x).1)
    calc
      _ ≤ (A-1)*U+A*(C*δ*Z) := by change U+(B-1)*(∫ x in S,w x ∂γ) ≤ A*(U+C*δ*Z) at hE; linarith only [hE]
      _ ≤ δ*(exp K-1)*Z + exp K*(C*δ*Z) :=
        add_le_add (mul_le_mul hAδ hUZ hU₀ (mul_nonneg hδ (sub_nonneg.mpr (one_le_exp_iff.mpr hK))))
          (mul_le_mul_of_nonneg_right hA₁ (mul_nonneg (mul_nonneg hC hδ) hZ))
      _ = _ := by ring
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hB)).2 (by simpa only [mul_comm (∫ x in S,w x ∂γ)] using hMass)

/-- The small Gaussian translation estimate may be integrated over any
finite independent residual measure. -/
theorem setIntegral_weight_le_of_smallTranslation_gain_prod {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] {v : ℝ≥0} (hv : 0 < v)
    {M δ B : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 1 < B)
    (w : X × ℝ → ℝ) (mw : Measurable w) (hw : ∀ z, w z ∈ Icc 0 1)
    (hmon : ∀ x, Monotone (fun y ↦ w (x,y)))
    (hJ : 0 < (gaussianReal 0 v).real (Icc (M+1) (M+2)))
    {S : Set (X × ℝ)} (mS : MeasurableSet S)
    (hGain : ∀ᵐ x ∂ρ, ∀ y, (x,y) ∈ S → y ≤ M ∧ B*w (x,y) ≤ w (x,y+δ)) :
    let γ := gaussianReal 0 v
    let K := (M+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / γ.real (Icc (M+1) (M+2))
    (∫ z in S, w z ∂ρ.prod γ) ≤ (δ*(exp K-1+exp K*C)/(B-1))*(∫ z, w z ∂ρ.prod γ) := by
  intro γ K C
  let A := δ*(exp K-1+exp K*C)/(B-1)
  have iW : Integrable w (ρ.prod γ) := Integrable.of_bound mw.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hw z).1]; exact (hw z).2)
  have iS := iW.indicator mS
  change (∫ z in S, w z ∂ρ.prod γ) ≤ A*(∫ z, w z ∂ρ.prod γ)
  rw [← integral_indicator mS,integral_prod _ iS,integral_prod _ iW,← integral_const_mul]
  apply integral_mono_ae iS.integral_prod_left (iW.integral_prod_left.const_mul _)
  filter_upwards [hGain] with x hx
  let Cₓ := Prod.mk x ⁻¹' S
  let Wₓ (y : ℝ) := w (x,y)
  have mC : MeasurableSet Cₓ := measurable_prodMk_left mS
  have mW : Measurable Wₓ := mw.comp measurable_prodMk_left
  have e (y : ℝ) : S.indicator w (x,y) = Cₓ.indicator Wₓ y := by
    by_cases h : y ∈ Cₓ
    · rw [indicator_of_mem h,indicator_of_mem (show (x,y) ∈ S from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show (x,y) ∉ S from h)]
  simp_rw [e]
  rw [integral_indicator mC]
  exact setIntegral_weight_le_of_smallTranslation_gain hv hM hδ hδ₁ hB Wₓ mW (fun _ ↦ hw _) (hmon x) hJ mC
    (fun y hy ↦ (hx y hy).1) (fun y hy ↦ (hx y hy).2)

end HalfSpaceKPZ
