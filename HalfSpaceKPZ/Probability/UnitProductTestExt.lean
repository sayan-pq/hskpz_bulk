module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # Determining a finite product law by unit-range real tests -/

noncomputable section

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace HalfSpaceKPZ

/-- Products of bounded continuous tests with values in `[0,1]`
determine finite measures on a finite product. Each nonnegative bounded
test is a constant multiple of such a test. -/
theorem measure_eq_of_integral_unit_productTests {ι E : Type*} [Fintype ι]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {μ ν : Measure (ι → E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : ι → E →ᵇ ℝ, (∀ i x, g i x ∈ Icc (0:ℝ) 1) →
      (∫ x, ∏ i, g i (x i) ∂μ) = ∫ x, ∏ i, g i (x i) ∂ν) : μ = ν := by
  have hNN (f : ι → E →ᵇ ℝ≥0) :
      (∫⁻ x, (∏ i, (f i (x i) : ℝ≥0∞)) ∂μ) =
        ∫⁻ x, (∏ i, (f i (x i) : ℝ≥0∞)) ∂ν := by
    let F (i : ι) : E →ᵇ ℝ := ⟨⟨fun x ↦ (f i x).toReal,
      NNReal.continuous_coe.comp (f i).continuous⟩, (f i).map_bounded'⟩
    let C (i : ι) : ℝ := max 1 ‖F i‖
    have hC (i : ι) : 0 < C i := zero_lt_one.trans_le (le_max_left _ _)
    let eval (i : ι) (x : E) : ℝ := (f i x).toReal / C i
    have hEval (i : ι) (x : E) : eval i x ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (NNReal.zero_le_coe) (hC i).le,(div_le_one (hC i)).mpr ?_⟩
      have hF := (F i).norm_coe_le_norm x
      change ‖(f i x : ℝ)‖ ≤ ‖F i‖ at hF
      rw [Real.norm_of_nonneg NNReal.zero_le_coe] at hF
      exact hF.trans (le_max_right _ _)
    let g (i : ι) : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨eval i, (NNReal.continuous_coe.comp (f i).continuous).div_const _⟩ 1
      (fun x y ↦ by
        change dist (eval i x) (eval i y) ≤ 1
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [(hEval i x).1,(hEval i y).2],
          by linarith [(hEval i x).2,(hEval i y).1]⟩)
    have hS (x : ι → E) : (∏ i, ((f i (x i)).toReal)) = (∏ i, C i)*(∏ i, g i (x i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (mul_div_cancel₀ _ (hC i).ne').symm
    have hI (ρ : Measure (ι → E)) [IsFiniteMeasure ρ] :
        (∫⁻ x, (∏ i, (f i (x i) : ℝ≥0∞)) ∂ρ) =
          ENNReal.ofReal ((∏ i, C i)*(∫ x, ∏ i, g i (x i) ∂ρ)) := by
      have hm : Integrable (fun x : ι → E ↦ ∏ i, g i (x i)) ρ := by
        have m : Measurable (fun x : ι → E ↦ ∏ i, g i (x i)) :=
          Finset.measurable_prod _ fun i _ ↦ (g i).measurable.comp (measurable_pi_apply i)
        refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        change ‖∏ i, eval i (x i)‖ ≤ 1
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hEval i _).1)]
        exact Finset.prod_le_one₀ (fun i _ ↦ (hEval i _).1) (fun i _ ↦ (hEval i _).2)
      have hme : Integrable (fun x : ι → E ↦ ∏ i, ((f i (x i)).toReal)) ρ := by
        simpa only [hS] using hm.const_mul (∏ i, C i)
      have hP (x : ι → E) : 0 ≤ ∏ i, ((f i (x i)).toReal) :=
        Finset.prod_nonneg fun _ _ ↦ NNReal.zero_le_coe
      rw [← integral_const_mul, ← show (fun x : ι → E ↦ ∏ i, (f i (x i)).toReal) =
        (fun x : ι → E ↦ (∏ i, C i)*(∏ i, g i (x i))) from funext hS,
        ofReal_integral_eq_lintegral_ofReal hme (ae_of_all _ hP)]
      exact lintegral_congr fun x ↦ by
        rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ NNReal.zero_le_coe)]
        simp
    rw [hI μ,hI ν,h g hEval]
  let e : (ι → E) ≃ᵐ ((ι → E) × (Unit → Unit)) := by
    let val : Unit → Unit := fun _ ↦ ()
    exact
      { toFun := fun x ↦ (x,val)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Prod.ext rfl (Subsingleton.elim _ _)
        measurable_toFun := measurable_id.prodMk measurable_const
        measurable_invFun := measurable_fst }
  rw [← e.map_measurableEquiv_injective.eq_iff]
  apply Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction
  intro f g
  rw [lintegral_map (by fun_prop) e.measurable, lintegral_map (by fun_prop) e.measurable]
  have hF : Measurable (fun x : ι → E ↦ ∏ i, (f i (x i) : ℝ≥0∞)) :=
    Finset.measurable_prod _ fun i _ ↦ (f i).measurable.coe_nnreal_ennreal.comp (measurable_pi_apply i)
  simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ENNReal.ofNNReal_finsetProd]
  rw [lintegral_mul_const _ hF, lintegral_mul_const _ hF, hNN f]

end HalfSpaceKPZ
