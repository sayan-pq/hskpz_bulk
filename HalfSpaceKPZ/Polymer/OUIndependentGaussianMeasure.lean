module

public import HalfSpaceKPZ.Polymer.OUWeightedGaussianIncrementLimit

/-! # Gaussian-product transport for independent OU innovations -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem pi_withDensity_ofReal_prod {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i) volume) (h₀ : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i ↦ (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f i x))) =
      (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  classical
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  have hI : Integrable (fun x : ι → ℝ ↦ ∏ i, f i (x i))
      (Measure.pi fun i ↦ volume.restrict (S i)) :=
    Integrable.fintype_prod (fun i ↦ (hf i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ h₀ i (x i)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ ↦ integral_nonneg (h₀ i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hS i), ofReal_integral_eq_lintegral_ofReal
    ((hf i).restrict) (Eventually.of_forall (h₀ i))]

private theorem gaussianReal_eq_heatKernel_withDensity (a : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianReal a v = (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (heatKernel v (x-a))) := by
  rw [gaussianReal_of_var_ne_zero a hv.ne']
  congr 1
  funext x
  rw [gaussianPDF_def, gaussianPDFReal_def, heatKernel_apply]

/-- The independent standard Gaussian config has its product Gaussian density. -/
theorem ouStandardGaussianConfig_eq_withDensity (n : ℕ) :
    ouStandardGaussianConfig n = (Measure.pi fun _ : Fin n ↦ volume).withDensity
      (fun x ↦ ENNReal.ofReal (∏ i, heatKernel 1 (x i))) := by
  unfold ouStandardGaussianConfig
  simp_rw [gaussianReal_eq_heatKernel_withDensity 0 one_pos,sub_zero]
  exact pi_withDensity_ofReal_prod (fun _ : Fin n ↦ heatKernel 1)
    (fun _ ↦ integrable_heatKernel 1) (fun _ ↦ heatKernel_nonneg 1)

private theorem ouAffine_gaussianReal_map (r v x : ℝ) (hv : 0 < v) (h : r^2+v^2 = 1) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ r*x+v*z) =
      (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (ornsteinUhlenbeckKernel r x y)) := by
  change (gaussianReal 0 1).map ((r*x + ·) ∘ (v * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
  have hVar : 1-r^2 = v^2 := by linarith only [h]
  have he : (⟨v^2,sq_nonneg v⟩ : ℝ≥0)*1 = (1-r^2).toNNReal := by
    apply NNReal.eq
    change v^2*1 = ((1-r^2).toNNReal:ℝ)
    rw [hVar,mul_one,Real.coe_toNNReal _ (sq_nonneg v)]
  have hv' : 0 < (1-r^2).toNNReal := Real.toNNReal_pos.mpr (by rw [hVar]; positivity)
  simp only [mul_zero,zero_add]
  exact (congrArg (gaussianReal (r*x)) he).trans (gaussianReal_eq_heatKernel_withDensity _ hv')

/-- Conditioning on the starting configuration, the affine Gaussian
innovations give the product of the scalar OU transition densities. -/
theorem ouIndependentGaussianConfig_map {n : ℕ} (r v : ℝ) (hv : 0 < v)
    (h : r^2+v^2 = 1) (x : Fin n → ℝ) :
    (ouStandardGaussianConfig n).map (fun z i ↦ r*x i+v*z i) =
      (Measure.pi fun _ : Fin n ↦ volume).withDensity
        (fun y ↦ ENNReal.ofReal (∏ i, ornsteinUhlenbeckKernel r (x i) (y i))) := by
  let f (i : Fin n) (z : ℝ) := r*x i+v*z
  change (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map (fun z i ↦ f i (z i)) = _
  rw [Measure.pi_map_pi (fun i ↦ (show Measurable (f i) by unfold f; fun_prop).aemeasurable)]
  simp_rw [show ∀ i : Fin n, (gaussianReal 0 1).map (f i) =
    (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (ornsteinUhlenbeckKernel r (x i) y))
      from fun i ↦ ouAffine_gaussianReal_map r v (x i) hv h]
  apply pi_withDensity_ofReal_prod
  · intro i
    unfold ornsteinUhlenbeckKernel
    exact (integrable_heatKernel _).comp_sub_right _
  · intro i y
    exact heatKernel_nonneg _ _

end HalfSpaceKPZ.Polymer
