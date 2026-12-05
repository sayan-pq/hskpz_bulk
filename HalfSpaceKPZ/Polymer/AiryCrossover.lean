module

public import HalfSpaceKPZ.Polymer.AiryKernelFredholm

/-! # The Airy crossover Fredholm determinant at large inverse temperature -/

public section

open Filter MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- The logistic weight in the finite-temperature Airy kernel. -/
@[expose] noncomputable def airyCrossoverWeight (κ r : ℝ) : ℝ := (1+exp (-κ*r))⁻¹

theorem airyCrossoverWeight_nonneg (κ r : ℝ) : 0 ≤ airyCrossoverWeight κ r := by
  unfold airyCrossoverWeight
  positivity

theorem airyCrossoverWeight_le_one (κ r : ℝ) : airyCrossoverWeight κ r ≤ 1 := by
  unfold airyCrossoverWeight
  exact inv_le_one_iff₀.mpr (Or.inr (by linarith [exp_pos (-κ*r)]))

theorem airyCrossoverWeight_le_exp (κ r : ℝ) : airyCrossoverWeight κ r ≤ exp (κ*r) := by
  unfold airyCrossoverWeight
  calc
    _ ≤ (exp (-κ*r))⁻¹ := inv_anti₀ (exp_pos _) (by linarith)
    _ = _ := by rw [← exp_neg,neg_mul,neg_neg]

theorem continuous_airyCrossoverWeight (κ : ℝ) : Continuous (airyCrossoverWeight κ) := by
  unfold airyCrossoverWeight
  apply Continuous.inv₀ (by fun_prop)
  intro _
  positivity

private theorem tendsto_airyCrossoverWeight (r : ℝ) (hr : r ≠ 0) :
    Tendsto (fun κ ↦ airyCrossoverWeight κ r) atTop (𝓝 ((Ioi (0:ℝ)).indicator (fun _ ↦ (1:ℝ)) r)) := by
  rcases lt_or_gt_of_ne hr with hn | hp
  · rw [indicator_of_notMem (not_lt_of_ge hn.le)]
    exact squeeze_zero (fun _ ↦ airyCrossoverWeight_nonneg _ _)
      (fun _ ↦ airyCrossoverWeight_le_exp _ _) (tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg hn))
  · rw [indicator_of_mem hp]
    have hE : Tendsto (fun κ : ℝ ↦ exp (-κ*r)) atTop (𝓝 0) := by
      have h := tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos hp))
      change Tendsto (fun κ : ℝ ↦ exp (κ * -r)) atTop (𝓝 0) at h
      simpa only [mul_neg,neg_mul] using h
    have h := ((tendsto_const_nhds (x := (1:ℝ))).add hE).inv₀ (by norm_num : 1+0 ≠ (0:ℝ))
    change Tendsto (fun κ ↦ airyCrossoverWeight κ r) atTop (𝓝 ((1+0:ℝ)⁻¹)) at h
    simpa only [add_zero,inv_one] using h

private noncomputable def airyCrossoverEnvelope (r : ℝ) := exp (-2*|r|)

private theorem integrable_airyCrossoverEnvelope : Integrable airyCrossoverEnvelope := by
  have hi : IntegrableOn airyCrossoverEnvelope (Ioi 0 ∪ Iic 0) := by
    rw [integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      unfold airyCrossoverEnvelope
      rw [abs_of_pos hr]
    · refine (integrableOn_exp_mul_Iic (a := 2) (by norm_num) 0).congr_fun (fun r hr ↦ ?_) measurableSet_Iic
      unfold airyCrossoverEnvelope
      simp only [abs_of_nonpos hr,neg_mul,mul_neg,neg_neg]
  simpa [union_comm, Iic_union_Ioi] using hi

private theorem airyCrossoverWeight_envelope {κ : ℝ} (hκ : 4 ≤ κ) (r : ℝ) :
    airyCrossoverWeight κ r * exp (-2*r) ≤ airyCrossoverEnvelope r := by
  unfold airyCrossoverEnvelope
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    exact mul_le_of_le_one_left (exp_nonneg _) (airyCrossoverWeight_le_one κ r)
  · have h := mul_le_mul_of_nonneg_right (airyCrossoverWeight_le_exp κ r) (exp_nonneg (-2*r))
    rw [← exp_add] at h
    rw [abs_of_nonpos (le_of_not_ge hr)]
    exact h.trans (exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hκ) (le_of_not_ge hr)]))

private theorem norm_airyCrossoverIntegrand_le {κ : ℝ} (hκ : 4 ≤ κ) (x y r : ℝ) :
    ‖airyCrossoverWeight κ r*airyAi (x+r)*airyAi (y+r)‖ ≤
      airyBoundConstant^2*exp (-(x+y))*airyCrossoverEnvelope r := by
  have hc : 0 ≤ airyBoundConstant := by unfold airyBoundConstant; positivity
  have hP := mul_le_mul (norm_airyAi_le (x+r)) (norm_airyAi_le (y+r)) (norm_nonneg _) (by positivity)
  have hn : ‖airyAi (x+r)‖*‖airyAi (y+r)‖ ≤ airyBoundConstant^2*exp (-(x+y))*exp (-2*r) := by
    refine hP.trans_eq ?_
    have he : -(x+r)+ -(y+r) = -(x+y)+ -2*r := by ring
    calc
      airyBoundConstant*exp (-(x+r))*(airyBoundConstant*exp (-(y+r))) =
          airyBoundConstant^2*(exp (-(x+r))*exp (-(y+r))) := by ring
      _ = _ := by rw [← exp_add,he,exp_add]; ring
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (airyCrossoverWeight_nonneg κ r),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hn (airyCrossoverWeight_nonneg _ _)).trans ?_
  calc
    _ = (airyBoundConstant^2*exp (-(x+y)))*(airyCrossoverWeight κ r * exp (-2*r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (airyCrossoverWeight_envelope hκ r) (by positivity)

/-- The standard real Airy crossover kernel, using the observation coordinates
in which the large-temperature-parameter cutoff is carried by the measure. -/
@[expose] noncomputable def airyCrossoverKernel (κ x y : ℝ) : ℝ :=
  ∫ r : ℝ, airyCrossoverWeight κ r*airyAi (x+r)*airyAi (y+r)

theorem measurable_airyCrossoverKernel (κ : ℝ) : Measurable (Function.uncurry (airyCrossoverKernel κ)) := by
  have hC : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ airyCrossoverWeight κ q.1 *
      airyAi (q.2.1+q.1)*airyAi (q.2.2+q.1)) := by
    exact (((continuous_airyCrossoverWeight κ).comp continuous_fst).mul
      (continuous_airyAi.comp (continuous_snd.fst.add continuous_fst))).mul
      (continuous_airyAi.comp (continuous_snd.snd.add continuous_fst))
  exact hC.measurable.stronglyMeasurable.integral_prod_left'.measurable

theorem integrable_airyCrossoverIntegrand {κ : ℝ} (hκ : 4 ≤ κ) (x y : ℝ) :
    Integrable (fun r ↦ airyCrossoverWeight κ r*airyAi (x+r)*airyAi (y+r)) := by
  have hc : Continuous (fun r ↦ airyCrossoverWeight κ r*airyAi (x+r)*airyAi (y+r)) :=
    ((continuous_airyCrossoverWeight κ).mul
      (continuous_airyAi.comp (continuous_const.add continuous_id))).mul
      (continuous_airyAi.comp (continuous_const.add continuous_id))
  exact (integrable_airyCrossoverEnvelope.const_mul _).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ norm_airyCrossoverIntegrand_le hκ x y r)

theorem continuous_airyCrossoverKernel {κ : ℝ} (hκ : 4 ≤ κ) :
    Continuous (Function.uncurry (airyCrossoverKernel κ)) := by
  rw [continuous_iff_continuousAt]
  intro q
  change Tendsto (fun p : ℝ × ℝ ↦ ∫ r, airyCrossoverWeight κ r * airyAi (p.1+r)*airyAi (p.2+r)) (𝓝 q)
    (𝓝 (∫ r, airyCrossoverWeight κ r * airyAi (q.1+r)*airyAi (q.2+r)))
  let M := airyBoundConstant^2*exp (2-(q.1+q.2))
  apply tendsto_integral_filter_of_dominated_convergence (fun r ↦ M*airyCrossoverEnvelope r)
  · exact Eventually.of_forall fun p ↦ (((continuous_airyCrossoverWeight κ).mul
      (continuous_airyAi.comp (continuous_const.add continuous_id))).mul
      (continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · have h₁ : ∀ᶠ p in 𝓝 q, q.1-1 < (p : ℝ × ℝ).1 :=
      continuous_fst.continuousAt.tendsto.eventually_const_lt (by linarith)
    have h₂ : ∀ᶠ p in 𝓝 q, q.2-1 < (p : ℝ × ℝ).2 :=
      continuous_snd.continuousAt.tendsto.eventually_const_lt (by linarith)
    filter_upwards [h₁,h₂] with p hp₁ hp₂
    exact Eventually.of_forall fun r ↦ (norm_airyCrossoverIntegrand_le hκ p.1 p.2 r).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sq_nonneg _))
        (exp_nonneg _))
  · exact integrable_airyCrossoverEnvelope.const_mul _
  · exact Eventually.of_forall fun r ↦ by
      have hC : Continuous (fun p : ℝ × ℝ ↦ airyCrossoverWeight κ r * airyAi (p.1+r)*airyAi (p.2+r)) :=
        (continuous_const.mul (continuous_airyAi.comp (continuous_fst.add continuous_const))).mul
          (continuous_airyAi.comp (continuous_snd.add continuous_const))
      exact hC.continuousAt.tendsto

/-- The crossover kernel tends pointwise to the Airy projection kernel. -/
theorem tendsto_airyCrossoverKernel (x y : ℝ) :
    Tendsto (fun κ ↦ airyCrossoverKernel κ x y) atTop (𝓝 (airyKernel x y)) := by
  unfold airyCrossoverKernel airyKernel
  rw [← integral_indicator measurableSet_Ioi]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun r ↦ (airyBoundConstant^2*exp (-(x+y)))*airyCrossoverEnvelope r)
  · exact Eventually.of_forall fun κ ↦ by
      apply Continuous.aestronglyMeasurable
      exact ((continuous_airyCrossoverWeight κ).mul (continuous_airyAi.comp (continuous_const.add continuous_id))).mul
        (continuous_airyAi.comp (continuous_const.add continuous_id))
  · exact (eventually_ge_atTop (4:ℝ)).mono fun κ hκ ↦
      Eventually.of_forall fun r ↦ norm_airyCrossoverIntegrand_le hκ x y r
  · exact integrable_airyCrossoverEnvelope.const_mul _
  · have h₀ : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := Measure.ae_ne _ _
    filter_upwards [h₀] with r hr
    have h := ((tendsto_airyCrossoverWeight r hr).mul_const (airyAi (x+r))).mul_const (airyAi (y+r))
    by_cases hr' : r ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hr'] at h ⊢
      simpa only [one_mul] using h
    · rw [indicator_of_notMem hr'] at h ⊢
      simpa only [zero_mul] using h

private theorem memLp_airyCrossoverFeature {κ : ℝ} (hκ : 4 ≤ κ) (x : ℝ) :
    MemLp (fun r ↦ sqrt (airyCrossoverWeight κ r)*airyAi (x+r)) 2 (volume : Measure ℝ) := by
  have hW := continuous_airyCrossoverWeight κ
  apply (memLp_two_iff_integrable_sq ((continuous_sqrt.comp hW).mul
    (continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable).mpr
  refine (integrable_airyCrossoverEnvelope.const_mul (airyBoundConstant^2*exp (-(x+x)))).mono'
    (((continuous_sqrt.comp hW).mul (continuous_airyAi.comp (continuous_const.add continuous_id))).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  change ‖(sqrt (airyCrossoverWeight κ r)*airyAi (x+r))^2‖ ≤ _
  rw [mul_pow,sq_sqrt (airyCrossoverWeight_nonneg _ _),pow_two,← mul_assoc]
  exact norm_airyCrossoverIntegrand_le hκ x x r

/-- The `L²` feature whose Gram kernels are the Airy crossover kernels for
the inverse temperatures used in the tail estimates. -/
noncomputable def airyCrossoverFeature (κ x : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_airyCrossoverFeature (le_max_right κ 4) x).toLp _

theorem coeFn_airyCrossoverFeature {κ : ℝ} (hκ : 4 ≤ κ) (x : ℝ) :
    ⇑(airyCrossoverFeature κ x) =ᵐ[volume] fun r ↦ sqrt (airyCrossoverWeight κ r)*airyAi (x+r) := by
  have h := (memLp_airyCrossoverFeature (le_max_right κ 4) x).coeFn_toLp
  simpa only [airyCrossoverFeature,max_eq_left hκ] using h

theorem airyCrossoverKernel_eq_inner {κ : ℝ} (hκ : 4 ≤ κ) (x y : ℝ) :
    airyCrossoverKernel κ x y = ⟪airyCrossoverFeature κ x,airyCrossoverFeature κ y⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_airyCrossoverFeature hκ x,coeFn_airyCrossoverFeature hκ y] with r hx hy
  rw [Real.inner_apply,hx,hy]
  calc
    _ = (sqrt (airyCrossoverWeight κ r))^2 * airyAi (x+r) * airyAi (y+r) := by
      rw [sq_sqrt (airyCrossoverWeight_nonneg _ _)]
    _ = _ := by ring

theorem continuous_airyCrossoverFeature {κ : ℝ} (hκ : 4 ≤ κ) : Continuous (airyCrossoverFeature κ) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let H (y : ℝ) := airyCrossoverKernel κ y y - 2*airyCrossoverKernel κ y x + airyCrossoverKernel κ x x
  have hH : Continuous H := by
    have h₁ : Continuous (fun y : ℝ ↦ airyCrossoverKernel κ y y) :=
      (continuous_airyCrossoverKernel hκ).comp (continuous_id.prodMk continuous_id)
    have h₂ : Continuous (fun y : ℝ ↦ airyCrossoverKernel κ y x) :=
      (continuous_airyCrossoverKernel hκ).comp (continuous_id.prodMk continuous_const)
    exact (h₁.sub (continuous_const.mul h₂)).add continuous_const
  have he (y : ℝ) : ‖airyCrossoverFeature κ y-airyCrossoverFeature κ x‖ = sqrt (H y) := by
    unfold H
    simp only [airyCrossoverKernel_eq_inner hκ,real_inner_self_eq_norm_sq,← norm_sub_sq_real,sqrt_sq (norm_nonneg _)]
  simp_rw [he]
  have h₀ : sqrt (H x) = 0 := by rw [← he,sub_self,norm_zero]
  rw [← h₀]
  exact (continuous_sqrt.comp hH).continuousAt

/-- The diagonal estimate uniform in crossover steepness. -/
noncomputable def airyCrossoverTraceConstant : ℝ := airyBoundConstant^2*(∫ r, airyCrossoverEnvelope r)

theorem airyCrossoverTraceConstant_nonneg : 0 ≤ airyCrossoverTraceConstant :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ exp_nonneg _)

theorem norm_airyCrossoverFeature_sq_le {κ : ℝ} (hκ : 4 ≤ κ) (x : ℝ) :
    ‖airyCrossoverFeature κ x‖^2 ≤ airyCrossoverTraceConstant*exp (-2*x) := by
  rw [← real_inner_self_eq_norm_sq,← airyCrossoverKernel_eq_inner hκ]
  unfold airyCrossoverKernel
  have hI := (integrable_airyCrossoverEnvelope.const_mul (airyBoundConstant^2*exp (-(x+x))))
  have ht := (Real.le_norm_self _).trans ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hI
    (Eventually.of_forall fun r ↦ norm_airyCrossoverIntegrand_le hκ x x r)))
  rw [integral_const_mul,show -(x+x) = -2*x by ring] at ht
  exact ht.trans_eq (by unfold airyCrossoverTraceConstant; ring)

/-- The finite-temperature Airy Fredholm determinant converges to the GUE
Airy determinant at every fixed lower cutoff. -/
theorem tendsto_airyCrossoverFredholm (s : ℝ) :
    Tendsto (fun κ ↦ gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ)) atTop
      (𝓝 (airyFredholmFunction s)) := by
  have hev := eventually_ge_atTop (4:ℝ)
  have he (κ : ℝ) (hκ : 4 ≤ κ) : airyCrossoverKernel κ =
      fun x y ↦ ⟪airyCrossoverFeature κ x,airyCrossoverFeature κ y⟫_ℝ :=
    funext fun x ↦ funext (airyCrossoverKernel_eq_inner hκ x)
  refine (tendsto_gramFredholmDet_of_gram_kernels (volume.restrict (Ioi s))
    (u := airyCrossoverFeature) (K := airyKernel)
    (g := fun x ↦ airyCrossoverTraceConstant*exp (-2*x)) ?_ ?_ ?_ ?_).congr' ?_
  · exact hev.mono fun κ hκ ↦ by
      have hm := measurable_airyCrossoverKernel κ
      rw [he κ hκ] at hm
      exact hm
  · exact fun x y ↦ (tendsto_airyCrossoverKernel x y).congr' (hev.mono fun κ hκ ↦ airyCrossoverKernel_eq_inner hκ x y)
  · exact (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul airyCrossoverTraceConstant
  · exact hev.mono fun _ hκ x ↦ norm_airyCrossoverFeature_sq_le hκ x
  · exact hev.mono fun κ hκ ↦ congrArg (gramFredholmDet (volume.restrict (Ioi s))) (he κ hκ).symm

end HalfSpaceKPZ.Polymer
