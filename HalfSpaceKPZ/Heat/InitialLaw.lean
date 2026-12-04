module

public import HalfSpaceKPZ.Heat.RobinBounds
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unit-delta initial data for Gaussian heat flow -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

private theorem map_gaussianReal_sqrt (x : ℝ) (t : ℝ≥0) :
    (gaussianReal 0 1).map (fun z ↦ x + √(t : ℝ) * z) = gaussianReal x t := by
  have hmul : Measurable (fun z : ℝ ↦ √(t : ℝ) * z) := measurable_id.const_mul _
  have hadd : Measurable (fun z : ℝ ↦ x + z) := measurable_id.const_add _
  have hvariance : (⟨(√(t : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = t :=
    NNReal.eq (Real.sq_sqrt t.coe_nonneg)
  change (gaussianReal 0 1).map ((fun z ↦ x + z) ∘ (fun z ↦ √(t : ℝ) * z)) = _
  rw [← Measure.map_map hadd hmul, gaussianReal_map_const_mul, mul_zero, mul_one]
  change (gaussianReal 0 ⟨(√(t : ℝ)) ^ 2, sq_nonneg _⟩).map (fun z ↦ x + z) = _
  rw [hvariance, gaussianReal_map_const_add, zero_add]

/-- The full-space heat law converges weakly to a unit point mass as time decreases to zero. -/
theorem tendsto_gaussianReal_dirac (x : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ (gaussianReal x t).toProbabilityMeasure)
      (𝓝 0) (𝓝 ((Measure.dirac x).toProbabilityMeasure)) := by
  let P := gaussianReal 0 1
  let X (t : ℝ≥0) (z : ℝ) := x + √(t : ℝ) * z
  have hX (t : ℝ≥0) : AEMeasurable (X t) P :=
    ((measurable_id.const_mul _).const_add _).aemeasurable
  have h : TendstoInDistribution X (𝓝 0) (fun (_ : ℝ) ↦ x) (fun _ ↦ P) P := by
    refine tendstoInDistribution_of_ae_tendsto hX aemeasurable_const (ae_of_all _ fun z ↦ ?_)
    have hc : Continuous (fun t : ℝ≥0 ↦ X t z) := by
      dsimp only [X]
      fun_prop
    simpa only [X, NNReal.coe_zero, Real.sqrt_zero, zero_mul, add_zero] using hc.tendsto 0
  have hconst : P.map (fun (_ : ℝ) ↦ x) = Measure.dirac x := by
    simp only [Measure.map_const, measure_univ, one_smul]
  have hm (t : ℝ≥0) : P.map (X t) = gaussianReal x t := map_gaussianReal_sqrt x t
  simpa only [hm, hconst] using h.tendsto

theorem tendsto_integral_gaussianReal_of_continuousAt {f : ℝ → ℝ} {x C : ℝ}
    (hf : Measurable f) (hfC : ∀ y, |f y| ≤ C) (hx : ContinuousAt f x) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ y, f y ∂gaussianReal x t) (𝓝 0) (𝓝 (f x)) := by
  let X (t : ℝ≥0) (z : ℝ) := x + √(t : ℝ) * z
  have hX (t : ℝ≥0) : Measurable (X t) := by dsimp [X]; fun_prop
  have hmap (t : ℝ≥0) : ∫ y, f y ∂gaussianReal x t = ∫ z, f (X t z) ∂gaussianReal 0 1 := by
    rw [← map_gaussianReal_sqrt x t]
    exact integral_map (hX t).aemeasurable hf.aestronglyMeasurable
  simp only [hmap]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
    (F := fun t z ↦ f (X t z)) (f := fun _ ↦ f x) (l := 𝓝 0) (fun _ ↦ C)
    (Eventually.of_forall fun t ↦ (hf.comp (hX t)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hfC _)
    (integrable_const C) (ae_of_all _ fun z ↦ ?_)
  · simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using h
  · have hcont : Continuous (fun t : ℝ≥0 ↦ X t z) := by dsimp [X]; fun_prop
    have hX₀ : X 0 z = x := by simp [X]
    exact hx.tendsto.comp (hX₀ ▸ hcont.tendsto 0)

theorem integral_heatKernel_mul_eq_integral_gaussianReal {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ) (f : ℝ → ℝ) :
    (∫ y, heatKernel t (y - x) * f y) = ∫ y, f y ∂gaussianReal x t := by
  rw [integral_gaussianReal_eq_integral_smul ht]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by
    simp only [heatKernel, gaussianPDFReal, sub_zero, smul_eq_mul]

private theorem tendsto_setIntegral_heatKernel_of_continuousAt {f : ℝ → ℝ} {x C : ℝ}
    (hf : Measurable f) (hfC : ∀ y, |f y| ≤ C) (hx : ContinuousAt ((Ioi (0 : ℝ)).indicator f) x) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ y in Ioi (0 : ℝ), heatKernel t (y - x) * f y)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 ((Ioi (0 : ℝ)).indicator f x)) := by
  have hb (y : ℝ) : |(Ioi (0 : ℝ)).indicator f y| ≤ C := by
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simpa only [indicator_of_mem hy] using hfC y
    · rw [indicator_of_notMem hy, abs_zero]
      exact (abs_nonneg (f y)).trans (hfC y)
  refine ((tendsto_integral_gaussianReal_of_continuousAt
    (hf.indicator measurableSet_Ioi) hb hx).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← integral_heatKernel_mul_eq_integral_gaussianReal (show 0 < t from ht).ne',
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy]

private theorem integrable_heatKernel_mul_bounded {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hfC : ∀ y, |f y| ≤ C) (t : ℝ≥0) (x : ℝ) :
    Integrable (fun y ↦ heatKernel t (y - x) * f y) := by
  have h : Integrable (fun y ↦ heatKernel t (y - x)) := by
    simpa only [Function.comp_def, ← sub_eq_add_neg] using
      ((measurePreserving_add_right (volume : Measure ℝ) (-x)).integrable_comp_emb
        (MeasurableEquiv.addRight (-x)).measurableEmbedding).mpr (integrable_heatKernel t)
  refine (h.mul_const C).mono' ((measurable_heatKernel.comp (measurable_const.prodMk
    (measurable_id.sub_const x))).mul hf).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hfC y) (heatKernel_nonneg _ _)

/-- The killed kernel tends to the unit point mass from every interior starting point. -/
theorem tendsto_setIntegral_dirichletHeatKernel {f : ℝ → ℝ} {x : ℝ≥0} {C : ℝ}
    (hf : Continuous f) (hfC : ∀ y, |f y| ≤ C) (hx : 0 < x) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ y in Ioi (0 : ℝ), dirichletHeatKernel t x y.toNNReal * f y)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (f x)) := by
  have hx' : 0 < (x : ℝ) := NNReal.coe_pos.mpr hx
  have hc₁ : ContinuousAt ((Ioi (0 : ℝ)).indicator f) (x : ℝ) := by
    refine hf.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx'] with y hy
    exact indicator_of_mem hy f
  have hc₂ : ContinuousAt ((Ioi (0 : ℝ)).indicator f) (-(x : ℝ)) := by
    refine (show ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) (-(x : ℝ)) from continuousAt_const)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (neg_lt_zero.mpr hx')] with y hy
    exact indicator_of_notMem (not_lt_of_ge hy.le) f
  have hlim := (tendsto_setIntegral_heatKernel_of_continuousAt hf.measurable hfC hc₁).sub
    (tendsto_setIntegral_heatKernel_of_continuousAt hf.measurable hfC hc₂)
  rw [indicator_of_mem hx', indicator_of_notMem (not_lt_of_ge (neg_nonpos.mpr hx'.le)),
    sub_zero] at hlim
  apply hlim.congr'
  filter_upwards with t
  rw [← integral_sub (integrable_heatKernel_mul_bounded hf.measurable hfC t (x : ℝ)).integrableOn
    (integrable_heatKernel_mul_bounded hf.measurable hfC t (-(x : ℝ))).integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [dirichletHeatKernel, Real.coe_toNNReal _ (le_of_lt hy), sub_neg_eq_add, sub_mul]

/-- Folding the full-line heat law across the origin gives the reflected heat kernel. -/
theorem setIntegral_neumannHeatKernel_eq {f : ℝ → ℝ} {C : ℝ} {t : ℝ≥0}
    (hf : Measurable f) (hfC : ∀ y, |f y| ≤ C) (ht : t ≠ 0) (x : ℝ≥0) :
    (∫ y in Ioi (0 : ℝ), neumannHeatKernel t x y.toNNReal * f y) =
      ∫ y, f |y| ∂gaussianReal (x : ℝ) t := by
  let F (y : ℝ) := heatKernel t (y - x) * f |y|
  have hF : Integrable F := integrable_heatKernel_mul_bounded (hf.comp continuous_abs.measurable)
    (fun y ↦ hfC |y|) t (x : ℝ)
  have hFneg : Integrable (fun y ↦ F (-y)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hF
  rw [← integral_heatKernel_mul_eq_integral_gaussianReal ht]
  change _ = ∫ y, F y
  rw [← integral_add_compl measurableSet_Ioi hF, compl_Ioi]
  have hneg : (∫ y in Ioi (0 : ℝ), F (-y)) = ∫ y in Iic (0 : ℝ), F y := by
    rw [integral_comp_neg_Ioi, neg_zero]
  rw [← hneg, ← integral_add hF.integrableOn hFneg.integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [neumannHeatKernel, Real.coe_toNNReal _ (le_of_lt hy), F, abs_neg, abs_of_pos hy,
    show -y - (x : ℝ) = -(y + (x : ℝ)) by ring, heatKernel_neg, add_mul]

/-- The reflected heat kernel has the unit-delta initial limit, including at the wall. -/
theorem tendsto_setIntegral_neumannHeatKernel {f : ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hfC : ∀ y, |f y| ≤ C) (x : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ y in Ioi (0 : ℝ), neumannHeatKernel t x y.toNNReal * f y)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (f x)) := by
  have h := tendsto_integral_gaussianReal_of_continuousAt (x := (x : ℝ))
    (hf.measurable.comp continuous_abs.measurable) (fun y ↦ hfC |y|)
    (hf.comp continuous_abs).continuousAt
  simp only [Function.comp_apply, abs_of_nonneg x.coe_nonneg] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (setIntegral_neumannHeatKernel_eq hf.measurable hfC (show 0 < t from ht).ne' x).symm

/-- The Robin heat kernel has the same unit-delta initial limit as reflection,
including when the starting point is the wall. -/
theorem tendsto_setIntegral_robinHeatKernel {f : ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hfC : ∀ y, |f y| ≤ C) (α : ℝ) (x : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ y in Ioi (0 : ℝ), robinHeatKernel α t x y.toNNReal * f y)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (f x)) := by
  let D (t : ℝ≥0) (y : ℝ) :=
    (robinHeatKernel α t x y.toNNReal - neumannHeatKernel t x y.toNNReal) * f y
  let K (t : ℝ≥0) :=
    (2 * |α - 1 / 2| * Real.exp ((α - 1 / 2) ^ 2 * (t : ℝ)) * √(Real.pi * (t : ℝ))) * C
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hfC 0)
  have hK (t : ℝ≥0) : 0 ≤ K t := by dsimp [K]; positivity
  have hmN (t : ℝ≥0) : Measurable (fun y : ℝ ↦ neumannHeatKernel t x y.toNNReal) := by
    simp only [neumannHeatKernel, heatKernel_apply, Real.coe_toNNReal']
    fun_prop
  have hdom (t : ℝ≥0) (ht : t ≠ 0) :
      ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioi 0), ‖D t y‖ ≤ K t * heatKernel t (y - x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h := abs_robinHeatKernel_sub_neumannHeatKernel_le ht α x y.toNNReal
    rw [Real.coe_toNNReal _ (le_of_lt hy)] at h
    simp only [D, Real.norm_eq_abs, abs_mul]
    dsimp only [K]
    calc
      _ ≤ _ := mul_le_mul h (hfC y) (abs_nonneg _) (by
        apply mul_nonneg (by positivity) (heatKernel_nonneg _ _))
      _ = _ := by ring
  have hInt (t : ℝ≥0) : Integrable (fun y ↦ heatKernel t (y - x)) := by
    simpa only [mul_one] using integrable_heatKernel_mul_bounded (f := fun _ ↦ 1)
      measurable_const (fun _ ↦ abs_one.le) t (x : ℝ)
  have hD (t : ℝ≥0) (ht : t ≠ 0) : IntegrableOn (D t) (Ioi 0) := by
    have hm : Measurable (fun y : ℝ ↦ (t, x, y.toNNReal)) := by fun_prop
    exact ((hInt t).const_mul (K t)).integrableOn.mono'
      ((((measurable_robinHeatKernel α).comp hm).sub (hmN t)).mul hf.measurable).aestronglyMeasurable
      (hdom t ht)
  have hmass (t : ℝ≥0) (ht : t ≠ 0) : (∫ y in Ioi (0 : ℝ), heatKernel t (y - x)) ≤ 1 := by
    refine (setIntegral_le_integral (hInt t) (ae_of_all _ fun y ↦ heatKernel_nonneg t (y - x))).trans_eq ?_
    simpa only [mul_one, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      using integral_heatKernel_mul_eq_integral_gaussianReal ht (x : ℝ) (fun _ ↦ 1)
  have hsmall : Tendsto (fun t : ℝ≥0 ↦ ∫ y in Ioi (0 : ℝ), D t y)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    have hKcont : Continuous K := by dsimp [K]; fun_prop
    have hKzero : K 0 = 0 := by simp [K]
    refine squeeze_zero_norm' ?_ ((hKcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hKzero]))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := (show 0 < t from ht).ne'
    calc
      _ ≤ ∫ y in Ioi (0 : ℝ), K t * heatKernel t (y - x) :=
        norm_integral_le_of_norm_le ((hInt t).const_mul (K t)).integrableOn (hdom t ht')
      _ ≤ _ := by
        rw [integral_const_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hmass t ht') (hK t)
  have hNeumannInt (t : ℝ≥0) : IntegrableOn (fun y ↦ neumannHeatKernel t x y.toNNReal * f y) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrable_heatKernel_mul_bounded hf.measurable hfC t (x : ℝ)).add
      (integrable_heatKernel_mul_bounded hf.measurable hfC t (-(x : ℝ)))).integrableOn
      ?_ measurableSet_Ioi
    intro y hy
    simp only [neumannHeatKernel, Pi.add_apply, Real.coe_toNNReal _ (le_of_lt hy), sub_neg_eq_add, add_mul]
  have hlim := (tendsto_setIntegral_neumannHeatKernel hf hfC x).add hsmall
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← integral_add (hNeumannInt t) (hD t (show 0 < t from ht).ne')]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by simp only [D]; ring

end HalfSpaceKPZ
