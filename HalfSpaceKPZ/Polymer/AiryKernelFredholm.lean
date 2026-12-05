module

public import HalfSpaceKPZ.Polymer.FredholmGramSeries
public import HalfSpaceKPZ.Probability.L2Tensor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The Airy kernel and its absolutely convergent Fredholm series -/

public section

open Filter MeasureTheory Real Set
open scoped InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def airyIntegrand (x v : ℝ) : ℝ :=
  exp (-v^2)*cos ((1-x)*v-v^3/3)

/-- The real form of the Airy `Ai` contour integral on the vertical line
with real part one. -/
@[expose] noncomputable def airyAi (x : ℝ) : ℝ :=
  exp (1/3-x)/(2*π)*(∫ v : ℝ, airyIntegrand x v)

/-- A Gaussian bound for the contour representation of `Ai`. -/
@[expose] noncomputable def airyBoundConstant : ℝ := exp (1/3)/(2*π)*sqrt π

private theorem airyBoundConstant_pos : 0 < airyBoundConstant := by
  unfold airyBoundConstant
  positivity

private theorem norm_airyIntegrand_le (x v : ℝ) : ‖airyIntegrand x v‖ ≤ exp (-v^2) := by
  unfold airyIntegrand
  rw [norm_mul,Real.norm_of_nonneg (exp_nonneg _),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (exp_nonneg _) (abs_cos_le_one _)

private theorem integrable_airyGaussian : Integrable (fun v : ℝ ↦ exp (-v^2)) := by
  simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)

theorem integrable_airyIntegrand (x : ℝ) : Integrable (airyIntegrand x) := by
  apply integrable_airyGaussian.mono' ?_ (Eventually.of_forall (norm_airyIntegrand_le x))
  have h : Continuous (airyIntegrand x) := by unfold airyIntegrand; fun_prop
  exact h.measurable.aestronglyMeasurable

/-- `Ai` is continuous, by domination on the vertical contour. -/
theorem continuous_airyAi : Continuous airyAi := by
  have h : Continuous (fun x : ℝ ↦ ∫ v : ℝ, airyIntegrand x v) :=
    continuous_of_dominated (fun x ↦ (integrable_airyIntegrand x).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall (norm_airyIntegrand_le x)) integrable_airyGaussian
      (Eventually.of_forall fun v ↦ by unfold airyIntegrand; fun_prop)
  unfold airyAi
  have hc : Continuous (fun x : ℝ ↦ exp (1/3-x)/(2*π)) := by fun_prop
  exact hc.mul h

/-- The positive tail of `Ai` has the exponential bound supplied by the
fixed vertical contour. -/
theorem norm_airyAi_le (x : ℝ) : ‖airyAi x‖ ≤ airyBoundConstant*exp (-x) := by
  have hG : ∫ v : ℝ, exp (-v^2) = sqrt π := by
    simpa only [neg_mul,one_mul,div_one] using integral_gaussian (1:ℝ)
  have h := (norm_integral_le_integral_norm (airyIntegrand x)).trans
    (integral_mono (integrable_airyIntegrand x).norm integrable_airyGaussian (norm_airyIntegrand_le x))
  rw [hG] at h
  unfold airyAi airyBoundConstant
  have hc : 0 ≤ exp (1/3-x)/(2*π) := by positivity
  rw [norm_mul,Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
  rw [sub_eq_add_neg,exp_add]
  ring

/-- The Airy kernel used in the GUE Tracy–Widom Fredholm determinant. -/
@[expose] noncomputable def airyKernel (x y : ℝ) : ℝ :=
  ∫ u in Ioi (0:ℝ), airyAi (x+u)*airyAi (y+u)

theorem measurable_airyKernel : Measurable (Function.uncurry airyKernel) := by
  have h : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ airyAi (q.2.1+q.1)*airyAi (q.2.2+q.1)) :=
    (continuous_airyAi.comp (continuous_snd.fst.add continuous_fst)).mul
      (continuous_airyAi.comp (continuous_snd.snd.add continuous_fst))
  exact h.measurable.stronglyMeasurable.integral_prod_left'.measurable

/-- An integrable upper bound for the square of the Airy feature. -/
@[expose] noncomputable def airyDiagonalBound (x : ℝ) : ℝ := airyBoundConstant^2*exp (-2*x)/2

private theorem airyAi_sq_le (x u : ℝ) : airyAi (x+u)^2 ≤
    (airyBoundConstant^2*exp (-2*x))*exp (-2*u) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_airyAi_le (x+u)) 2
  have hExp : (exp (-(x+u)))^2 = exp (-2*x)*exp (-2*u) := by
    rw [← exp_natCast_mul,← exp_add]
    congr 1
    push_cast
    ring
  rw [Real.norm_eq_abs,sq_abs,mul_pow,hExp,← mul_assoc] at h
  exact h

private theorem memLp_airyFeature (x : ℝ) : MemLp (fun u ↦ airyAi (x+u)) 2 (volume.restrict (Ioi 0)) := by
  have hC : Continuous (fun u ↦ airyAi (x+u)) := continuous_airyAi.comp (continuous_const.add continuous_id)
  refine (memLp_two_iff_integrable_sq hC.measurable.aestronglyMeasurable).mpr ?_
  refine ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
    (airyBoundConstant^2*exp (-2*x))).mono' (hC.measurable.pow_const _).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact airyAi_sq_le x u

/-- The vector whose inner products give the Airy kernel. -/
noncomputable def airyFeature (x : ℝ) : Lp ℝ 2 (volume.restrict (Ioi (0:ℝ))) :=
  (memLp_airyFeature x).toLp _

theorem coeFn_airyFeature (x : ℝ) :
    ⇑(airyFeature x) =ᵐ[volume.restrict (Ioi 0)] fun u ↦ airyAi (x+u) := (memLp_airyFeature x).coeFn_toLp

theorem airyKernel_eq_inner (x y : ℝ) : airyKernel x y = ⟪airyFeature x,airyFeature y⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae (by
    filter_upwards [coeFn_airyFeature x,coeFn_airyFeature y] with u hu hv
    simp [hu,hv,mul_comm])

theorem norm_airyFeature_sq_le (x : ℝ) : ‖airyFeature x‖^2 ≤ airyDiagonalBound x := by
  have hF := (memLp_two_iff_integrable_sq
    (continuous_airyAi.comp (continuous_const.add continuous_id)).measurable.aestronglyMeasurable).mp (memLp_airyFeature x)
  rw [norm_sq_L2_eq_integral_sq,integral_congr_ae ((coeFn_airyFeature x).mono fun _ h ↦ congrArg (· ^ 2) h)]
  refine (integral_mono hF ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _)
    (airyAi_sq_le x)).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
  unfold airyDiagonalBound
  norm_num
  ring

theorem continuous_airyFeature : Continuous airyFeature := by
  rw [continuous_iff_continuousAt]
  intro x
  have hDist (y : ℝ) : ‖airyFeature y-airyFeature x‖^2 =
      ∫ u in Ioi (0:ℝ), (airyAi (y+u)-airyAi (x+u))^2 := by
    rw [norm_sq_L2_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (airyFeature y) (airyFeature x),coeFn_airyFeature y,coeFn_airyFeature x] with u h hu hv
    simpa only [Pi.sub_apply,hu,hv] using congrArg (· ^ 2) h
  let M := 4*(airyBoundConstant^2*exp (-2*(x-1)))
  have hT : Tendsto (fun y ↦ ∫ u in Ioi (0:ℝ), (airyAi (y+u)-airyAi (x+u))^2) (𝓝 x) (𝓝 0) := by
    have hzero : (∫ u in Ioi (0:ℝ), (0:ℝ)) = 0 := integral_zero _ _
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioi (0:ℝ))) (l := 𝓝 x)
      (F := fun y u ↦ (airyAi (y+u)-airyAi (x+u))^2)
      (f := fun _ ↦ (0:ℝ)) (fun u ↦ M*exp (-2*u))
    rw [hzero] at h
    refine h ?_ ?_ ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _) ?_
    · exact Eventually.of_forall fun y ↦ ((continuous_airyAi.comp (continuous_const.add continuous_id)).sub
        (continuous_airyAi.comp (continuous_const.add continuous_id))).pow 2 |>.measurable.aestronglyMeasurable
    · have hN : ∀ᶠ y : ℝ in 𝓝 x, x-1 < y := Ioi_mem_nhds (by linarith)
      filter_upwards [hN] with y hy
      exact Eventually.of_forall fun u ↦ by
        have hMajor (z : ℝ) (hz : x-1 ≤ z) :
            (airyBoundConstant^2*exp (-2*z))*exp (-2*u) ≤ (airyBoundConstant^2*exp (-2*(x-1)))*exp (-2*u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (sq_nonneg _)) (exp_nonneg _)
        have hy' := (airyAi_sq_le y u).trans (hMajor y hy.le)
        have hx' := (airyAi_sq_le x u).trans (hMajor x (by linarith))
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp [M]
        nlinarith [sq_nonneg (airyAi (y+u)+airyAi (x+u))]
    · exact Eventually.of_forall fun u ↦ by
        have ht : Tendsto (fun y ↦ airyAi (y+u)) (𝓝 x) (𝓝 (airyAi (x+u))) :=
          (continuous_airyAi.comp (continuous_id.add continuous_const)).continuousAt
        simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
          (ht.sub (tendsto_const_nhds (x := airyAi (x+u)))).pow 2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := (continuous_sqrt.tendsto 0).comp hT
  change Tendsto (fun y ↦ sqrt (∫ u in Ioi (0:ℝ), (airyAi (y+u)-airyAi (x+u))^2)) (𝓝 x) (𝓝 (sqrt 0)) at he
  simpa only [← hDist,sqrt_sq (norm_nonneg _),sqrt_zero] using he

/-- The Airy-kernel Fredholm series at the cutoff `s`. -/
@[expose] noncomputable def airyFredholmFunction (s : ℝ) : ℝ :=
  gramFredholmDet (volume.restrict (Ioi s)) airyKernel

/-- The Airy Fredholm series is continuous in the lower cutoff. -/
theorem continuous_airyFredholmFunction : Continuous airyFredholmFunction := by
  have he : airyKernel = fun x y ↦ ⟪airyFeature x,airyFeature y⟫_ℝ := funext fun x ↦ funext (airyKernel_eq_inner x)
  have hm : Measurable (fun q : ℝ × ℝ ↦ ⟪airyFeature q.1,airyFeature q.2⟫_ℝ) := by
    change Measurable (Function.uncurry (fun x y ↦ ⟪airyFeature x,airyFeature y⟫_ℝ))
    rw [← he]
    exact measurable_airyKernel
  unfold airyFredholmFunction
  rw [he]
  exact continuous_gramFredholmDet_restrict_Ioi airyFeature hm (fun s ↦
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul (airyBoundConstant^2)).div_const _)
    norm_airyFeature_sq_le

/-- The Airy Fredholm function tends to one at the upper end of the real
line, as its integrated diagonal tends to zero. -/
theorem tendsto_airyFredholmFunction_atTop : Tendsto airyFredholmFunction atTop (𝓝 1) := by
  let g (s : ℝ) := ∫ x in Ioi s, airyDiagonalBound x
  have hE : Tendsto (fun s : ℝ ↦ exp (-2*s)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := (hE.div_const 2).const_mul (airyBoundConstant^2/2)
    simp only [zero_div,mul_zero] at h
    refine h.congr' (Eventually.of_forall fun s ↦ ?_)
    unfold g airyDiagonalBound
    simp_rw [show ∀ x : ℝ, airyBoundConstant^2*exp (-2*x)/2 = (airyBoundConstant^2/2)*exp (-2*x) by intro x; ring]
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
    ring
  have hu : Tendsto (fun s ↦ g s/(1-g s)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hg
    simp only [sub_zero] at h
    have hd := hg.div h one_ne_zero
    change Tendsto (fun s ↦ g s/(1-g s)) atTop (𝓝 (0/1)) at hd
    simpa only [zero_div] using hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hu
  filter_upwards [hg.eventually_lt_const zero_lt_one] with s hs
  have he : airyKernel = fun x y ↦ ⟪airyFeature x,airyFeature y⟫_ℝ := funext fun x ↦ funext (airyKernel_eq_inner x)
  have hm : Measurable (fun q : ℝ × ℝ ↦ ⟪airyFeature q.1,airyFeature q.2⟫_ℝ) := by
    change Measurable (Function.uncurry (fun x y ↦ ⟪airyFeature x,airyFeature y⟫_ℝ))
    rw [← he]
    exact measurable_airyKernel
  have hi : IntegrableOn airyDiagonalBound (Ioi s) :=
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul (airyBoundConstant^2)).div_const _
  unfold airyFredholmFunction
  rw [he]
  exact norm_gramFredholmDet_sub_one_le_of_gram (volume.restrict (Ioi s)) airyFeature hm hi norm_airyFeature_sq_le hs

end HalfSpaceKPZ.Polymer
