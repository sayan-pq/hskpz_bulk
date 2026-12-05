module

public import HalfSpaceKPZ.Probability.BrownianBridgeSoftWeightContinuity
public import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity of the soft bridge with varying endpoint and duration -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ

theorem continuous_brownianBridgePath_positive :
    Continuous (fun p : {T : ℝ≥0 // 0 < T} × ℝ × ℝ × C(ℝ≥0,ℝ) ↦
      brownianBridgePath p.1.val p.2.1 p.2.2.1 p.2.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let P := {T : ℝ≥0 // 0 < T} × ℝ × ℝ × C(ℝ≥0,ℝ)
  let q (p : P × ℝ≥0) := (p.2:ℝ)/(p.1.1.val:ℝ)
  have hq : Continuous q := by
    apply (NNReal.continuous_coe.comp continuous_snd).div
      (NNReal.continuous_coe.comp (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)))
    exact fun p ↦ (NNReal.coe_pos.mpr p.1.1.property).ne'
  change Continuous (fun p : P × ℝ≥0 ↦
    p.1.2.2.2 p.2-q p*p.1.2.2.2 p.1.1.val+(p.1.2.1+q p*(p.1.2.2.1-p.1.2.1)))
  have cPath : Continuous (fun p : P × ℝ≥0 ↦ p.1.2.2.2) := by dsimp only [P]; fun_prop
  have cTime : Continuous (fun p : P × ℝ≥0 ↦ p.1.1.val) := by dsimp only [P]; fun_prop
  have cLeft : Continuous (fun p : P × ℝ≥0 ↦ p.1.2.1) := by dsimp only [P]; fun_prop
  have cRight : Continuous (fun p : P × ℝ≥0 ↦ p.1.2.2.1) := by dsimp only [P]; fun_prop
  exact (continuous_eval.comp (cPath.prodMk continuous_snd)).sub
    (hq.mul (continuous_eval.comp (cPath.prodMk cTime))) |>.add (cLeft.add (hq.mul (cRight.sub cLeft)))

private theorem bridgeSoftWeight_eq_unitIntegral (T : ℝ≥0) (H : C(ℝ,ℝ)) (g f : C(ℝ≥0,ℝ)) :
    bridgeSoftWeight T H g f =
      exp (-((T:ℝ)*(∫ x in Icc (0:ℝ) 1,
        H (g ((T:ℝ)*x).toNNReal-f ((T:ℝ)*x).toNNReal)))) := by
  let h (x : ℝ) := H (g x.toNNReal-f x.toNNReal)
  change exp (-(∫ x in Icc (0:ℝ) (T:ℝ), h x)) =
    exp (-((T:ℝ)*(∫ x in Icc (0:ℝ) 1, h ((T:ℝ)*x))))
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) h (T:ℝ)
  have hInt : (∫ x in (0:ℝ)..(T:ℝ), h x) = (∫ x in Icc (0:ℝ) (T:ℝ), h x) :=
    (intervalIntegral.integral_of_le (f := h) T.property).trans integral_Icc_eq_integral_Ioc.symm
  rw [mul_zero,mul_one,smul_eq_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    hInt,← integral_Icc_eq_integral_Ioc] at hscale
  rw [hscale]

/-- The normalized-time formula gives joint continuity of the weight in
the duration, the lower curve, and the bridge path. -/
theorem continuous_bridgeSoftWeight_withDuration (H : C(ℝ,ℝ)) :
    Continuous (fun p : ℝ≥0 × C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦ bridgeSoftWeight p.1 H p.2.1 p.2.2) := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  let K (q : ℝ≥0 × C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) (x : ℝ) :=
    H (q.2.1 ((q.1:ℝ)*x).toNNReal-q.2.2 ((q.1:ℝ)*x).toNNReal)
  let J := Icc (0:ℝ) 1
  have cK : Continuous (Function.uncurry K) := by
    unfold K Function.uncurry
    fun_prop
  have hCompact : IsCompact ((insert p (range u)) ×ˢ J) := hu.isCompact_insert_range.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hCompact.bddAbove_image cK.norm.continuousOn
  have hConv : Tendsto (fun n ↦ ∫ y in J, K (u n) y) atTop (𝓝 (∫ y in J, K p y)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (cK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := (1:ℝ)))] with y hy
      exact hB (mem_image_of_mem _ ⟨mem_insert_of_mem _ (mem_range_self n),hy⟩)
    · exact Eventually.of_forall fun y ↦ (cK.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu
  simp_rw [bridgeSoftWeight_eq_unitIntegral]
  exact continuous_exp.continuousAt.tendsto.comp (((NNReal.continuous_coe.comp continuous_fst).continuousAt.tendsto.comp hu).mul hConv).neg

/-- Brownian motion with the endpoint removed and the affine endpoints added. -/
@[expose] noncomputable def brownianBridgeReference (T : ℝ≥0) (a b : ℝ) : ProbabilityMeasure C(ℝ≥0,ℝ) :=
  ⟨brownianPathLaw.map (brownianBridgePath T a b),
    (Measure.isProbabilityMeasure_map_iff (measurable_brownianBridgePath _ _ _).aemeasurable).mpr inferInstance⟩

/-- The normalized soft bridge law as a probability measure. -/
@[expose] noncomputable def brownianBridgeSoftProbability (T : ℝ≥0) (a b : ℝ)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (lower : C(ℝ≥0,ℝ)) : ProbabilityMeasure C(ℝ≥0,ℝ) :=
  let k := (boundedBridgeSoftWeight T H hH).compContinuous
    ⟨fun f : C(ℝ≥0,ℝ) ↦ (lower,f),continuous_const.prodMk continuous_id⟩
  probabilityTilt (brownianBridgeReference T a b) k (fun _ ↦ exp_pos _)

theorem coe_brownianBridgeSoftProbability (T : ℝ≥0) (a b : ℝ)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (lower : C(ℝ≥0,ℝ)) :
    (brownianBridgeSoftProbability T a b H hH lower : Measure _) = brownianBridgeSoftLaw T a b H lower := rfl

private theorem integral_brownianBridgeSoftLaw_eq_ratio (T : ℝ≥0) (a b : ℝ)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (lower : C(ℝ≥0,ℝ)) (g : C(ℝ≥0,ℝ) →ᵇ ℝ) :
    (∫ f, g f ∂brownianBridgeSoftLaw T a b H lower) =
      (∫ w, bridgeSoftWeight T H lower (brownianBridgePath T a b w)*g (brownianBridgePath T a b w) ∂brownianPathLaw) /
      (∫ w, bridgeSoftWeight T H lower (brownianBridgePath T a b w) ∂brownianPathLaw) := by
  let k : C(ℝ≥0,ℝ) →ᵇ ℝ := (boundedBridgeSoftWeight T H hH).compContinuous
    ⟨fun f ↦ (lower,f),continuous_const.prodMk continuous_id⟩
  have hk (f : C(ℝ≥0,ℝ)) : 0 < k f := exp_pos _
  change ∫ f, g f ∂(probabilityTilt (brownianBridgeReference T a b) k hk : Measure _) = _
  rw [integral_probabilityTilt]
  have mB := (measurable_brownianBridgePath T a b).aemeasurable (μ := brownianPathLaw)
  change (∫ f, k f*g f ∂brownianPathLaw.map (brownianBridgePath T a b)) /
    (∫ f, k f ∂brownianPathLaw.map (brownianBridgePath T a b)) = _
  have hMeas : AEStronglyMeasurable (fun f ↦ k f*g f) (brownianPathLaw.map (brownianBridgePath T a b)) :=
    (k.continuous.mul g.continuous).aestronglyMeasurable
  rw [integral_map mB hMeas,
    integral_map mB k.continuous.aestronglyMeasurable]
  rfl

/-- Expectations of bounded continuous tests under the normalized soft
bridge vary continuously with the duration, endpoints and lower curve. -/
theorem continuous_integral_brownianBridgeSoftLaw (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (g : C(ℝ≥0,ℝ) →ᵇ ℝ) :
    Continuous (fun p : {T : ℝ≥0 // 0 < T} × ℝ × ℝ × C(ℝ≥0,ℝ) ↦
      ∫ f, g f ∂brownianBridgeSoftLaw p.1.val p.2.1 p.2.2.1 H p.2.2.2) := by
  let P := {T : ℝ≥0 // 0 < T} × ℝ × ℝ × C(ℝ≥0,ℝ)
  let B (p : P × C(ℝ≥0,ℝ)) := brownianBridgePath p.1.1.val p.1.2.1 p.1.2.2.1 p.2
  let W (p : P × C(ℝ≥0,ℝ)) := bridgeSoftWeight p.1.1.val H p.1.2.2.2 (B p)
  have cB : Continuous B := continuous_brownianBridgePath_positive.comp
    (show Continuous (fun p : P × C(ℝ≥0,ℝ) ↦ (p.1.1,p.1.2.1,p.1.2.2.1,p.2)) from by dsimp only [P]; fun_prop)
  have cW : Continuous W := (continuous_bridgeSoftWeight_withDuration H).comp
    (show Continuous (fun p : P × C(ℝ≥0,ℝ) ↦ (p.1.1.val,p.1.2.2.2,B p)) from
      (show Continuous (fun p : P × C(ℝ≥0,ℝ) ↦ p.1.1.val) from by dsimp only [P]; fun_prop).prodMk
        ((show Continuous (fun p : P × C(ℝ≥0,ℝ) ↦ p.1.2.2.2) from by dsimp only [P]; fun_prop).prodMk cB))
  have hW (p : P × C(ℝ≥0,ℝ)) : W p ∈ Ioc 0 1 := by
    unfold W bridgeSoftWeight
    exact ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hH _))⟩
  have cont_integral (V : P × C(ℝ≥0,ℝ) → ℝ) (cV : Continuous V)
      (C : ℝ) (hV : ∀ q, ‖V q‖ ≤ C) :
      Continuous (fun p : P ↦ ∫ w, V (p,w) ∂brownianPathLaw) := by
    rw [continuous_iff_seqContinuous]
    intro u p hu
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (cV.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun w ↦ hV (u n,w)) ?_
    exact Eventually.of_forall fun w ↦ (cV.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu
  have cD := cont_integral W cW 1 (fun p ↦ by rw [Real.norm_of_nonneg (hW p).1.le]; exact (hW p).2)
  have cN := cont_integral (fun p ↦ W p*g (B p)) (cW.mul (g.continuous.comp cB)) ‖g‖ (fun p ↦ by
    have h := g.norm_coe_le_norm (B p)
    simpa only [one_mul,norm_mul] using mul_le_mul ((show ‖W p‖ ≤ 1 by rw [Real.norm_of_nonneg (hW p).1.le]; exact (hW p).2))
      h (norm_nonneg _) zero_le_one)
  have hD (p : P) : (∫ w, W (p,w) ∂brownianPathLaw) ≠ 0 := by
    have hInt : Integrable (fun w ↦ W (p,w)) brownianPathLaw :=
      Integrable.of_bound (cW.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable 1
        (Eventually.of_forall fun w ↦ by rw [Real.norm_of_nonneg (hW (p,w)).1.le]; exact (hW (p,w)).2)
    apply ne_of_gt
    refine (integral_pos_iff_support_of_nonneg (fun w ↦ (hW (p,w)).1.le) hInt).mpr ?_
    rw [show Function.support (fun w ↦ W (p,w)) = univ from eq_univ_of_forall fun w ↦ (hW (p,w)).1.ne',measure_univ]
    exact zero_lt_one
  simp_rw [integral_brownianBridgeSoftLaw_eq_ratio _ _ _ H hH]
  exact cN.div cD hD

/-- The normalized soft bridge is a measurable kernel in all its parameters. -/
theorem measurable_brownianBridgeSoftLaw (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    Measurable (fun p : {T : ℝ≥0 // 0 < T} × ℝ × ℝ × C(ℝ≥0,ℝ) ↦
      brownianBridgeSoftLaw p.1.val p.2.1 p.2.2.1 H p.2.2.2) := by
  let P := {T : ℝ≥0 // 0 < T} × ℝ × ℝ × C(ℝ≥0,ℝ)
  let B (p : P × C(ℝ≥0,ℝ)) := brownianBridgePath p.1.1.val p.1.2.1 p.1.2.2.1 p.2
  have cB : Continuous B := continuous_brownianBridgePath_positive.comp
    (show Continuous (fun p : P × C(ℝ≥0,ℝ) ↦ (p.1.1,p.1.2.1,p.1.2.2.1,p.2)) from by dsimp only [P]; fun_prop)
  let μ : Kernel P C(ℝ≥0,ℝ) := (Kernel.id.prod (Kernel.const P brownianPathLaw)).map B
  have hμ (p : P) : μ p = brownianPathLaw.map (brownianBridgePath p.1.val p.2.1 p.2.2.1) := by
    rw [Kernel.map_apply _ cB.measurable,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
      Measure.map_map cB.measurable measurable_prodMk_left]
    rfl
  let W (p : P × C(ℝ≥0,ℝ)) := ENNReal.ofReal (bridgeSoftWeight p.1.1.val H p.1.2.2.2 p.2)
  have mW : Measurable W := ((continuous_bridgeSoftWeight_withDuration H).comp
    (show Continuous (fun p : P × C(ℝ≥0,ℝ) ↦ (p.1.1.val,p.1.2.2.2,p.2)) from
      by dsimp only [P]; fun_prop)).measurable.ennreal_ofReal
  apply Measure.measurable_measure.mpr
  intro s hs
  have hMass (p : P) : ENNReal.ofReal (∫ f, bridgeSoftWeight p.1.val H p.2.2.2 f ∂μ p) = ∫⁻ f, W (p,f) ∂μ p := by
    let k := (boundedBridgeSoftWeight p.1.val H hH).compContinuous
      ⟨fun f : C(ℝ≥0,ℝ) ↦ (p.2.2.2,f),continuous_const.prodMk continuous_id⟩
    exact ofReal_integral_eq_lintegral_ofReal (k.integrable _) (Eventually.of_forall fun _ ↦ (exp_pos _).le)
  have hApply (p : P) : brownianBridgeSoftLaw p.1.val p.2.1 p.2.2.1 H p.2.2.2 s =
      (∫⁻ f, W (p,f) ∂μ p)⁻¹*(∫⁻ f in s, W (p,f) ∂μ p) := by
    unfold brownianBridgeSoftLaw
    rw [← hμ,smul_apply,smul_eq_mul,withDensity_apply _ hs,hMass]
  simp_rw [hApply]
  refine (mW.lintegral_kernel_prod_right' (κ := μ)).inv.mul ?_
  have hInd (p : P) : (∫⁻ f in s, W (p,f) ∂μ p) =
      ∫⁻ f, (Prod.snd ⁻¹' s).indicator W (p,f) ∂μ p := (lintegral_indicator hs _).symm
  simp_rw [hInd]
  exact (mW.indicator (measurable_snd hs)).lintegral_kernel_prod_right' (κ := μ)

end HalfSpaceKPZ
