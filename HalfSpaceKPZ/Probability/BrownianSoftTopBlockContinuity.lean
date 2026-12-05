module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeWindowKernel
import HalfSpaceKPZ.Probability.BrownianBridgeVariableSoftLaw

/-! # Continuity of soft Brownian resampling in its exterior data -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def softTopBlockWeightReal {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)) : ℝ :=
  (∏ j : Fin m, bridgeSoftWeight T H (p.2 j.succ) (p.2 j.castSucc)) *
    bridgeSoftWeight T H (p.1 0) (p.2 (Fin.last m))

private theorem continuous_softTopBlockWeightReal (m l : ℕ) (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Continuous (softTopBlockWeightReal (m := m) (l := l) T H) := by
  let P := BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)
  unfold softTopBlockWeightReal
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    have h : Continuous (fun p : P ↦ (p.2 j.succ,p.2 j.castSucc)) := by dsimp only [P]; fun_prop
    exact (continuous_bridgeSoftWeight T H).comp h
  · have h : Continuous (fun p : P ↦ (p.1 0,p.2 (Fin.last m))) := by dsimp only [P]; fun_prop
    exact (continuous_bridgeSoftWeight T H).comp h

private theorem ofReal_softTopBlockWeightReal {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)) :
    ENNReal.ofReal (softTopBlockWeightReal T H p) = brownianSoftBridgeTopBlockWeight T H p := by
  unfold softTopBlockWeightReal brownianSoftBridgeTopBlockWeight brownianSoftBridgeChainWeight
    consecutiveGridProduct brownianSoftBridgeInteraction bridgeSoftWeight
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ exp_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ exp_nonneg _)]

private def softTopBlockReferencePaths (m l : ℕ) (σ : ℝ) (T : ℝ≥0)
    (p : BrownianBridgeEndpointPair ((m+1)+(l+1))) (f : BrownianBridgeFamily (m+1)) :
    BrownianBridgeFamily (m+1) := fun j ↦ scaledBrownianBridgePath σ T
  (p.1 (Fin.castAdd (l+1) j)) (p.2 (Fin.castAdd (l+1) j)) (f j)

private theorem continuous_softTopBlockReferencePaths (m l : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) : Continuous (Function.uncurry (softTopBlockReferencePaths m l σ T)) := by
  apply continuous_pi
  intro j
  let k := Fin.castAdd (l+1) j
  let P := BrownianBridgeEndpointPair ((m+1)+(l+1)) × BrownianBridgeFamily (m+1)
  let D (p : P) : {s : ℝ≥0 // 0 < s} × ℝ × ℝ × C(ℝ≥0,ℝ) :=
    (⟨T,hT⟩,p.1.1 k/σ,p.1.2 k/σ,p.2 j)
  have hD : Continuous D := by dsimp only [D,P,k]; fun_prop
  exact (continuous_brownianBridgePath_positive.comp hD).const_smul σ

/-- Expectations of bounded continuous window tests are continuous in the
two endpoint vectors and the lower paths that enter the soft interaction. -/
theorem continuous_integral_brownianSoftBridgeTopBlockKernel {m l : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ v, 0 ≤ H v)
    (g : BrownianBridgeFamily (m+1) →ᵇ ℝ) :
    Continuous (fun p : BrownianBridgeEndpointPair ((m+1)+(l+1)) × BrownianBridgeFamily (l+1) ↦
      ∫ f, g f ∂brownianSoftBridgeTopBlockKernel (m := m) (l := l) T H σ p.1.1 p.1.2 p.2) := by
  let U := BrownianBridgeFamily (m+1)
  let V := BrownianBridgeEndpointPair ((m+1)+(l+1)) × BrownianBridgeFamily (l+1)
  let μ : Measure U := Measure.pi fun _ ↦ brownianPathLaw
  let B (p : V) := softTopBlockReferencePaths m l σ T p.1
  let W (p : V) (f : U) := softTopBlockWeightReal T H (p.2,B p f)
  have hB : Continuous (Function.uncurry B) :=
    (continuous_softTopBlockReferencePaths m l σ hT).comp (continuous_fst.fst.prodMk continuous_snd)
  have hW : Continuous (Function.uncurry W) :=
    (continuous_softTopBlockWeightReal m l T H).comp (continuous_fst.snd.prodMk hB)
  have hWeightRange (lwr : BrownianBridgeFamily (l+1)) (f : U) :
      softTopBlockWeightReal T H (lwr,f) ∈ Ioc (0:ℝ) 1 := by
    have hpos := brownianSoftBridgeTopBlockWeight_pos T H (lwr,f)
    have hle := brownianSoftBridgeTopBlockWeight_le_one T H hH (lwr,f)
    rw [← ofReal_softTopBlockWeightReal] at hpos hle
    exact ⟨ENNReal.ofReal_pos.mp hpos,ENNReal.ofReal_le_one.mp hle⟩
  have hRange (p : V) (f : U) : W p f ∈ Ioc (0:ℝ) 1 := hWeightRange p.2 (B p f)
  have hForm (p : V) :
      (∫ f, g f ∂brownianSoftBridgeTopBlockKernel (m := m) (l := l) T H σ p.1.1 p.1.2 p.2) =
      (∫ f, W p f * g (B p f) ∂μ)/(∫ f, W p f ∂μ) := by
    let ν : Measure U := Measure.pi fun j ↦ scaledBrownianBridgeReferenceMeasure σ T
      (p.1.1 (Fin.castAdd (l+1) j)) (p.1.2 (Fin.castAdd (l+1) j))
    have hBc : Continuous (B p) := hB.comp (continuous_const.prodMk continuous_id)
    have hMap : μ.map (B p) = ν := by
      unfold B softTopBlockReferencePaths μ ν
      exact Measure.pi_map_pi (fun j ↦ ((measurable_brownianBridgePath T _ _).const_smul σ).aemeasurable)
    let w : U →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun f ↦ softTopBlockWeightReal T H (p.2,f),
        (continuous_softTopBlockWeightReal m l T H).comp (continuous_const.prodMk continuous_id)⟩ 1
      (fun f z ↦ by
        change dist (softTopBlockWeightReal T H (p.2,f)) (softTopBlockWeightReal T H (p.2,z)) ≤ 1
        rw [Real.dist_eq,abs_le]
        exact ⟨by linarith [(hWeightRange p.2 f).1,(hWeightRange p.2 z).2],
          by linarith [(hWeightRange p.2 f).2,(hWeightRange p.2 z).1]⟩)
    have hw (f : U) : 0 < w f := (hWeightRange p.2 f).1
    let P : ProbabilityMeasure U := ⟨ν,inferInstance⟩
    have hTilt : brownianSoftBridgeTopBlockKernel (m := m) (l := l) T H σ p.1.1 p.1.2 p.2 =
        (probabilityTilt P w hw : Measure U) := by
      rw [brownianSoftBridgeTopBlockKernel,normalizedWeightedSectionKernel_apply _
        (measurable_brownianSoftBridgeTopBlockWeight T H)]
      change ν.withDensity (fun f ↦ (∫⁻ u, brownianSoftBridgeTopBlockWeight T H (p.2,u) ∂ν)⁻¹ *
        brownianSoftBridgeTopBlockWeight T H (p.2,f)) = _
      simp_rw [← ofReal_softTopBlockWeightReal]
      change ν.withDensity (fun f ↦ (∫⁻ u, ENNReal.ofReal (w u) ∂ν)⁻¹*ENNReal.ofReal (w f)) = _
      rw [probabilityTilt,← ofReal_integral_eq_lintegral_ofReal (w.integrable _)
        (Eventually.of_forall fun f ↦ (hw f).le)]
      exact withDensity_smul _ w.measurable.ennreal_ofReal
    rw [hTilt,integral_probabilityTilt]
    change (∫ f, w f*g f ∂ν)/(∫ f, w f ∂ν) = _
    have hCont : Continuous (fun f : U ↦ w f*g f) := w.continuous.mul g.continuous
    rw [← hMap,integral_map hBc.measurable.aemeasurable hCont.aestronglyMeasurable,
      integral_map hBc.measurable.aemeasurable w.continuous.aestronglyMeasurable]
    rfl
  simp_rw [hForm]
  have hIntegral (J : V × U → ℝ) (hJ : Continuous J) (M : ℝ) (hM : ∀ p, ‖J p‖ ≤ M) :
      Continuous (fun p : V ↦ ∫ f, J (p,f) ∂μ) := by
    rw [continuous_iff_seqContinuous]
    intro p z hp
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrable_const _)
    · exact fun n ↦ Eventually.of_forall fun f ↦ hM (p n,f)
    · exact Eventually.of_forall fun f ↦ (hJ.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hp
  apply Continuous.div (hIntegral _ (hW.mul (g.continuous.comp hB)) ‖g‖ ?_)
    (hIntegral _ hW 1 ?_) ?_
  · intro p
    change ‖W p.1 p.2 * g (B p.1 p.2)‖ ≤ ‖g‖
    rw [norm_mul,Real.norm_of_nonneg (hRange p.1 p.2).1.le]
    calc
      W p.1 p.2 * ‖g (B p.1 p.2)‖ ≤ 1 * ‖g (B p.1 p.2)‖ :=
        mul_le_mul_of_nonneg_right (hRange p.1 p.2).2 (norm_nonneg _)
      _ ≤ ‖g‖ := (one_mul _).trans_le (g.norm_coe_le_norm _)
  · exact fun p ↦ (Real.norm_of_nonneg (hRange p.1 p.2).1.le).trans_le (hRange p.1 p.2).2
  · intro p
    apply ne_of_gt
    have hInt : Integrable (W p) μ := (integrable_const (1:ℝ)).mono'
      (hW.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun f ↦ (Real.norm_of_nonneg (hRange p f).1.le).trans_le (hRange p f).2)
    refine (integral_pos_iff_support_of_nonneg (fun f ↦ (hRange p f).1.le) hInt).mpr ?_
    rw [show Function.support (W p) = univ from eq_univ_of_forall fun f ↦ (hRange p f).1.ne',measure_univ]
    exact zero_lt_one

/-- The compact soft window law is weakly continuous in its outside data. -/
theorem continuous_probability_brownianSoftTopBlockCompactKernel {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (r : X → BrownianBridgeEndpointPair ((m+1)+(l+1))) (hr : Continuous r) :
    let K := brownianSoftTopBlockCompactKernel m l σ hT H r hr.measurable
    letI := isMarkovKernel_brownianSoftTopBlockCompactKernel m l σ hT H hH r hr.measurable
    Continuous (fun p ↦ (K p).toProbabilityMeasure) := by
  intro K
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftTopBlockCompactKernel m l σ hT H hH r hr.measurable
  have hR : Continuous (brownianBridgeWindowRestrict (ι := Fin (m+1)) T) :=
    continuous_pi fun i ↦ (ContinuousMap.continuous_precomp
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(Iic T,ℝ≥0))).comp (continuous_apply i)
  have hE : Continuous (brownianBridgeWindowExtend (ι := Fin (l+1)) T) :=
    continuous_pi fun i ↦ (ContinuousMap.continuous_precomp
      (⟨fun t ↦ ⟨min t T,min_le_right _ _⟩,(continuous_id.min continuous_const).subtype_mk _⟩ :
        C(ℝ≥0,Iic T))).comp (continuous_apply i)
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  let G := g.compContinuous ⟨brownianBridgeWindowRestrict T,hR⟩
  have hCont := (continuous_integral_brownianSoftBridgeTopBlockKernel (m := m) (l := l)
    σ hT H hH G).comp ((hr.comp continuous_fst).prodMk (hE.comp continuous_snd))
  convert hCont using 1
  funext p
  change ∫ y, g y ∂brownianSoftTopBlockCompactKernel m l σ hT H r hr.measurable p = _
  rw [brownianSoftTopBlockCompactKernel_apply,
    integral_map (measurable_brownianBridgeWindowRestrict T).aemeasurable g.continuous.aestronglyMeasurable,
    brownianSoftTopBlockStateKernel_apply]
  rfl

end HalfSpaceKPZ
