module

public import HalfSpaceKPZ.Polymer.BrownianBridgeOrderedEndpointGrid
public import HalfSpaceKPZ.Probability.BrownianBridgeGrid
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # Ordered-endpoint comparison for continuous weighted scalar Brownian bridges -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The path weight from a continuous potential integrated over the bridge window. -/
@[expose] def bridgeCostWeight (T : ℝ≥0) (C : C(ℝ≥0 × ℝ,ℝ)) (f : C(ℝ≥0,ℝ)) : ℝ :=
  exp (-(∫ t in Icc (0:ℝ) (T:ℝ), C (t.toNNReal,f t.toNNReal)))

/-- A scalar bridge stays above a fixed height throughout its window. -/
@[expose] def bridgeAboveConstant (T : ℝ≥0) (K : ℝ) : Set C(ℝ≥0,ℝ) :=
  {f | ∀ t ≤ T, K ≤ f t}

theorem measurableSet_bridgeAboveConstant (T : ℝ≥0) (K : ℝ) :
    MeasurableSet (bridgeAboveConstant T K) := by
  have h : bridgeAboveConstant T K = ⋂ t : Iic T, {f : C(ℝ≥0,ℝ) | K ≤ f t.val} := by
    ext f
    simp [bridgeAboveConstant]
  rw [h]
  have c (t : Iic T) : IsClosed {f : C(ℝ≥0,ℝ) | K ≤ f t.val} :=
    isClosed_le continuous_const (continuous_eval_const t.val)
  exact (isClosed_iInter c).measurableSet

private def costProbe (T : ℝ≥0) (C : C(ℝ≥0 × ℝ,ℝ)) (n : ℕ) (v : Fin (n+1) → ℝ) (t : ℝ) :=
  C (t.toNNReal,v (bridgeLeftGridIndex T n t.toNNReal))

private def costProbeWeight (T : ℝ≥0) (C : C(ℝ≥0 × ℝ,ℝ)) (n : ℕ) (v : Fin (n+1) → ℝ) :=
  exp (-(∫ t in Icc (0:ℝ) (T:ℝ), costProbe T C n v t))

private theorem measurable_uncurry_costProbe (T : ℝ≥0) (C : C(ℝ≥0 × ℝ,ℝ)) (n : ℕ) :
    Measurable (Function.uncurry (costProbe T C n)) := by
  have mJ : Measurable (fun t : ℝ ↦ bridgeLeftGridIndex T n t.toNNReal) :=
    (measurable_bridgeLeftGridIndex T n).comp continuous_real_toNNReal.measurable
  have mEval : Measurable (fun z : (Fin (n+1) → ℝ) × Fin (n+1) ↦ z.1 z.2) :=
    measurable_from_prod_countable_left fun i ↦ measurable_pi_apply i
  exact C.continuous.measurable.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
    (mEval.comp (measurable_fst.prodMk (mJ.comp measurable_snd))))

private theorem measurable_costProbeWeight (T : ℝ≥0) (C : C(ℝ≥0 × ℝ,ℝ)) (n : ℕ) :
    Measurable (costProbeWeight T C n) :=
  (measurable_uncurry_costProbe T C n).stronglyMeasurable.integral_prod_right'.measurable.neg.exp

private theorem costProbeWeight_mem_Icc (T : ℝ≥0) (C : C(ℝ≥0 × ℝ,ℝ))
    (hC : ∀ z, 0 ≤ C z) (n : ℕ) (v : Fin (n+1) → ℝ) :
    costProbeWeight T C n v ∈ Icc 0 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hC _))⟩

private theorem costProbe_integrableOn (T : ℝ≥0) (C : C(ℝ≥0 × ℝ,ℝ))
    (n : ℕ) (v : Fin (n+1) → ℝ) : IntegrableOn (costProbe T C n v) (Icc (0:ℝ) (T:ℝ)) := by
  let D : Set (ℝ≥0 × ℝ) := Icc 0 T ×ˢ range v
  have hD : IsCompact D := isCompact_Icc.prod ((finite_range v).isCompact)
  obtain ⟨B,hB⟩ := (hD.image C.continuous.norm).bddAbove
  have m := (measurable_uncurry_costProbe T C n).comp (measurable_const.prodMk measurable_id :
    Measurable (fun t : ℝ ↦ (v,t)))
  apply Integrable.of_bound m.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with t ht
  let z := (t.toNNReal,v (bridgeLeftGridIndex T n t.toNNReal))
  have hz : z ∈ D := ⟨⟨zero_le,(Real.toNNReal_le_iff_le_coe).2 ht.2⟩,mem_range_self _⟩
  exact hB (mem_image_of_mem (fun z ↦ ‖C z‖) hz)

private theorem costProbeWeight_mul_le_sort {T : ℝ≥0} {C₀ C₁ : C(ℝ≥0 × ℝ,ℝ)}
    (hC : ∀ t x y, C₀ (t,min x y)+C₁ (t,max x y) ≤ C₀ (t,x)+C₁ (t,y))
    (n : ℕ) (v w : Fin (n+1) → ℝ) :
    costProbeWeight T C₀ n v * costProbeWeight T C₁ n w ≤
      costProbeWeight T C₀ n (v ⊓ w) * costProbeWeight T C₁ n (v ⊔ w) := by
  unfold costProbeWeight
  rw [← exp_add,← exp_add,← neg_add,← neg_add]
  apply exp_le_exp.mpr
  apply neg_le_neg
  rw [← integral_add (costProbe_integrableOn ..) (costProbe_integrableOn ..),
    ← integral_add (costProbe_integrableOn ..) (costProbe_integrableOn ..)]
  apply integral_mono ((costProbe_integrableOn ..).add (costProbe_integrableOn ..))
    ((costProbe_integrableOn ..).add (costProbe_integrableOn ..))
  intro t
  exact hC t.toNNReal _ _

private theorem tendsto_costProbeWeight {T : ℝ≥0} (hT : 0 < T) (C : C(ℝ≥0 × ℝ,ℝ))
    (f : C(ℝ≥0,ℝ)) :
    Tendsto (fun n ↦ costProbeWeight T C n (fun i ↦ f (bridgeLeftGrid T n i))) atTop
      (𝓝 (bridgeCostWeight T C f)) := by
  let ρ := (volume : Measure ℝ).restrict (Icc 0 (T:ℝ))
  let F (n : ℕ) (t : ℝ) := costProbe T C n (fun i ↦ f (bridgeLeftGrid T n i)) t
  let D : Set (ℝ≥0 × ℝ) := Icc 0 T ×ˢ (f '' Icc 0 T)
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_Icc.image f.continuous)
  obtain ⟨B,hB⟩ := (hD.image C.continuous.norm).bddAbove
  have mF (n : ℕ) : Measurable (F n) :=
    (measurable_uncurry_costProbe T C n).comp (measurable_const.prodMk measurable_id :
      Measurable (fun t : ℝ ↦ ((fun i ↦ f (bridgeLeftGrid T n i)),t)))
  have hDom (n : ℕ) : ∀ᵐ t ∂ρ, ‖F n t‖ ≤ B := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with t ht
    let z := (t.toNNReal,f (bridgeLeftGrid T n (bridgeLeftGridIndex T n t.toNNReal)))
    have hz : z ∈ D := ⟨⟨zero_le,(Real.toNNReal_le_iff_le_coe).2 ht.2⟩,
      mem_image_of_mem _ ⟨zero_le,(bridgeLeftGrid_lt hT n _).le⟩⟩
    exact hB (mem_image_of_mem (fun z ↦ ‖C z‖) hz)
  have hI : Tendsto (fun n ↦ ∫ t, F n t ∂ρ) atTop
      (𝓝 (∫ t, C (t.toNNReal,f t.toNNReal) ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (mF n).aestronglyMeasurable) (integrable_const _) hDom
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with t ht
    exact C.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
      (f.continuous.continuousAt.tendsto.comp (tendsto_bridgeLeftGrid_round hT
        ((Real.toNNReal_le_iff_le_coe).2 ht.2))))
  exact Real.continuous_exp.continuousAt.tendsto.comp hI.neg

private def gridSurvive (n : ℕ) (K : ℝ) : (Fin (n+1) → ℝ) → ℝ :=
  {v | ∀ i, K ≤ v i}.indicator (fun _ ↦ 1)

private theorem measurable_gridSurvive (n : ℕ) (K : ℝ) : Measurable (gridSurvive n K) := by
  apply measurable_const.indicator
  rw [show {v : Fin (n+1) → ℝ | ∀ i, K ≤ v i} =
    ⋂ i : Fin (n+1), {v | K ≤ v i} by ext; simp]
  exact .iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply _)

private theorem gridSurvive_mem_Icc (n : ℕ) (K : ℝ) (v : Fin (n+1) → ℝ) :
    gridSurvive n K v ∈ Icc 0 1 := by
  by_cases h : ∀ i, K ≤ v i <;> simp [gridSurvive,h]

private theorem monotone_gridSurvive (n : ℕ) (K : ℝ) : Monotone (gridSurvive n K) := by
  intro v w h
  by_cases hv : ∀ i, K ≤ v i
  · have hw : ∀ i, K ≤ w i := fun i ↦ (hv i).trans (h i)
    simp [gridSurvive,hv,hw]
  · simpa [gridSurvive,hv] using (gridSurvive_mem_Icc n K w).1

private theorem tendsto_gridSurvive {T : ℝ≥0} (hT : 0 < T) (K : ℝ) (f : C(ℝ≥0,ℝ)) :
    Tendsto (fun n ↦ gridSurvive n K (fun i ↦ f (bridgeLeftGrid T n i))) atTop
      (𝓝 ((bridgeAboveConstant T K).indicator (fun _ ↦ (1:ℝ)) f)) := by
  by_cases h : f ∈ bridgeAboveConstant T K
  · rw [indicator_of_mem h]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1)).congr
    intro n
    have hE : (fun i ↦ f (bridgeLeftGrid T n i)) ∈ {v : Fin (n+1) → ℝ | ∀ i, K ≤ v i} :=
      fun i ↦ h _ (bridgeLeftGrid_lt hT n i).le
    simp only [gridSurvive,indicator_of_mem hE]
  · rw [indicator_of_notMem h]
    change ¬ ∀ s ≤ T, K ≤ f s at h
    push Not at h
    obtain ⟨s,hs,hK⟩ := h
    have hLim := f.continuous.continuousAt.tendsto.comp (tendsto_bridgeLeftGrid_round hT hs)
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [hLim.eventually_lt_const hK] with n hn
    exact (indicator_of_notMem (show (fun i ↦ f (bridgeLeftGrid T n i)) ∉
      {v : Fin (n+1) → ℝ | ∀ i, K ≤ v i} from fun h' ↦ hn.not_ge (h' _)) _).symm

private theorem tendsto_integral_unitInterval {g : ℕ → C(ℝ≥0,ℝ) → ℝ} {f : C(ℝ≥0,ℝ) → ℝ}
    (mg : ∀ n, Measurable (g n)) (hg : ∀ n p, g n p ∈ Icc 0 1)
    (hl : ∀ᵐ p ∂brownianPathLaw, Tendsto (fun n ↦ g n p) atTop (𝓝 (f p))) :
    Tendsto (fun n ↦ ∫ p, g n p ∂brownianPathLaw) atTop (𝓝 (∫ p, f p ∂brownianPathLaw)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ (mg n).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun p ↦
      (Real.norm_of_nonneg (hg n p).1).trans_le (hg n p).2) hl

/-- Exact path comparison with ordered endpoints and continuous ordered
potentials. This cross-multiplied form retains both normalizing constants. -/
theorem integral_orderedEndpoints_bridgeCostWeight_survival_compare
    {T : ℝ≥0} (hT : 0 < T) {a A b B : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (C₀ C₁ : C(ℝ≥0 × ℝ,ℝ)) (hC₀ : ∀ z, 0 ≤ C₀ z) (hC₁ : ∀ z, 0 ≤ C₁ z)
    (hC : ∀ t x y, C₀ (t,min x y)+C₁ (t,max x y) ≤ C₀ (t,x)+C₁ (t,y))
    (K : ℝ) :
    let U₀ (p : C(ℝ≥0,ℝ)) := bridgeCostWeight T C₀ (brownianBridgePath T a b p)
    let U₁ (p : C(ℝ≥0,ℝ)) := bridgeCostWeight T C₁ (brownianBridgePath T A B p)
    let S₀ := (brownianBridgePath T a b) ⁻¹' bridgeAboveConstant T K
    let S₁ := (brownianBridgePath T A B) ⁻¹' bridgeAboveConstant T K
    (∫ p in S₀, U₀ p ∂brownianPathLaw)*(∫ p, U₁ p ∂brownianPathLaw) ≤
      (∫ p, U₀ p ∂brownianPathLaw)*(∫ p in S₁, U₁ p ∂brownianPathLaw) := by
  intro U₀ U₁ S₀ S₁
  let τ (n : ℕ) (i : Fin n) := bridgeLeftGrid T n i.succ
  have hτ (n : ℕ) : StrictMono (τ n) := by
    intro i j hij
    have hIJ : (i.succ.val:ℝ) < (j.succ.val:ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
    have hTr : (0:ℝ) < T := hT
    change (τ n i:ℝ) < (τ n j:ℝ)
    simp only [τ,bridgeLeftGrid,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hIJ hTr) (by positivity)
  have hBetween (n : ℕ) (i : Fin n) : τ n i ∈ Ioo 0 T := by
    refine ⟨?_,bridgeLeftGrid_lt hT n _⟩
    change 0 < bridgeLeftGrid T n i.succ
    unfold bridgeLeftGrid
    have hi : 0 < i.succ.val := Nat.succ_pos _
    have hc : 0 < (i.succ.val:ℝ≥0) := by exact_mod_cast hi
    exact div_pos (mul_pos hT hc) (by positivity)
  let P (x y : ℝ) (n : ℕ) (p : C(ℝ≥0,ℝ)) : Fin n → ℝ := fun j ↦ brownianBridgePath T x y p (τ n j)
  let W (C : C(ℝ≥0 × ℝ,ℝ)) (x : ℝ) (n : ℕ) (u : Fin n → ℝ) :=
    costProbeWeight T C n (Fin.cons x u)
  let S (x : ℝ) (n : ℕ) (u : Fin n → ℝ) := gridSurvive n K (Fin.cons x u)
  have mCons (x : ℝ) (n : ℕ) : Measurable (fun u : Fin n → ℝ ↦ (Fin.cons x u : Fin (n+1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.cons_zero] using measurable_const
    · simpa only [Fin.cons_succ] using measurable_pi_apply j
  have mW (C : C(ℝ≥0 × ℝ,ℝ)) (x : ℝ) (n : ℕ) : Measurable (W C x n) :=
    (measurable_costProbeWeight T C n).comp (mCons x n)
  have mS (x : ℝ) (n : ℕ) : Measurable (S x n) :=
    (measurable_gridSurvive n K).comp (mCons x n)
  have mP (x y : ℝ) (n : ℕ) : Measurable (P x y n) :=
    Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).comp (measurable_brownianBridgePath _ _ _)
  have hInf (n : ℕ) (u v : Fin n → ℝ) : (Fin.cons a (u ⊓ v) : Fin (n+1) → ℝ) = Fin.cons a u ⊓ Fin.cons A v := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Pi.inf_apply,Fin.cons_zero,inf_eq_left.mpr ha]
    · simp only [Pi.inf_apply,Fin.cons_succ]
  have hSup (n : ℕ) (u v : Fin n → ℝ) : (Fin.cons A (u ⊔ v) : Fin (n+1) → ℝ) = Fin.cons a u ⊔ Fin.cons A v := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Pi.sup_apply,Fin.cons_zero,sup_eq_right.mpr ha]
    · simp only [Pi.sup_apply,Fin.cons_succ]
  have hGrid (n : ℕ) :=
    integral_orderedEndpoints_weightedBridgeGrid_compare hT (τ n) (hτ n) (hBetween n) ha hb
      (W C₀ a n) (W C₁ A n) (S a n) (S A n) (mW C₀ a n) (mW C₁ A n) (mS a n) (mS A n)
      (fun _ ↦ costProbeWeight_mem_Icc T C₀ hC₀ _ _) (fun _ ↦ costProbeWeight_mem_Icc T C₁ hC₁ _ _)
      (fun _ ↦ gridSurvive_mem_Icc n K _) (fun _ ↦ gridSurvive_mem_Icc n K _)
      (fun u v ↦ by unfold W; rw [hInf,hSup]; exact costProbeWeight_mul_le_sort hC n _ _)
      (fun u v ↦ by unfold S; rw [hSup]; exact monotone_gridSurvive n K le_sup_left)
  have hCons (x y : ℝ) : ∀ᵐ p ∂brownianPathLaw, ∀ n,
      Fin.cons x (P x y n p) = (fun i ↦ brownianBridgePath T x y p (bridgeLeftGrid T n i)) := by
    filter_upwards [isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p hp
    intro n
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero,bridgeLeftGrid_zero]
      simp [brownianBridgePath,bridge,centeredBridge,hp]
    · rfl
  have hW (C : C(ℝ≥0 × ℝ,ℝ)) (x y : ℝ) : ∀ᵐ p ∂brownianPathLaw,
      Tendsto (fun n ↦ W C x n (P x y n p)) atTop (𝓝 (bridgeCostWeight T C (brownianBridgePath T x y p))) := by
    filter_upwards [hCons x y] with p hp
    have h := tendsto_costProbeWeight hT C (brownianBridgePath T x y p)
    simpa only [W,hp] using h
  have hS (x y : ℝ) : ∀ᵐ p ∂brownianPathLaw,
      Tendsto (fun n ↦ S x n (P x y n p)) atTop
        (𝓝 ((bridgeAboveConstant T K).indicator (fun _ ↦ (1:ℝ)) (brownianBridgePath T x y p))) := by
    filter_upwards [hCons x y] with p hp
    have h := tendsto_gridSurvive hT K (brownianBridgePath T x y p)
    simpa only [S,hp] using h
  have hI (C : C(ℝ≥0 × ℝ,ℝ)) (hC : ∀ z, 0 ≤ C z) (x y : ℝ) :=
    tendsto_integral_unitInterval (fun n ↦ (mW C x n).comp (mP x y n))
      (fun _ _ ↦ costProbeWeight_mem_Icc T C hC _ _) (hW C x y)
  have hSI (C : C(ℝ≥0 × ℝ,ℝ)) (hC : ∀ z, 0 ≤ C z) (x y : ℝ) :
      Tendsto (fun n ↦ ∫ p, W C x n (P x y n p)*S x n (P x y n p) ∂brownianPathLaw) atTop
        (𝓝 (∫ p in (brownianBridgePath T x y) ⁻¹' bridgeAboveConstant T K,
          bridgeCostWeight T C (brownianBridgePath T x y p) ∂brownianPathLaw)) := by
    let D := (brownianBridgePath T x y) ⁻¹' bridgeAboveConstant T K
    let F (p : C(ℝ≥0,ℝ)) := bridgeCostWeight T C (brownianBridgePath T x y p)
    have mD : MeasurableSet D := measurable_brownianBridgePath _ _ _ (measurableSet_bridgeAboveConstant _ _)
    rw [← integral_indicator mD]
    apply tendsto_integral_unitInterval (fun n ↦ ((mW C x n).comp (mP x y n)).mul ((mS x n).comp (mP x y n)))
    · intro n p
      have hU := costProbeWeight_mem_Icc T C hC n (Fin.cons x (P x y n p))
      have hV := gridSurvive_mem_Icc n K (Fin.cons x (P x y n p))
      exact ⟨mul_nonneg hU.1 hV.1,(mul_le_of_le_one_right hU.1 hV.2).trans hU.2⟩
    · filter_upwards [hW C x y,hS x y] with p hp h'p
      have hEq : D.indicator F p = F p*(bridgeAboveConstant T K).indicator (fun _ ↦ (1:ℝ))
          (brownianBridgePath T x y p) := by
        by_cases h : p ∈ D
        · rw [indicator_of_mem h,indicator_of_mem (show brownianBridgePath T x y p ∈ bridgeAboveConstant T K from h),mul_one]
        · rw [indicator_of_notMem h,indicator_of_notMem (show brownianBridgePath T x y p ∉ bridgeAboveConstant T K from h),mul_zero]
      rw [hEq]
      exact hp.mul h'p
  exact le_of_tendsto_of_tendsto' ((hSI C₀ hC₀ a b).mul (hI C₁ hC₁ A B))
    ((hI C₀ hC₀ a b).mul (hSI C₁ hC₁ A B)) hGrid

end HalfSpaceKPZ.Polymer
