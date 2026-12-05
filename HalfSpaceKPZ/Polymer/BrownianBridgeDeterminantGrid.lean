module

public import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeGrid
public import Mathlib.Probability.ConditionalProbability

/-! # Exact killed and conditioned bridge grid densities -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {k n : ℕ}

/-- Include both endpoints in an interior observation vector. -/
@[expose] def augmentBridgeGrid {E : Type*} (x y : E) (z : Fin k → E) : Fin (k+2) → E :=
  Fin.cons x (Fin.snoc z y)

theorem augmentBridgeGrid_zero {E : Type*} (x y : E) (z : Fin k → E) :
    augmentBridgeGrid x y z 0 = x := rfl

theorem augmentBridgeGrid_last {E : Type*} (x y : E) (z : Fin k → E) :
    augmentBridgeGrid x y z (Fin.last (k+1)) = y := by
  simp [augmentBridgeGrid,← Fin.succ_last]

theorem augmentBridgeGrid_interior {E : Type*} (x y : E) (z : Fin k → E) (i : Fin k) :
    augmentBridgeGrid x y z i.castSucc.succ = z i := by simp [augmentBridgeGrid]

theorem strictMono_augmentBridgeGrid {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0)
    (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) : StrictMono (augmentBridgeGrid 0 T τ) := by
  rw [augmentBridgeGrid,Fin.strictMono_cons]
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa only [Fin.snoc_last] using hT
    · simpa only [Fin.snoc_castSucc] using (hBetween i).1
  · intro i j hij
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
    · intro hi
      refine Fin.lastCases ?_ (fun i' _ ↦ ?_) i hi
      · exact fun hn ↦ (lt_irrefl _ hn).elim
      · simpa only [Fin.snoc_castSucc,Fin.snoc_last] using (hBetween i').2
    · intro hi
      refine Fin.lastCases ?_ (fun i' hi' ↦ ?_) i hi
      · exact fun hn ↦ (not_lt_of_ge (Fin.le_last _) hn).elim
      · simpa only [Fin.snoc_castSucc] using hτ ((Fin.castSucc_lt_castSucc_iff).mp hi')

private theorem exists_augmentBridgeGrid_interval {E : Type*} [LinearOrder E]
    {τ : Fin (k+2) → E} {t : E} (h₀ : τ 0 ≤ t) (hT : t ≤ τ (Fin.last (k+1))) :
    ∃ j : Fin (k+1), τ j.castSucc ≤ t ∧ t ≤ τ j.succ := by
  induction k with
  | zero => exact ⟨0,h₀,hT⟩
  | succ k ih =>
    by_cases ht : t ≤ τ (Fin.last (k+1)).castSucc
    · obtain ⟨j,hj⟩ := ih (τ := τ ∘ Fin.castSucc) h₀ ht
      exact ⟨j.castSucc,hj.1,hj.2⟩
    · exact ⟨Fin.last (k+1),le_of_not_ge ht,hT⟩

private theorem volume_withDensity_pi_realVector {ι E : Type*} [Fintype ι]
    [MeasureSpace E] [SigmaFinite (volume : Measure E)] (f : ι → E → ℝ)
    (hf : ∀ i, Integrable (f i)) (h₀ : ∀ i x, 0 ≤ f i x) :
    (Measure.pi fun i ↦ (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (f i x))) =
      volume.withDensity (fun x : ι → E ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  classical
  have hfin (i : ι) : IsFiniteMeasure ((volume : Measure E).withDensity
      (fun x ↦ ENNReal.ofReal (f i x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf i) (ae_of_all _ (h₀ i))]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.pi (Set.to_countable univ) fun i _ ↦ hS i),
    volume_pi, Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod_dep fun i ↦ (hf i).integrableOn)
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ h₀ i (x i)),
    integral_fintype_prod_eq_prod]
  simp_rw [withDensity_apply _ (hS _)]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ ↦
      ofReal_integral_eq_lintegral_ofReal (hf i).integrableOn (ae_of_all _ (h₀ i))
  · exact fun i _ ↦ integral_nonneg (h₀ i)

theorem map_weighted_insert_recover {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {insert : A → B} {recover : B → A} (mI : Measurable insert) (mR : Measurable recover)
    (hR : ∀ a, recover (insert a) = a) {w : B → ℝ≥0∞} (mw : Measurable w) :
    ((μ.map insert).withDensity w).map recover = μ.withDensity (w ∘ insert) := by
  ext S mS
  rw [Measure.map_apply mR mS,withDensity_apply _ (mR mS),withDensity_apply _ mS,
    ← lintegral_indicator (mR mS),← lintegral_indicator mS,
    lintegral_map (mw.indicator (mR mS)) mI]
  apply lintegral_congr
  intro a
  have him : insert a ∈ recover ⁻¹' S ↔ a ∈ S := by change recover (insert a) ∈ S ↔ _; rw [hR]
  by_cases ha : a ∈ S
  · rw [indicator_of_mem (him.mpr ha),indicator_of_mem ha]
    rfl
  · rw [indicator_of_notMem (fun h ↦ ha (him.mp h)),indicator_of_notMem ha]

@[expose] def bridgeGridProductDensity (T : ℝ≥0) (τ : Fin k → ℝ≥0) (x y : Fin n → ℝ)
    (z : Fin n → Fin k → ℝ) : ℝ :=
  let t := augmentBridgeGrid 0 T τ
  let q (j : Fin (k+2)) (i : Fin n) := augmentBridgeGrid (x i) (y i) (z i) j
  (∏ j : Fin (k+1), independentHeatDensity (t j.succ-t j.castSucc) (q j.castSucc) (q j.succ)) /
    independentHeatDensity T x y

private theorem bridgePositionDensity_eq_gridProduct {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0)
    (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : ℝ) (z : Fin k → ℝ) :
    let t := augmentBridgeGrid 0 T τ
    let q := augmentBridgeGrid x y z
    bridgePositionDensity fullChainKernel (x,0) (y,T) (fun i ↦ τ i) z =
      ∏ j : Fin (k+1), heatKernel (t j.succ-t j.castSucc) (q j.succ-q j.castSucc) := by
  let t := augmentBridgeGrid 0 T τ
  let q := augmentBridgeGrid x y z
  have ht : StrictMono t := strictMono_augmentBridgeGrid hT τ hτ hBetween
  rw [bridgePositionDensity,kernelChain_full_eq_product _ _ (by exact_mod_cast hT) _
    (fun _ _ h ↦ by exact_mod_cast hτ h) (fun i ↦ ⟨by exact_mod_cast (hBetween i).1,by exact_mod_cast (hBetween i).2⟩)]
  have he (j : Fin (k+2)) : (Fin.cons (α := fun _ ↦ SpaceTime) (x,0) (Fin.snoc (α := fun _ ↦ SpaceTime) (fun i ↦ (z i,τ i)) (y,T)) j) =
      (q j,(t j:ℝ)) := by
    refine Fin.cases rfl (fun j ↦ ?_) j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp [q,t,augmentBridgeGrid]
    · simp [q,t,augmentBridgeGrid]
  simp only [he,fullChainKernel]
  apply Finset.prod_congr rfl
  intro j _
  rw [← NNReal.coe_sub (ht Fin.castSucc_lt_succ).le,Real.toNNReal_coe]

/-- The free pinned family on the interior grid has the product heat-chain density. -/
theorem map_brownianBridgeFamily_interiorGrid_eq_withDensity {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0)
    (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ brownianPathLaw).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i j ↦ brownianBridgePath T (x i) (y i) (p i) (τ j)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (bridgeGridProductDensity T τ x y z)) := by
  let D (i : Fin n) (z : Fin k → ℝ) := bridgePositionDensity fullChainKernel (x i,0) (y i,T)
    (fun j ↦ τ j) z / heatKernel T (y i-x i)
  let P (i : Fin n) (p : C(ℝ≥0,ℝ)) := fun j ↦ brownianBridgePath T (x i) (y i) p (τ j)
  have mP (i : Fin n) : Measurable (P i) := Measurable.of_eval fun j ↦ (ContinuousMap.measurable_eval _).comp
    (measurable_brownianBridgePath _ _ _)
  have hP (i : Fin n) : IsProbabilityMeasure (brownianPathLaw.map (P i)) :=
    (Measure.isProbabilityMeasure_map_iff (mP i).aemeasurable).2 inferInstance
  have hD (i : Fin n) : brownianPathLaw.map (P i) = volume.withDensity (fun z ↦ ENNReal.ofReal (D i z)) := by
    simpa [D,P,bridgeSkeletonLaw,fullChainKernel] using map_brownianBridge_positions T hT (x i) (y i) τ hτ hBetween
  have hDN (i : Fin n) (z : Fin k → ℝ) : 0 ≤ D i z := by
    dsimp only [D]
    rw [bridgePositionDensity_eq_gridProduct hT τ hτ hBetween]
    exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
  have mhD (i : Fin n) : Measurable (D i) := by
    dsimp only [D]
    simp_rw [bridgePositionDensity_eq_gridProduct hT τ hτ hBetween,heatKernel_apply]
    unfold augmentBridgeGrid
    fun_prop
  have iD (i : Fin n) : Integrable (D i) := by
    refine ⟨(mhD i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hDN i)),← Measure.restrict_univ (μ := volume),
      ← withDensity_apply _ MeasurableSet.univ,← hD]
    exact measure_lt_top _ _
  change (Measure.pi fun _ : Fin n ↦ brownianPathLaw).map (fun p i ↦ P i (p i)) = _
  rw [Measure.pi_map_pi (fun i ↦ (mP i).aemeasurable)]
  simp_rw [hD]
  rw [volume_withDensity_pi_realVector D iD hDN]
  congr 1
  funext z
  simp only [D,bridgePositionDensity_eq_gridProduct hT τ hτ hBetween,bridgeGridProductDensity,
    independentHeatDensity, Finset.prod_div_distrib]
  rw [Finset.prod_comm]


private theorem measurable_joint_brownianBridgeChamberSurvivalProbability {T : ℝ≥0} (hT : 0 < T) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ brownianBridgeChamberSurvivalProbability T q.1 q.2) := by
  let E (w : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → C(ℝ≥0,ℝ))) (i : Fin n) :=
    brownianBridgePath T (w.1.1 i) (w.1.2 i) (w.2 i)
  have mE : Measurable E := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have mX : Measurable (fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → C(ℝ≥0,ℝ)) ↦ w.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have mY : Measurable (fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → C(ℝ≥0,ℝ)) ↦ w.1.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have mP (s : ℝ≥0) : Measurable (fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → C(ℝ≥0,ℝ)) ↦ w.2 i s) :=
      (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply i).comp measurable_snd)
    change Measurable (fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → C(ℝ≥0,ℝ)) ↦ brownianBridgePath T (w.1.1 i) (w.1.2 i) (w.2 i) t)
    simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge]
    exact ((mP t).sub ((mP T).const_mul _)).add (mX.add ((mY.sub mX).const_mul _))
  let S := E ⁻¹' brownianChamberSurvival 0 T
  have mS : MeasurableSet S := (measurableSet_brownianChamberSurvival 0 hT).preimage mE
  have hS (q : (Fin n → ℝ) × (Fin n → ℝ)) : (Prod.mk q) ⁻¹' S = brownianBridgeChamberSurvival T q.1 q.2 := by
    ext p
    simp only [S,E,mem_preimage,brownianChamberSurvival,Pi.zero_apply,zero_add,
      brownianBridgeChamberSurvival,mem_ofPred_eq]
  have h := measurable_measure_prodMk_left (ν := Measure.pi fun _ : Fin n ↦ brownianPathLaw) mS
  simpa only [hS,brownianBridgeChamberSurvivalProbability,Measure.real] using h.ennreal_toReal

private theorem bridgeSurvivalProbability_zero_of_bad_end {T : ℝ≥0} (hT : 0 < T) (x y : Fin n → ℝ)
    (hy : ¬ StrictMono y) : brownianBridgeChamberSurvivalProbability T x y = 0 := by
  have he : brownianBridgeChamberSurvival T x y = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ hy (by
    have hEnd (i : Fin n) : brownianBridgePath T (x i) (y i) (p i) T = y i :=
      bridge_at_duration hT.ne' (x i) (y i) (p i)
    simpa only [hEnd] using (hp T le_rfl))
  simp [brownianBridgeChamberSurvivalProbability,he]

/-- A grid of interior positions that stays in the strict chamber on each observation. -/
@[expose] def orderedPinGrid (n k : ℕ) : Set (Fin n → Fin k → ℝ) :=
  {z | ∀ j, StrictMono (fun i ↦ z i j)}

/-- Product of killed heat transition densities along the augmented grid. -/
@[expose] def brownianBridgeDeterminantGridProduct (T : ℝ≥0) (τ : Fin k → ℝ≥0) (x y : Fin n → ℝ)
    (z : Fin n → Fin k → ℝ) : ℝ :=
  let t := augmentBridgeGrid 0 T τ
  let q (j : Fin (k+2)) (i : Fin n) := augmentBridgeGrid (x i) (y i) (z i) j
  ∏ j : Fin (k+1), brownianDeterminantTransition (t j.succ-t j.castSucc) (q j.castSucc) (q j.succ)

set_option maxHeartbeats 1600000 in
/-- Killed bridge FDD with pinned endpoints, before normalizing by the bridge survival probability. -/
theorem map_brownianBridgeFamily_interiorGrid_restrict_survival_eq_determinant
    {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    ((Measure.pi fun _ : Fin n ↦ brownianPathLaw).restrict (brownianBridgeChamberSurvival T x y)).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i j ↦ brownianBridgePath T (x i) (y i) (p i) (τ j)) =
      volume.withDensity ((orderedPinGrid n k).indicator (fun z ↦ ENNReal.ofReal
        (brownianBridgeDeterminantGridProduct T τ x y z / independentHeatDensity T x y))) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let t := augmentBridgeGrid 0 T τ
  let Tfull (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) (j : Fin (k+2)) := brownianBridgePath T (x i) (y i) (p i) (t j)
  let Tmid (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) (j : Fin k) := brownianBridgePath T (x i) (y i) (p i) (τ j)
  let I (z : Fin n → Fin k → ℝ) (i : Fin n) := augmentBridgeGrid (x i) (y i) (z i)
  let R (z : Fin n → Fin (k+2) → ℝ) (i : Fin n) (j : Fin k) := z i j.castSucc.succ
  let A := brownianBridgeChamberSurvival T x y
  have ht : StrictMono t := strictMono_augmentBridgeGrid hT τ hτ hBetween
  have hLast : t (Fin.last (k+1)) = T := augmentBridgeGrid_last _ _ _
  have hCover (s : ℝ≥0) (hs : s ≤ T) : ∃ j : Fin (k+1), t j.castSucc ≤ s ∧ s ≤ t j.succ :=
    exists_augmentBridgeGrid_interval (τ := t) (show t 0 ≤ s from zero_le) (hLast ▸ hs)
  let w (z : Fin n → Fin (k+2) → ℝ) := ∏ j : Fin (k+1), ENNReal.ofReal
    (brownianBridgeChamberSurvivalProbability (t j.succ-t j.castSucc)
      (fun i ↦ z i j.castSucc) (fun i ↦ z i j.succ))
  have mw : Measurable w := by
    unfold w
    apply Finset.measurable_prod
    intro j _
    have mL : Measurable (fun z : Fin n → Fin (k+2) → ℝ ↦ fun i ↦ z i j.castSucc) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply j.castSucc).comp (measurable_pi_apply i)
    have mU : Measurable (fun z : Fin n → Fin (k+2) → ℝ ↦ fun i ↦ z i j.succ) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply j.succ).comp (measurable_pi_apply i)
    exact ((measurable_joint_brownianBridgeChamberSurvivalProbability
      (tsub_pos_of_lt (ht Fin.castSucc_lt_succ))).comp (mL.prodMk mU)).ennreal_ofReal
  have mFull : Measurable Tfull := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply _))
  have mMid : Measurable Tmid := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply _))
  have mR : Measurable R := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have mI : Measurable I := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact measurable_const
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa only [I,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last] using measurable_const (a := y i)
      · simp only [I,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_castSucc]
        change Measurable ((fun v : Fin k → ℝ ↦ v j) ∘ (fun z : Fin n → Fin k → ℝ ↦ z i))
        exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hR (z : Fin n → Fin k → ℝ) : R (I z) = z := by
    funext i j
    exact augmentBridgeGrid_interior _ _ _ _
  have hRec : R ∘ Tfull = Tmid := by
    funext p i j
    simp [R,Tfull,Tmid,t,augmentBridgeGrid_interior]
  have hOrigin : ∀ᵐ p ∂μ, ∀ i, p i 0 = 0 := by
    classical
    apply ae_all_iff.mpr
    intro i
    have h := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have hm : μ.map (fun p ↦ p i) = brownianPathLaw := by rw [Measure.pi_map_eval]; simp
    rw [← hm] at h
    exact (Measure.tendsto_ae_map (measurable_pi_apply i).aemeasurable).eventually h
  have hI : Tfull =ᵐ[μ] I ∘ Tmid := by
    filter_upwards [hOrigin] with p hp
    funext i j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [Tfull,I,t,augmentBridgeGrid,brownianBridgePath,bridge,centeredBridge,hp i]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · have hEnd : brownianBridgePath T (x i) (y i) (p i) T = y i :=
          bridge_at_duration hT.ne' _ _ _
        simpa only [Tfull,I,t,Function.comp_apply,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last] using hEnd
      · simp only [Tfull,I,Tmid,t,Function.comp_apply,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_castSucc]
  have hWeight : (μ.restrict A).map Tfull = (μ.map Tfull).withDensity w :=
    map_brownianBridgeGrid_restrict_survival_eq_weighted t ht hLast hCover x y
  have hFree : μ.map Tmid = volume.withDensity (fun z ↦ ENNReal.ofReal (bridgeGridProductDensity T τ x y z)) :=
    map_brownianBridgeFamily_interiorGrid_eq_withDensity hT τ hτ hBetween x y
  change (μ.restrict A).map Tmid = _
  rw [← hRec,← Measure.map_map mR mFull,hWeight,Measure.map_congr hI,← Measure.map_map mI mMid,
    map_weighted_insert_recover _ mI mR hR mw,hFree]
  have mF : Measurable (fun z ↦ ENNReal.ofReal (bridgeGridProductDensity T τ x y z)) := by
    unfold bridgeGridProductDensity independentHeatDensity augmentBridgeGrid
    simp_rw [heatKernel_apply]
    fun_prop
  rw [← withDensity_mul _ mF (mw.comp mI)]
  congr 1
  funext z
  by_cases hz : z ∈ orderedPinGrid n k
  · rw [indicator_of_mem hz]
    let q (j : Fin (k+2)) (i : Fin n) := I z i j
    have hq (j : Fin (k+2)) : StrictMono (q j) := by
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa only [q,I,augmentBridgeGrid_zero] using hx
      · refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simpa only [q,I,Fin.succ_last,augmentBridgeGrid_last] using hy
        · simpa only [q,I,augmentBridgeGrid_interior] using hz j
    have hR (j : Fin (k+1)) := brownianBridgeChamberSurvivalProbability_eq_det_div
      (q j.castSucc) (q j.succ) (hq j.castSucc) (hq j.succ) (tsub_pos_of_lt (ht (Fin.castSucc_lt_succ (i := j))))
    have hP (j : Fin (k+1)) : 0 < independentHeatDensity (t j.succ-t j.castSucc) (q j.castSucc) (q j.succ) :=
      Finset.prod_pos fun _ _ ↦ heatKernel_pos (tsub_pos_of_lt (ht (Fin.castSucc_lt_succ (i := j)))).ne' _
    have hN (j : Fin (k+1)) : 0 ≤ brownianBridgeChamberSurvivalProbability (t j.succ-t j.castSucc)
        (q j.castSucc) (q j.succ) := ENNReal.toReal_nonneg
    have h0 : 0 < independentHeatDensity T x y := Finset.prod_pos fun _ _ ↦ heatKernel_pos hT.ne' _
    have eD : bridgeGridProductDensity T τ x y z =
        (∏ j : Fin (k+1), independentHeatDensity (t j.succ-t j.castSucc) (q j.castSucc) (q j.succ)) /
          independentHeatDensity T x y := rfl
    have eW : w (I z) = (∏ j : Fin (k+1), ENNReal.ofReal (brownianBridgeChamberSurvivalProbability
        (t j.succ-t j.castSucc) (q j.castSucc) (q j.succ))) := rfl
    have eK : brownianBridgeDeterminantGridProduct T τ x y z =
        (∏ j : Fin (k+1), brownianDeterminantTransition (t j.succ-t j.castSucc) (q j.castSucc) (q j.succ)) := rfl
    simp only [Pi.mul_apply,Function.comp_apply,eD,eW,eK]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hN j),← ENNReal.ofReal_mul
      (div_nonneg (Finset.prod_nonneg fun j _ ↦ (hP j).le) h0.le)]
    congr 1
    rw [div_mul_eq_mul_div,← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hR,← mul_div_assoc,mul_div_cancel_left₀ _ (hP j).ne']
  · rw [indicator_of_notMem hz]
    obtain ⟨j,hj⟩ := not_forall.mp hz
    have hbad : ¬ StrictMono (fun i ↦ I z i j.castSucc.succ) := by
      simpa only [I,augmentBridgeGrid_interior] using hj
    have he := bridgeSurvivalProbability_zero_of_bad_end
      (tsub_pos_of_lt (ht (Fin.castSucc_lt_succ (i := j.castSucc))))
      (fun i ↦ I z i j.castSucc.castSucc) (fun i ↦ I z i j.castSucc.succ) hbad
    have hw : w (I z) = 0 := Finset.prod_eq_zero (Finset.mem_univ j.castSucc) (by rw [he,ENNReal.ofReal_zero])
    change ENNReal.ofReal (bridgeGridProductDensity T τ x y z)*w (I z) = 0
    rw [hw,mul_zero]


/-- Conditioned independent Brownian bridge grid density, with the single
endpoint determinant as normalizing constant. -/
theorem map_brownianBridgeFamily_interiorGrid_cond_survival_eq_determinant
    {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hPos : 0 < brownianBridgeChamberSurvivalProbability T x y) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ brownianPathLaw)
      (brownianBridgeChamberSurvival T x y)).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i j ↦ brownianBridgePath T (x i) (y i) (p i) (τ j)) =
      volume.withDensity ((orderedPinGrid n k).indicator (fun z ↦ ENNReal.ofReal
        (brownianBridgeDeterminantGridProduct T τ x y z / brownianDeterminantTransition T x y))) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let A := brownianBridgeChamberSurvival T x y
  let P := brownianBridgeChamberSurvivalProbability T x y
  let D (z : Fin n → Fin k → ℝ) := brownianBridgeDeterminantGridProduct T τ x y z
  let G := orderedPinGrid n k
  let E (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) (j : Fin k) := brownianBridgePath T (x i) (y i) (p i) (τ j)
  have mE : Measurable E := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply _))
  have mG : MeasurableSet G := by
    have hSet : G = ⋂ j : Fin k, ⋂ a : {ij : Fin n × Fin n // ij.1 < ij.2},
        {z' | z' a.val.1 j < z' a.val.2 j} := by
      ext z'
      simp only [G,orderedPinGrid,mem_ofPred_eq,mem_iInter,Subtype.forall]
      exact forall_congr' fun j ↦ ⟨fun h a ha ↦ h ha,fun h i l hil ↦ h (i,l) hil⟩
    change MeasurableSet G
    rw [hSet]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun a ↦ measurableSet_lt
      ((measurable_pi_apply j).comp (measurable_pi_apply a.val.1))
      ((measurable_pi_apply j).comp (measurable_pi_apply a.val.2))
  have mD : Measurable (fun z ↦ ENNReal.ofReal (D z / independentHeatDensity T x y)) := by
    unfold D brownianBridgeDeterminantGridProduct brownianDeterminantTransition augmentBridgeGrid
    simp_rw [heatKernel_apply]
    fun_prop
  have hP : ENNReal.ofReal P = μ A := ofReal_measureReal
  have hPdet : P = brownianDeterminantTransition T x y / independentHeatDensity T x y :=
    brownianBridgeChamberSurvivalProbability_eq_det_div x y hx hy hT
  have hHP : 0 < independentHeatDensity T x y := Finset.prod_pos fun _ _ ↦ heatKernel_pos hT.ne' _
  have hDet : brownianDeterminantTransition T x y = independentHeatDensity T x y*P := by
    rw [hPdet,← mul_div_assoc,mul_div_cancel_left₀ _ hHP.ne']
  change ((μ A)⁻¹ • μ.restrict A).map E = volume.withDensity (G.indicator (fun z ↦ ENNReal.ofReal (D z / _)))
  rw [Measure.map_smul _ mE.aemeasurable,
    show (μ.restrict A).map E = volume.withDensity (G.indicator (fun z ↦ ENNReal.ofReal (D z / _))) from
      map_brownianBridgeFamily_interiorGrid_restrict_survival_eq_determinant hT τ hτ hBetween x y hx hy,
    ← withDensity_smul _ (mD.indicator mG)]
  congr 1
  funext z
  by_cases hz : z ∈ G
  · have hp : 0 < P := hPos
    simp only [Pi.smul_apply,smul_eq_mul,indicator_of_mem hz,← hP,hDet]
    rw [← ENNReal.ofReal_inv_of_pos hp,← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
    congr 1
    field_simp
  · simp [Pi.smul_apply,indicator_of_notMem hz]

end HalfSpaceKPZ.Polymer
