import AggarwalHuang.TallRectangleCouplingGoodEvent

/-!
# The conditional ICE probability of the actual resampled block
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- The integrated Gibbs identity represents the conditional probability
of a measurable block event by the actual avoidance kernel. -/
theorem conditionalEventFailure_ae_eq_avoidanceBlockMeasure
    {μ : Measure Ensemble} [IsFiniteMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {a b : ℝ} (hab : a < b) {m : ℕ} {J : Set (Block m)} (hJ : MeasurableSet J) :
    conditionalEventFailure μ (exteriorSigma 0 m a b) (extractBlock a b 0 m ⁻¹' J) =ᵐ[μ]
      fun X => (avoidanceBlockMeasure 1 a b 0 m X).real Jᶜ := by
  let mΩ : MeasurableSpace Ensemble := inferInstance
  let S := exteriorSigma 0 m a b
  let F := extractBlock a b 0 m ⁻¹' J
  let κ (X : Ensemble) := avoidanceBlockMeasure 1 a b 0 m X
  let I := Fᶜ.indicator (fun _ : Ensemble => (1:ℝ))
  let g (X : Ensemble) := (κ X Jᶜ).toReal
  have hS := exteriorSigma_le 0 m a b
  letI := isFiniteMeasure_trim (μ := μ) hS
  have hF : MeasurableSet[mΩ] F := (measurable_extractBlock a b 0 m) hJ
  have hI : Integrable I μ := (integrable_const _).indicator hF.compl
  obtain ⟨hM,hLaw⟩ := (hG.2.2 a b 0 m hab).2 Jᶜ hJ.compl
  have hM' : Measurable[S] (fun X => κ X Jᶜ) := hM
  have hg : Measurable[S] g := hM'.ennreal_toReal
  have hB (X : Ensemble) : κ X Jᶜ ≤ 1 :=
    (measure_mono (subset_univ _)).trans
      (normalizedRestriction_univ_le_one (blockBridgeMeasure 1 a b 0 m X)
        {Z | AcceptsBlock a b 0 m X Z})
  have hgB (X : Ensemble) : ‖g X‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hB X))
      ENNReal.one_ne_top |>.mpr (hB X)).trans_eq ENNReal.toReal_one
  have hgI : Integrable g μ := Integrable.of_bound (hg.mono hS le_rfl).aestronglyMeasurable
    1 (Eventually.of_forall hgB)
  change μ[I|S] =ᵐ[μ] g
  refine (ae_eq_condExp_of_forall_setIntegral_eq hS hI
    (fun _ _ _ => hgI.integrableOn) ?_ hg.stronglyMeasurable.aestronglyMeasurable).symm
  intro E hE _
  have hLeak : ∀ᵐ X ∂μ.restrict E, κ X Jᶜ < ∞ :=
    Eventually.of_forall fun X => (hB X).trans_lt ENNReal.one_lt_top
  rw [show (∫ X in E, g X ∂μ) = (∫⁻ X in E, κ X Jᶜ ∂μ).toReal from
    integral_toReal (hM'.mono hS le_rfl).aemeasurable hLeak,← hLaw E hE]
  dsimp only [I]
  rw [integral_indicator hF.compl,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    Measure.restrict_apply hF.compl,inter_comm]
  rfl

/-- ICE for the physical block, with the same levels as in Definition 12.8. -/
def tallInitialCouplingBlockEvent (k m : ℕ) (L D B β R S : ℝ) : Set (Block m) :=
  liftTallBlock k m ⁻¹' tallInitialCouplingEvent k (m+1) L D 2 B β R S

theorem measurableSet_tallInitialCouplingBlockEvent (k m : ℕ) (L D B β R S : ℝ) :
    MeasurableSet (tallInitialCouplingBlockEvent k m L D B β R S) :=
  (measurable_liftTallBlock _ _) (isClosed_tallInitialCouplingEvent ..).measurableSet

private theorem lift_extract_tall_eval {k m : ℕ} (hk : 0 < k) (X : Ensemble)
    {i : ℕ} (hi : i < m+1) {s : ℝ} (hs : s ∈ onScaleInterval k 2) :
    liftTallBlock k m (extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m X) i s = X i s := by
  let T := onScaleTime k
  let a := -2*T
  let b := 2*T
  have hT : 0 < T := onScaleTime_pos hk
  have hS : s/T ∈ Icc (-2:ℝ) 2 :=
    ⟨(le_div_iff₀ hT).mpr hs.1,(div_le_iff₀ hT).mpr hs.2⟩
  have hQ : (s/T+2)/4 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hS.1],by linarith only [hS.2]⟩
  have hEq : physicalTime a b (tallBridgeUnitTime (s/T)) = s := by
    rw [physicalTime_apply]
    have he : (tallBridgeUnitTime (s/T):ℝ) = (s/T+2)/4 := by
      unfold tallBridgeUnitTime
      exact congrArg Subtype.val (projIcc_of_mem _ hQ)
    rw [he]
    dsimp only [a,b]
    field_simp [hT.ne']
    ring
  let j : Fin (m+1) := ⟨i,hi⟩
  rw [← div_mul_cancel₀ s hT.ne',← show j.val=i from rfl,
    liftTallBlock_eval hk]
  simp only [extractBlock,ContinuousMap.comp_apply,zero_add]
  change X i (physicalTime a b (tallBridgeUnitTime (s/T))) = X i ((s/T)*T)
  rw [hEq,div_mul_cancel₀ _ hT.ne']

/-- The initial coupling event only depends on the resampled block. -/
theorem tallInitialCouplingEvent_eq_preimage {k m : ℕ} (hk : 0 < k) (L D B β R S : ℝ) :
    tallInitialCouplingEvent k (m+1) L D 2 B β R S =
      extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m ⁻¹'
        tallInitialCouplingBlockEvent k m L D B β R S := by
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  ext X
  change X ∈ tallInitialCouplingEvent k (m+1) L D 2 B β R S ↔
    liftTallBlock k m (extractBlock a b 0 m X) ∈ tallInitialCouplingEvent k (m+1) L D 2 B β R S
  have hEq {i : ℕ} (hi : i < m+1) (t : ℝ) (ht : t ∈ Icc (-2:ℝ) 2) :
      liftTallBlock k m (extractBlock a b 0 m X) i (t*onScaleTime k) = X i (t*onScaleTime k) :=
    lift_extract_tall_eval hk X hi ⟨mul_le_mul_of_nonneg_right ht.1 (onScaleTime_pos hk).le,
      mul_le_mul_of_nonneg_right ht.2 (onScaleTime_pos hk).le⟩
  simp only [tallInitialCouplingEvent,tallImprovedHolderEvent,tallPathLocationEvent,mem_inter_iff,mem_setOf_eq]
  exact and_congr
    (forall_congr' fun i => forall_congr' fun hi => forall_congr' fun s =>
      forall_congr' fun hs => forall_congr' fun t => forall_congr' fun ht => by rw [hEq hi s hs,hEq hi t ht])
    (forall_congr' fun i => forall_congr' fun hi => forall_congr' fun s =>
      forall_congr' fun hs => by rw [lift_extract_tall_eval hk X hi hs])

end
end AggarwalHuang
