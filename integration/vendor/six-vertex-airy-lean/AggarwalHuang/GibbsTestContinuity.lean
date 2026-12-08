import AggarwalHuang.GibbsWeakLimit
import AggarwalHuang.UnitBridgeAvoidancePositivity
import SixVertexJams.BrownianBlockWall
import SixVertexJams.BrownianBridgeCutCovariance

/-!
# Continuity of Brownian Gibbs resampling tests

Couple all candidate blocks by using the same independent Brownian
bridges. For a strictly ordered limit exterior, each candidate either
avoids every boundary strictly or crosses some boundary strictly
almost surely, so the acceptance indicator converges.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

private theorem continuous_restrictedLine (a b : ℝ) (i : ℕ) :
    Continuous (fun L : Ensemble => (L i).comp (physicalTime a b)) :=
  (ContinuousMap.continuous_precomp _).comp (continuous_apply _)

theorem continuous_affineBridgeBlock_joint (d a b : ℝ) (k m : ℕ) :
    Continuous (fun p : Ensemble × Block m => affineBridgeBlock d a b k m p.1 p.2) := by
  apply continuous_pi
  intro i
  have hEval (t : ℝ) : Continuous (fun p : Ensemble × Block m => p.1 (k+i.val) t) :=
    (continuous_eval_const t).comp ((continuous_apply _).comp continuous_fst)
  have hNoise : Continuous (fun p : Ensemble × Block m => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (continuous_unitChord.comp ((hEval a).prodMk (hEval b))).add
    (hNoise.const_smul (Real.sqrt (d * (b - a))))

theorem isOpen_acceptsBlock_joint (a b : ℝ) (k m : ℕ) :
    IsOpen {p : Ensemble × Block m | AcceptsBlock a b k m p.1 p.2} := by
  let P := {f : UnitPath | ∀ t, 0 < f t}
  let A (i : Fin m) (p : Ensemble × Block m) := p.2 i.castSucc-p.2 i.succ
  let B (p : Ensemble × Block m) := p.2 (Fin.last m)-(p.1 (k+m+1)).comp (physicalTime a b)
  let U (p : Ensemble × Block m) := (p.1 (k-1)).comp (physicalTime a b)-p.2 0
  let C := if 0 < k then U ⁻¹' P else univ
  have hP : IsOpen P := isOpen_positiveUnitPaths
  have hZ (i : Fin (m+1)) : Continuous (fun p : Ensemble × Block m => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hA (i : Fin m) : IsOpen (A i ⁻¹' P) :=
    hP.preimage ((hZ i.castSucc).sub (hZ i.succ))
  have hB : IsOpen (B ⁻¹' P) :=
    hP.preimage ((hZ (Fin.last m)).sub
      ((continuous_restrictedLine a b (k+m+1)).comp continuous_fst))
  have hC : IsOpen C := by
    by_cases hk : 0 < k
    · simp only [C,if_pos hk]
      exact hP.preimage (((continuous_restrictedLine a b (k-1)).comp continuous_fst).sub (hZ 0))
    · simp only [C,if_neg hk,isOpen_univ]
  have he : {p : Ensemble × Block m | AcceptsBlock a b k m p.1 p.2} =
      (⋂ i, A i ⁻¹' P) ∩ B ⁻¹' P ∩ C := by
    ext p
    by_cases hk : 0 < k <;>
      simp [C,hk,AcceptsBlock,P,A,B,U,ContinuousMap.sub_apply,sub_pos,and_assoc]
  rw [he]
  exact ((isOpen_iInter_of_finite hA).inter hB).inter hC

theorem isOpen_crossingBlock_joint (a b : ℝ) (k m : ℕ) :
    IsOpen {p : Ensemble × Block m | p.2 ∈ CrossingBlock a b k m p.1} := by
  suffices h : IsClosed {p : Ensemble × Block m | WeaklyAcceptsBlock a b k m p.1 p.2} by
    exact h.isOpen_compl
  let A (i : Fin m) (u : UnitTime) :=
    {p : Ensemble × Block m | p.2 i.succ u ≤ p.2 i.castSucc u}
  let B (u : UnitTime) := {p : Ensemble × Block m |
    p.1 (k+m+1) (physicalTime a b u) ≤ p.2 (Fin.last m) u}
  let C (u : UnitTime) := {p : Ensemble × Block m |
    p.2 0 u ≤ p.1 (k-1) (physicalTime a b u)}
  let U := if 0 < k then ⋂ u, C u else univ
  have hZ (i : Fin (m+1)) (u : UnitTime) : Continuous (fun p : Ensemble × Block m => p.2 i u) :=
    (continuous_eval_const u).comp ((continuous_apply _).comp continuous_snd)
  have hL (i : ℕ) (u : UnitTime) :
      Continuous (fun p : Ensemble × Block m => p.1 i (physicalTime a b u)) :=
    (continuous_eval_const _).comp ((continuous_apply _).comp continuous_fst)
  have he : {p : Ensemble × Block m | WeaklyAcceptsBlock a b k m p.1 p.2} =
      (⋂ i, ⋂ u, A i u) ∩ (⋂ u, B u) ∩ U := by
    ext p
    constructor
    · intro h
      change WeaklyAcceptsBlock a b k m p.1 p.2 at h
      refine ⟨⟨mem_iInter.mpr (fun i => mem_iInter.mpr (h.1 i)),mem_iInter.mpr h.2.1⟩,?_⟩
      change p ∈ U
      by_cases hk : 0 < k
      · rw [show U = ⋂ u, C u from if_pos hk]
        exact mem_iInter.mpr (h.2.2 hk)
      · rw [show U = univ from if_neg hk]
        exact mem_univ _
    · intro h
      change WeaklyAcceptsBlock a b k m p.1 p.2
      refine ⟨fun i => mem_iInter.mp (mem_iInter.mp h.1.1 i),mem_iInter.mp h.1.2,?_⟩
      intro hk
      have hU : p ∈ U := h.2
      rw [show U = ⋂ u, C u from if_pos hk] at hU
      exact mem_iInter.mp hU
  have hU : IsClosed U := by
    by_cases hk : 0 < k
    · simp only [U,if_pos hk]
      exact isClosed_iInter fun u => isClosed_le (hZ 0 u) (hL _ u)
    · simp only [U,if_neg hk,isClosed_univ]
  rw [he]
  exact ((isClosed_iInter fun _ => isClosed_iInter fun u =>
    isClosed_le (hZ _ u) (hZ _ u)).inter (isClosed_iInter fun u =>
      isClosed_le (hL _ u) (hZ _ u))).inter hU

def acceptedTestIntegral (d a b : ℝ) (k m : ℕ) (ψ : (Ensemble × Block m) →ᵇ ℝ)
    (L : Ensemble) : ℝ :=
  ∫ z in {z | AcceptsBlock a b k m L z}, ψ (L,z) ∂blockBridgeMeasure d a b k m L

set_option maxHeartbeats 800000 in
theorem continuousAt_acceptedTestIntegral {d a b : ℝ} (hd : 0 < d) (hab : a < b)
    (k m : ℕ) (ψ : (Ensemble × Block m) →ᵇ ℝ)
    {L : Ensemble} (hL : StrictlyOrdered L) :
    ContinuousAt (acceptedTestIntegral d a b k m ψ) L := by
  let μ := Measure.pi fun _ : Fin (m+1) => brownianUnitBridgeMeasure
  let Z (K : Ensemble) := affineBridgeBlock d a b k m K
  let E (K : Ensemble) := {w : Block m | AcceptsBlock a b k m K w}
  let A (K : Ensemble) := (Z K) ⁻¹' E K
  let g (K : Ensemble) (p : Block m) := (A K).indicator (fun w => ψ (K,Z K w)) p
  have hG (K : Ensemble) : acceptedTestIntegral d a b k m ψ K = ∫ p, g K p ∂μ := by
    have hE : MeasurableSet (E K) := (isOpen_acceptsBlock a b k m K).measurableSet
    have hF : Continuous (fun w : Block m => ψ (K,w)) :=
      ψ.continuous.comp (continuous_const.prodMk continuous_id)
    have hA : MeasurableSet (A K) := hE.preimage (measurable_affineBridgeBlock d a b k m K)
    change (∫ w in E K, ψ (K,w) ∂μ.map (Z K)) = _
    rw [setIntegral_map hE hF.aestronglyMeasurable
      (measurable_affineBridgeBlock d a b k m K).aemeasurable,← integral_indicator hA]
  simp_rw [show acceptedTestIntegral d a b k m ψ = (fun K => ∫ p, g K p ∂μ) from funext hG]
  change Tendsto (fun K => ∫ p, g K p ∂μ) (𝓝 L) (𝓝 (∫ p, g L p ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖ψ‖) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun K => by
      have hF : Continuous (fun p : Block m => ψ (K,Z K p)) :=
        ψ.continuous.comp (continuous_const.prodMk (continuous_affineBridgeBlock d a b k m K))
      have hA : MeasurableSet (A K) := (isOpen_acceptsBlock a b k m K).measurableSet.preimage
        (measurable_affineBridgeBlock d a b k m K)
      exact (hF.stronglyMeasurable.indicator hA).aestronglyMeasurable
  · exact Eventually.of_forall fun K => ae_of_all _ fun p => by
      by_cases hp : p ∈ A K
      · simp only [g,indicator_of_mem hp]
        exact ψ.norm_coe_le_norm _
      · simp only [g,indicator_of_notMem hp,norm_zero,norm_nonneg]
  · have hOpen : IsOpen (E L ∪ CrossingBlock a b k m L) :=
      (isOpen_acceptsBlock a b k m L).union (isOpen_crossingBlock a b k m L)
    have hEv : ∀ᵐ p ∂μ, Z L p ∈ E L ∪ CrossingBlock a b k m L :=
      (ae_map_iff (measurable_affineBridgeBlock d a b k m L).aemeasurable hOpen.measurableSet).mp
        (ae_acceptsBlock_or_crossingBlock hd hab k m L hL)
    filter_upwards [hEv] with p hp
    have hK : Continuous (fun K : Ensemble => (K,Z K p)) :=
      continuous_id.prodMk ((continuous_affineBridgeBlock_joint d a b k m).comp
        (continuous_id.prodMk continuous_const))
    rcases hp with hp | hp
    · have hT : ∀ᶠ K in 𝓝 L, p ∈ A K :=
        (hK.continuousAt.preimage_mem_nhds
          ((isOpen_acceptsBlock_joint a b k m).mem_nhds hp))
      have hF := (ψ.continuous.comp hK).tendsto L
      have hEq : g L p = ψ (L,Z L p) := indicator_of_mem (show p ∈ A L from hp) _
      rw [hEq]
      exact hF.congr' (hT.mono fun K h => (indicator_of_mem h _).symm)
    · have hT : ∀ᶠ K in 𝓝 L, Z K p ∈ CrossingBlock a b k m K :=
        (hK.continuousAt.preimage_mem_nhds
          ((isOpen_crossingBlock_joint a b k m).mem_nhds hp))
      have hn : p ∉ A L :=
        fun h => (disjoint_acceptsBlock_crossingBlock a b k m L).le_bot ⟨h,hp⟩
      rw [show g L p = 0 from indicator_of_notMem hn _]
      exact tendsto_const_nhds.congr' (hT.mono fun K h =>
        (indicator_of_notMem
          (show p ∉ A K from fun hh => (disjoint_acceptsBlock_crossingBlock a b k m K).le_bot
            ⟨hh,h⟩) _).symm)

theorem continuousAt_gibbsTestAverage {d a b : ℝ} (hd : 0 < d) (hab : a < b)
    {k m : ℕ} (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ)
    {L : Ensemble} (hL : StrictlyOrdered L) :
    ContinuousAt (gibbsTestAverage d I ψ) L := by
  let G : C(Ensemble × Block m,(I → ℝ) × Block m) :=
    ⟨fun p => (exteriorEvaluations I p.1,p.2),
      ((continuous_exteriorEvaluations I).comp continuous_fst).prodMk continuous_snd⟩
  let ψ' := ψ.compContinuous G
  let C : (Ensemble × Block m) →ᵇ ℝ := 1
  have he (K : Ensemble) : acceptedTestIntegral d a b k m C K =
      (blockBridgeMeasure d a b k m K).real {z | AcceptsBlock a b k m K z} := by
    simp [acceptedTestIntegral,C]
  have hGibbs : gibbsTestAverage d I ψ =
      fun K => acceptedTestIntegral d a b k m ψ' K/acceptedTestIntegral d a b k m C K := by
    funext K
    rw [he]
    unfold gibbsTestAverage avoidanceBlockMeasure
    rw [integral_smul_measure,ENNReal.toReal_inv,div_eq_mul_inv,smul_eq_mul,mul_comm]
    rfl
  rw [hGibbs]
  apply (continuousAt_acceptedTestIntegral hd hab k m ψ' hL).div
    (continuousAt_acceptedTestIntegral hd hab k m C hL)
  rw [he,measureReal_def]
  exact (ENNReal.toReal_pos
    (blockBridgeMeasure_acceptance_pos hd hab k m L hL).ne' (measure_ne_top _ _)).ne'

theorem hasBrownianGibbs_of_weakLimit_eventual_tests {d : ℝ} (hd : 0 < d)
    {P : ℕ → ProbabilityMeasure Ensemble} {A : ProbabilityMeasure Ensemble}
    (hP : Tendsto P atTop (𝓝 A))
    (hOrder : ∀ᵐ L ∂(A : Measure Ensemble), StrictlyOrdered L)
    (hPrelimit : ∀ (a b : ℝ) (k m : ℕ), a < b →
      ∀ (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ),
        ∀ᶠ n in atTop,
          (∫ L, ψ (exteriorEvaluations I L,extractBlock a b k m L) ∂(P n : Measure Ensemble)) =
          ∫ L, gibbsTestAverage d I ψ L ∂(P n : Measure Ensemble)) :
    HasBrownianGibbs d (A : Measure Ensemble) :=
  hasBrownianGibbs_of_weakLimit_tests hd hP hOrder hPrelimit
    (fun _ _ _ _ hab I ψ => hOrder.mono (fun _ hL => continuousAt_gibbsTestAverage hd hab I ψ hL))

end

end AggarwalHuang
