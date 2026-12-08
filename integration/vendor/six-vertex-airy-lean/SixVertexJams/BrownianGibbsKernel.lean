import SixVertexJams.BrownianGibbs
import SixVertexJams.UnitPathMeasureExt

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory Brownian
open scoped ENNReal

noncomputable section

private theorem measurable_unitPath_of_eval {X : Type*} [MeasurableSpace X] {f : X → UnitPath}
    (hf : ∀ t : UnitTime, Measurable (fun x => f x t)) : Measurable f := by
  classical
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense UnitTime
  letI : Countable D := hD.to_subtype
  let evalD : UnitPath → D → ℝ := fun p t => p t
  have hE : Continuous evalD := continuous_pi fun t => continuous_eval_const (x := (t : UnitTime))
  have hInj : Function.Injective evalD := by
    intro p q hEq
    apply DFunLike.ext
    intro t
    have hClosed : IsClosed {s : UnitTime | p s = q s} := isClosed_eq p.continuous q.continuous
    have hSub := closure_minimal (fun s hs => congrFun hEq ⟨s, hs⟩) hClosed
    rw [hDense.closure_eq] at hSub
    exact hSub (mem_univ t)
  exact (hE.measurableEmbedding hInj).measurable_comp_iff.mp (Measurable.of_eval fun t => hf t)

theorem exterior_measurable_eval (a b : ℝ) (k m i : ℕ) (t : ℝ)
    (h : ¬ (i ∈ Icc k (k + m) ∧ t ∈ Ioo a b)) :
    Measurable[exteriorSigma k m a b, inferInstance] (fun L : Ensemble => L i t) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le i (le_iSup_of_le t (le_iSup_of_le h le_rfl))

private theorem measurable_joint_affineBridgeBlock (diffusion a b : ℝ) (k m : ℕ) :
    letI : MeasurableSpace Ensemble := exteriorSigma k m a b
    Measurable (fun p : Ensemble × Block m => affineBridgeBlock diffusion a b k m p.1 p.2) := by
  letI : MeasurableSpace Ensemble := exteriorSigma k m a b
  apply measurable_pi_lambda
  intro i
  apply measurable_unitPath_of_eval
  intro t
  have h₀ : Measurable (fun p : Ensemble × Block m => p.1 (k + i) a) :=
    (exterior_measurable_eval a b k m _ a (by simp)).comp measurable_fst
  have h₁ : Measurable (fun p : Ensemble × Block m => p.1 (k + i) b) :=
    (exterior_measurable_eval a b k m _ b (by simp)).comp measurable_fst
  have hN : Measurable (fun p : Ensemble × Block m => p.2 i t) :=
    (continuous_eval_const (x := t)).measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  change Measurable (fun p : Ensemble × Block m =>
    (unitChord (p.1 (k + i) a) (p.1 (k + i) b) + Real.sqrt (diffusion * (b - a)) • p.2 i) t)
  simp only [ContinuousMap.add_apply, unitChord_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact (h₀.add ((h₁.sub h₀).mul_const (t : ℝ))).add (hN.const_mul _)

private theorem measurable_wall (a b : ℝ) (k m i : ℕ) (hi : i ∉ Icc k (k + m)) :
    Measurable[exteriorSigma k m a b, inferInstance] (fun L : Ensemble => (L i).comp (physicalTime a b)) := by
  letI : MeasurableSpace Ensemble := exteriorSigma k m a b
  apply measurable_unitPath_of_eval
  intro t
  exact exterior_measurable_eval a b k m i _ (fun h => hi h.1)

private theorem measurableSet_joint_acceptsBlock (a b : ℝ) (k m : ℕ) :
    letI : MeasurableSpace Ensemble := exteriorSigma k m a b
    MeasurableSet {p : Ensemble × Block m | AcceptsBlock a b k m p.1 p.2} := by
  letI : MeasurableSpace Ensemble := exteriorSigma k m a b
  let posPaths : Set UnitPath := {f | ∀ t : UnitTime, 0 < f t}
  have hPos : MeasurableSet posPaths := by
    have h : IsOpen {f : UnitPath | MapsTo f univ (Ioi (0 : ℝ))} :=
      ContinuousMap.isOpen_setOf_mapsTo isCompact_univ isOpen_Ioi
    simpa only [posPaths, MapsTo, mem_univ, true_implies, mem_Ioi] using h.measurableSet
  have hEval (i : Fin (m + 1)) : Measurable (fun p : Ensemble × Block m => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  let A (i : Fin m) : Set (Ensemble × Block m) := {p | ∀ t : UnitTime, p.2 i.succ t < p.2 i.castSucc t}
  let B : Set (Ensemble × Block m) := {p | ∀ t : UnitTime,
    p.1 (k + m + 1) (physicalTime a b t) < p.2 (Fin.last m) t}
  let C : Set (Ensemble × Block m) := {p | 0 < k → ∀ t : UnitTime,
    p.2 0 t < p.1 (k - 1) (physicalTime a b t)}
  have hA (i : Fin m) : MeasurableSet (A i) := by
    have hM := (hEval i.castSucc).sub (hEval i.succ)
    simpa [A, posPaths, ContinuousMap.sub_apply] using hM hPos
  have hB : MeasurableSet B := by
    have hL := (measurable_wall a b k m (k + m + 1) (by simp)).comp
      (measurable_fst : Measurable (Prod.fst : Ensemble × Block m → Ensemble))
    have hM := (hEval (Fin.last m)).sub hL
    simpa [B, posPaths, ContinuousMap.sub_apply, ContinuousMap.comp_apply] using hM hPos
  have hC : MeasurableSet C := by
    by_cases hk : 0 < k
    · have hi : k - 1 ∉ Icc k (k + m) := by
        rw [mem_Icc]
        omega
      have hU := (measurable_wall a b k m (k - 1) hi).comp
        (measurable_fst : Measurable (Prod.fst : Ensemble × Block m → Ensemble))
      have hM := hU.sub (hEval 0)
      simpa [C, hk, posPaths, ContinuousMap.sub_apply, ContinuousMap.comp_apply] using hM hPos
    · simp [C, hk]
  have hEq : {p : Ensemble × Block m | AcceptsBlock a b k m p.1 p.2} = (⋂ i, A i) ∩ B ∩ C := by
    ext p
    simp only [AcceptsBlock, A, B, C, mem_setOf_eq, mem_inter_iff, mem_iInter]
    tauto
  rw [hEq]
  exact ((MeasurableSet.iInter hA).inter hB).inter hC

private theorem measurable_measure_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable (fun x => ν {y | (x, y) ∈ E}) := by
  let F : X × Y → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hE
  have hEq (x : X) : (∫⁻ y, F (x, y) ∂ν) = ν {y | (x, y) ∈ E} := by
    have hM : MeasurableSet {y | (x, y) ∈ E} := measurable_prodMk_left hE
    rw [show (fun y => F (x, y)) = {y | (x, y) ∈ E}.indicator (fun _ => 1) from rfl,
      lintegral_indicator hM, lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [← funext hEq]
  exact hF.lintegral_prod_right'

private theorem measurable_blockBridge_mass_of_acceptance (diffusion a b : ℝ) (k m : ℕ)
    (F : Set (Block m)) (hF : MeasurableSet F) :
    Measurable[exteriorSigma k m a b, inferInstance]
      (fun L => blockBridgeMeasure diffusion a b k m L (F ∩ {Z | AcceptsBlock a b k m L Z})) := by
  letI : MeasurableSpace Ensemble := exteriorSigma k m a b
  let A : Set (Ensemble × Block m) := {p | AcceptsBlock a b k m p.1 p.2}
  let T : Ensemble × Block m → Block m := fun p => affineBridgeBlock diffusion a b k m p.1 p.2
  let ν : Measure (Block m) := Measure.pi fun _ : Fin (m + 1) => brownianUnitBridgeMeasure
  have hT : Measurable T := measurable_joint_affineBridgeBlock diffusion a b k m
  have hA : MeasurableSet A := measurableSet_joint_acceptsBlock a b k m
  have hS := measurable_measure_section ν ((hT hF).inter
    ((measurable_fst.prodMk hT) hA))
  have hEq (L : Ensemble) : blockBridgeMeasure diffusion a b k m L
      (F ∩ {Z | AcceptsBlock a b k m L Z}) =
      ν {Z | (L, Z) ∈ T ⁻¹' F ∩ (fun p : Ensemble × Block m => (p.1, T p)) ⁻¹' A} := by
    rw [blockBridgeMeasure, Measure.map_apply (measurable_affineBridgeBlock diffusion a b k m L)
      (hF.inter (isOpen_acceptsBlock a b k m L).measurableSet)]
    rfl
  rw [funext hEq]
  exact hS

/-- The Brownian resampling probabilities depend measurably on the exterior sigma algebra. -/
theorem exterior_measurable_avoidanceBlockMeasure (diffusion a b : ℝ) (k m : ℕ)
    (F : Set (Block m)) (hF : MeasurableSet F) :
    Measurable[exteriorSigma k m a b, inferInstance] (fun L => avoidanceBlockMeasure diffusion a b k m L F) := by
  have hZ := measurable_blockBridge_mass_of_acceptance diffusion a b k m Set.univ MeasurableSet.univ
  simp only [Set.univ_inter] at hZ
  have hP := measurable_blockBridge_mass_of_acceptance diffusion a b k m F hF
  have hEq (L : Ensemble) : avoidanceBlockMeasure diffusion a b k m L F =
      (blockBridgeMeasure diffusion a b k m L {Z | AcceptsBlock a b k m L Z})⁻¹ *
      blockBridgeMeasure diffusion a b k m L (F ∩ {Z | AcceptsBlock a b k m L Z}) := by
    rw [avoidanceBlockMeasure, Measure.smul_apply, Measure.restrict_apply hF, smul_eq_mul]
  rw [funext hEq]
  exact hZ.inv.mul hP

end

end SixVertexJams.LineEnsemble
