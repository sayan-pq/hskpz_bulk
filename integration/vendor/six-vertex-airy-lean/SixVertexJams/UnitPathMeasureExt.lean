import SixVertexJams.BrownianLaw
import SixVertexJams.DyadicBrownianJointLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Continuous path laws from finite linear tests

Evaluation on a countable dense subset is a Borel embedding. Finite
linear evaluation tests determine the finite restrictions of the
evaluation law and hence the full continuous path measure.
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory

noncomputable section

universe u

theorem continuousPathMeasure_ext_of_linear_evaluations {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] [PolishSpace C(X, ℝ)] [MeasurableSpace C(X, ℝ)]
    [BorelSpace C(X, ℝ)] {μ ν : Measure C(X, ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (ι : Type u) [Fintype ι] (t : ι → X) (a : ι → ℝ),
      μ.map (fun f => ∑ i, a i * f (t i)) = ν.map (fun f => ∑ i, a i * f (t i))) :
    μ = ν := by
  classical
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense X
  letI : Countable D := hD.to_subtype
  let E : C(X, ℝ) → (D → ℝ) := fun f x => f x
  have hE : Continuous E := continuous_pi fun x => continuous_eval_const (x := (x : X))
  have hinj : Function.Injective E := by
    intro f g hfg
    apply DFunLike.ext
    intro x
    have hclosed : IsClosed {t : X | f t = g t} := isClosed_eq f.continuous g.continuous
    have he : closure D ⊆ {t : X | f t = g t} :=
      closure_minimal (fun t ht => congrFun hfg ⟨t, ht⟩) hclosed
    rw [hdense.closure_eq] at he
    exact he (mem_univ _)
  have hEmb : MeasurableEmbedding E := hE.measurableEmbedding hinj
  let P (I : Finset D) : Measure (I → ℝ) := (μ.map E).map I.restrict
  haveI (I : Finset D) : IsFiniteMeasure (P I) := by unfold P; infer_instance
  have hμ : IsProjectiveLimit (μ.map E) P := fun _ => rfl
  have hν : IsProjectiveLimit (ν.map E) P := by
    intro I
    have hI : Measurable (I.restrict : (D → ℝ) → (I → ℝ)) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    unfold P
    rw [Measure.map_map hI hEmb.measurable, Measure.map_map hI hEmb.measurable]
    apply finiteRealMeasure_ext_of_linear_combinations
    intro a
    have hm : Measurable (fun z : I → ℝ => ∑ i, a i * z i) :=
      Finset.measurable_fun_sum _ (fun _ _ => measurable_const.mul (measurable_pi_apply _))
    rw [Measure.map_map hm (hI.comp hEmb.measurable), Measure.map_map hm (hI.comp hEmb.measurable)]
    exact (h (↑I) (fun i => ((i : D) : X)) a).symm
  have hm := hμ.unique hν
  ext1 s hs
  have he : (μ.map E) (E '' s) = (ν.map E) (E '' s) := congrArg (fun m : Measure (D → ℝ) => m (E '' s)) hm
  rw [hEmb.map_apply μ, hEmb.map_apply ν, hinj.preimage_image] at he
  exact he

theorem unitPathMeasure_ext_of_linear_evaluations
    {μ ν : Measure UnitPath} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (ι : Type) [Fintype ι] (t : ι → UnitTime) (a : ι → ℝ),
      μ.map (fun f => ∑ i, a i * f (t i)) = ν.map (fun f => ∑ i, a i * f (t i))) :
    μ = ν := continuousPathMeasure_ext_of_linear_evaluations h

end

end SixVertexJams.Brownian
