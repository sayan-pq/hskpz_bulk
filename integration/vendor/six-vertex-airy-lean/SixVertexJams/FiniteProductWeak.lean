import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace SixVertexJams

open Filter MeasureTheory
open scoped Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The product of finitely many probability laws. -/
def finProbabilityProduct {X : Type*} [MeasurableSpace X] {m : ℕ}
    (p : Fin m → ProbabilityMeasure X) : ProbabilityMeasure (Fin m → X) :=
  ⟨Measure.pi fun i => (p i : Measure X), inferInstance⟩

private theorem finProbabilityProduct_succ {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} (p : Fin (n + 1) → ProbabilityMeasure X) :
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
    finProbabilityProduct p =
      ((p 0).prod (finProbabilityProduct (p ∘ Fin.succ))).map e := by
  apply Subtype.ext
  let μ (i : Fin (n + 1)) := (p i : Measure X)
  have e := (measurePreserving_piFinSuccAbove μ 0).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0)
  change Measure.pi μ = Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm
    ((μ 0).prod (Measure.pi fun i => μ i.succ))
  simpa only [Fin.succAbove_zero] using e.map_eq.symm

private theorem continuous_piFinSuccAbove_symm {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ) :
    Continuous (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm := by
  have hEq : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm =
      fun p => Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 := by
    funext p
    change Fin.insertNth 0 p.1 p.2 = Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2
    exact Fin.insertNth_zero' _ _
  rw [hEq]
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

/-- Coordinatewise weak convergence gives weak convergence of every fixed
finite product of independent draws. -/
theorem tendsto_finProbabilityProduct {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    (μs : ℕ → Fin m → ProbabilityMeasure X) (μ : Fin m → ProbabilityMeasure X)
    (hμ : ∀ i, Tendsto (fun n => μs n i) atTop (𝓝 (μ i))) :
    Tendsto (fun n => finProbabilityProduct (μs n)) atTop (𝓝 (finProbabilityProduct μ)) := by
  induction m with
  | zero =>
      exact tendsto_const_nhds.congr fun n => congrArg finProbabilityProduct (Subsingleton.elim μ (μs n))
  | succ m ih =>
      simp only [finProbabilityProduct_succ]
      have hTail := ih (fun n => μs n ∘ Fin.succ) (μ ∘ Fin.succ) (fun i => hμ i.succ)
      have hPair := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        ((hμ 0).prodMk_nhds hTail)
      exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair
        (continuous_piFinSuccAbove_symm m)

end

end SixVertexJams
