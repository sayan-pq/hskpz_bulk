import AggarwalHuang.HermitianBrownianPath
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Finset.Sort

/-!
# Continuous spectral-path laws are determined by finite evaluations

Evaluating a continuous spectral path at a countable dense set of times
is an injective Borel map. Equality of all its finite-dimensional laws
therefore identifies the complete path law, including path events.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian

noncomputable section

def hermitianBrownianPathDenseEvaluations {n : ℕ}
    (p : HermitianBrownianEigenPath n) : ℕ → Fin n → ℝ :=
  fun j => p (TopologicalSpace.denseSeq UnitTime j)

theorem continuous_hermitianBrownianPathDenseEvaluations {n : ℕ} :
    Continuous (@hermitianBrownianPathDenseEvaluations n) := by
  exact continuous_pi fun j => continuous_eval_const _

theorem injective_hermitianBrownianPathDenseEvaluations {n : ℕ} :
    Function.Injective (@hermitianBrownianPathDenseEvaluations n) := by
  intro p q hpq
  apply DFunLike.coe_injective
  exact (TopologicalSpace.denseRange_denseSeq UnitTime).equalizer p.continuous q.continuous hpq

theorem measurableEmbedding_hermitianBrownianPathDenseEvaluations {n : ℕ} :
    MeasurableEmbedding (@hermitianBrownianPathDenseEvaluations n) :=
  continuous_hermitianBrownianPathDenseEvaluations.measurableEmbedding
    injective_hermitianBrownianPathDenseEvaluations

theorem hermitianBrownianEigenPath_measure_ext_dense {n : ℕ}
    {μ ν : Measure (HermitianBrownianEigenPath n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hEval : ∀ J : Finset ℕ,
      μ.map (fun p => J.restrict (hermitianBrownianPathDenseEvaluations p)) =
      ν.map (fun p => J.restrict (hermitianBrownianPathDenseEvaluations p))) : μ=ν := by
  let E := @hermitianBrownianPathDenseEvaluations n
  have hE : MeasurableEmbedding E := measurableEmbedding_hermitianBrownianPathDenseEvaluations
  let P := fun J : Finset ℕ => μ.map (fun p => J.restrict (E p))
  have hμ : IsProjectiveLimit (μ.map E) P := by
    intro J
    have hJ : Measurable (J.restrict : (ℕ → Fin n → ℝ) → (J → Fin n → ℝ)) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
    rw [Measure.map_map hJ hE.measurable]
    rfl
  have hν : IsProjectiveLimit (ν.map E) P := by
    intro J
    have hJ : Measurable (J.restrict : (ℕ → Fin n → ℝ) → (J → Fin n → ℝ)) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
    rw [Measure.map_map hJ hE.measurable]
    exact (hEval J).symm
  have hMap : μ.map E=ν.map E := hμ.unique hν
  ext s hs
  have hImage : MeasurableSet (E '' s) := hE.measurableSet_image.mpr hs
  have h := congrArg (fun ρ : Measure (ℕ → Fin n → ℝ) => ρ (E '' s)) hMap
  change (μ.map E) (E '' s)=(ν.map E) (E '' s) at h
  rw [Measure.map_apply hE.measurable hImage,Measure.map_apply hE.measurable hImage] at h
  simpa only [hE.injective.preimage_image] using h

theorem hermitianBrownianEigenPath_measure_ext {n : ℕ}
    {μ ν : Measure (HermitianBrownianEigenPath n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hEval : ∀ (k : ℕ) (u : Fin k → UnitTime),
      μ.map (fun p => fun i => p (u i)) = ν.map (fun p => fun i => p (u i))) : μ=ν := by
  apply hermitianBrownianEigenPath_measure_ext_dense
  intro J
  let e := Fintype.equivFin J
  let u := fun i : Fin (Fintype.card J) => TopologicalSpace.denseSeq UnitTime (e.symm i).val
  let R := fun z : Fin (Fintype.card J) → Fin n → ℝ => fun j : J => z (e j)
  have hR : Measurable R := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hEvalMap : Measurable (fun p : HermitianBrownianEigenPath n => fun i => p (u i)) :=
    measurable_pi_lambda _ (fun i => (continuous_eval_const (u i)).measurable)
  have h := congrArg (fun ρ => Measure.map R ρ) (hEval (Fintype.card J) u)
  change (μ.map (fun p => fun i => p (u i))).map R=(ν.map (fun p => fun i => p (u i))).map R at h
  rw [Measure.map_map hR hEvalMap,Measure.map_map hR hEvalMap] at h
  simpa only [Function.comp_def,R,u,Equiv.symm_apply_apply,hermitianBrownianPathDenseEvaluations,
    Finset.restrict] using h

theorem hermitianBrownianEigenPath_measure_ext_monotone {n : ℕ}
    {μ ν : Measure (HermitianBrownianEigenPath n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hEval : ∀ (k : ℕ) (u : Fin k → UnitTime),Monotone u →
      μ.map (fun p => fun i => p (u i)) = ν.map (fun p => fun i => p (u i))) : μ=ν := by
  apply hermitianBrownianEigenPath_measure_ext
  intro k u
  classical
  let J := Finset.univ.image u
  let e := J.orderIsoOfFin rfl
  let v := J.orderEmbOfFin rfl
  let idx := fun i : Fin k => e.symm ⟨u i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  have hRep (i : Fin k) : v (idx i)=u i := by
    change ((e (e.symm ⟨u i,_⟩) : J) : UnitTime)=u i
    rw [e.apply_symm_apply]
  let R := fun z : Fin J.card → Fin n → ℝ => fun i : Fin k => z (idx i)
  have hR : Measurable R := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hV : Measurable (fun p : HermitianBrownianEigenPath n => fun i => p (v i)) :=
    measurable_pi_lambda _ (fun i => (continuous_eval_const (v i)).measurable)
  have h := congrArg (fun ρ => Measure.map R ρ) (hEval J.card v v.monotone)
  change (μ.map (fun p => fun i => p (v i))).map R=(ν.map (fun p => fun i => p (v i))).map R at h
  rw [Measure.map_map hR hV,Measure.map_map hR hV] at h
  simpa only [Function.comp_def,R,hRep] using h

theorem hermitianBrownianEigenPath_measure_ext_zero_mesh {n : ℕ}
    {μ ν : Measure (HermitianBrownianEigenPath n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hEval : ∀ (k : ℕ) (u : Fin (k+1) → UnitTime),Monotone u → u 0=unitTimeZero →
      μ.map (fun p => fun i => p (u i)) = ν.map (fun p => fun i => p (u i))) : μ=ν := by
  apply hermitianBrownianEigenPath_measure_ext_monotone
  intro k u hu
  let v : Fin (k+1) → UnitTime := Fin.cases unitTimeZero u
  have hMono : Monotone v := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        change (0:ℝ) ≤ (v j:ℝ)
        exact (v j).property.1
    | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
            simpa only [v,Fin.cases_succ] using hu (Fin.succ_le_succ_iff.mp hij)
  let R := fun z : Fin (k+1) → Fin n → ℝ => fun i : Fin k => z i.succ
  have hR : Measurable R := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hV : Measurable (fun p : HermitianBrownianEigenPath n => fun i => p (v i)) :=
    measurable_pi_lambda _ (fun i => (continuous_eval_const (v i)).measurable)
  have h := congrArg (fun ρ => Measure.map R ρ) (hEval k v hMono rfl)
  change (μ.map (fun p => fun i => p (v i))).map R=(ν.map (fun p => fun i => p (v i))).map R at h
  rw [Measure.map_map hR hV,Measure.map_map hR hV] at h
  simpa only [Function.comp_def,R,v,Fin.cases_succ] using h

end
end AggarwalHuang
