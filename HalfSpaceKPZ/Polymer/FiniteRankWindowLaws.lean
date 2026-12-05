module

public import HalfSpaceKPZ.Probability.PathProductLaws
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The exterior and interior of a finite continuous ranked ensemble -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

abbrev FiniteRankOutside (n : ℕ) (a : ℝ) (T : ℝ≥0) := C(Fin n × (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ),ℝ)
abbrev FiniteRankWindow (n : ℕ) (T : ℝ≥0) := C(Fin n × (Iic T : Set ℝ≥0),ℝ)

/-- Keep all ranks outside the open time window. -/
@[expose] def finiteRankOutside (n : ℕ) (a : ℝ) (T : ℝ≥0) (f : C(Fin n × ℝ,ℝ)) : FiniteRankOutside n a T :=
  f.comp ⟨fun p ↦ (p.1,p.2.val),continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)⟩

/-- Keep all ranks on the closed time window with translated time. -/
@[expose] def finiteRankWindow (n : ℕ) (a : ℝ) (T : ℝ≥0) (f : C(Fin n × ℝ,ℝ)) : FiniteRankWindow n T :=
  f.comp ⟨fun p ↦ (p.1,a+((p.2.val:ℝ≥0):ℝ)),by fun_prop⟩

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

theorem measurable_finiteRankOutside (n : ℕ) (a : ℝ) (T : ℝ≥0) : Measurable (finiteRankOutside n a T) :=
  (ContinuousMap.continuous_precomp _).measurable

theorem measurable_finiteRankWindow (n : ℕ) (a : ℝ) (T : ℝ≥0) : Measurable (finiteRankWindow n a T) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- On both sides of a whole-window law, read a chosen grid of times at
every rank. Separate time sets permit observation of the endpoints on both sides. -/
@[expose] def finiteRankWindowGrid {n : ℕ} {a : ℝ} {T : ℝ≥0}
    (S : Finset (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ)) (U : Finset (Iic T : Set ℝ≥0))
    (p : FiniteRankOutside n a T × FiniteRankWindow n T) :
    (S → Fin n → ℝ) × (U → Fin n → ℝ) :=
  (fun s i ↦ p.1 (i,s.val),fun u i ↦ p.2 (i,u.val))

theorem measurable_finiteRankWindowGrid {n : ℕ} {a : ℝ} {T : ℝ≥0}
    (S : Finset (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ)) (U : Finset (Iic T : Set ℝ≥0)) :
    Measurable (finiteRankWindowGrid (n := n) S U) :=
  (Measurable.of_eval fun s : S ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (i,s.val)).comp measurable_fst).prodMk
    (Measurable.of_eval fun u : U ↦ Measurable.of_eval fun i ↦
      (ContinuousMap.measurable_eval (i,u.val)).comp measurable_snd)

/-- The full continuous ranked interior and exterior law is fixed by
their joint finite time-grid laws. -/
theorem measure_eq_of_map_finiteRankWindowGrid_eq {n : ℕ} {a : ℝ} {T : ℝ≥0}
    {μ ν : Measure (FiniteRankOutside n a T × FiniteRankWindow n T)} [IsFiniteMeasure μ]
    (h : ∀ S U, μ.map (finiteRankWindowGrid S U) = ν.map (finiteRankWindowGrid S U)) : μ = ν := by
  classical
  apply measure_eq_of_map_finset_pathPairEvaluation_eq
  intro R V
  let S := R.image Prod.snd
  let U := V.image Prod.snd
  let F (p : (S → Fin n → ℝ) × (U → Fin n → ℝ)) : (R → ℝ) × (V → ℝ) :=
    (fun r ↦ p.1 ⟨r.val.2,Finset.mem_image_of_mem Prod.snd r.property⟩ r.val.1,
      fun v ↦ p.2 ⟨v.val.2,Finset.mem_image_of_mem Prod.snd v.property⟩ v.val.1)
  have mF : Measurable F := by
    exact (Measurable.of_eval fun r ↦ (measurable_pi_apply r.val.1).comp
      ((measurable_pi_apply (⟨r.val.2,Finset.mem_image_of_mem Prod.snd r.property⟩ : S)).comp measurable_fst)).prodMk
      (Measurable.of_eval fun v ↦ (measurable_pi_apply v.val.1).comp
        ((measurable_pi_apply (⟨v.val.2,Finset.mem_image_of_mem Prod.snd v.property⟩ : U)).comp measurable_snd))
  change μ.map (F ∘ finiteRankWindowGrid S U) = ν.map (F ∘ finiteRankWindowGrid S U)
  rw [← Measure.map_map mF (measurable_finiteRankWindowGrid S U),
    ← Measure.map_map mF (measurable_finiteRankWindowGrid S U),h S U]

end HalfSpaceKPZ.Polymer
