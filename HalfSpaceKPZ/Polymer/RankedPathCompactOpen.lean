module

public import HalfSpaceKPZ.Polymer.CompactOpenChartTightness
public import HalfSpaceKPZ.Probability.DyadicEighthModulus
public import HalfSpaceKPZ.Probability.PathLaws

import Mathlib.MeasureTheory.Measure.TightNormed

/-! # Compact-open tightness and weak convergence for finitely many ranks -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private def rankChart {d : ℕ} (i : Fin (d+1) × ℚ) : C(Icc (0:ℝ) 1,Fin (d+1) × ℝ) where
  toFun u := (i.1,(i.2:ℝ)+(u:ℝ))
  continuous_toFun := continuous_const.prodMk (continuous_const.add continuous_subtypeVal)

private theorem rankChart_injective {d : ℕ} (i : Fin (d+1) × ℚ) : Function.Injective (rankChart i) := by
  intro x y h
  apply Subtype.ext
  have he : (i.2:ℝ)+(x:ℝ) = (i.2:ℝ)+(y:ℝ) := congrArg Prod.snd h
  exact add_left_cancel he

private theorem exists_rankChart_mem_nhds {d : ℕ} (x : Fin (d+1) × ℝ) :
    ∃ i, range (rankChart i) ∈ 𝓝 x := by
  obtain ⟨q,hq₀,hq₁⟩ := exists_rat_btwn (x := x.2-1) (y := x.2) (by linarith)
  let V := ({x.1} : Set (Fin (d+1))) ×ˢ Ioo (q:ℝ) ((q:ℝ)+1)
  have hV : V ∈ 𝓝 x :=
    ((isOpen_discrete {x.1}).prod isOpen_Ioo).mem_nhds
      ⟨mem_singleton _,hq₁,by linarith only [hq₀]⟩
  refine ⟨(x.1,q),mem_of_superset hV ?_⟩
  rintro ⟨j,s⟩ ⟨hj,hs₀,hs₁⟩
  have hj' : j = x.1 := mem_singleton_iff.mp hj
  refine ⟨⟨s-(q:ℝ), by constructor <;> linarith⟩,?_⟩
  exact Prod.ext hj'.symm (by change (q:ℝ)+(s-(q:ℝ))=s; ring)

/-- Pointwise tightness and uniform rankwise eighth increment moments give
compact-open tightness for finitely many continuous lines. -/
theorem isTightMeasureSet_rankedPaths_of_eighthMoment {d : ℕ}
    (μ : ℕ → Measure C(Fin (d+1) × ℝ,ℝ))
    (hPoint : ∀ (x : Fin (d+1) × ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ B : ℝ, ∀ n,
      μ n {f | B < |f x|} ≤ ε)
    {C : ℝ} (hC : 0 ≤ C)
    (hMoment : ∀ n (i : Fin (d+1)) (s t : ℝ),
      Integrable (fun f ↦ (f (i,s)-f (i,t))^8) (μ n) ∧
        (∫ f, (f (i,s)-f (i,t))^8 ∂μ n) ≤ C*dist s t^4) :
    IsTightMeasureSet (range μ) := by
  let D := Fin (d+1) × ℝ
  let U := Icc (0:ℝ) 1
  have h := isTightMeasureSet_range_map_continuousMap_of_chart_moduli
    (X := D) (U := U) (Ω := C(D,ℝ)) (I := Fin (d+1) × ℚ)
    rankChart rankChart_injective exists_rankChart_mem_nhds
    μ (fun _ ↦ id) (fun _ ↦ measurable_id) hPoint ?_
  · simpa only [Measure.map_id] using h
  · intro i η hη ε hε
    let X (_ : ℕ) (u : ℝ) (f : C(D,ℝ)) := f (i.1,(i.2:ℝ)+u)
    have hCont (n : ℕ) : ∀ᵐ f ∂μ n, Continuous (fun t ↦ X n t f) :=
      ae_of_all _ fun f ↦ f.continuous.comp
        (continuous_const.prodMk (continuous_const.add continuous_id))
    have hM (n : ℕ) (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
        Integrable (fun f ↦ (X n s f-X n t f)^8) (μ n) ∧
          (∫ f, (X n s f-X n t f)^8 ∂μ n) ≤ C*dist s t^4 := by
      have he : dist ((i.2:ℝ)+s) ((i.2:ℝ)+t) = dist s t := by
        simp only [Real.dist_eq,add_sub_add_left_eq_sub]
      simpa only [X,he] using hMoment n i.1 ((i.2:ℝ)+s) ((i.2:ℝ)+t)
    obtain ⟨δ,hδ,hProb⟩ := uniform_modulus_unitInterval_of_eighthMoment μ X hCont hC hM η hη ε hε
    refine ⟨δ,hδ,fun n ↦ (measure_mono ?_).trans (hProb n)⟩
    rintro f ⟨u,v,hUV,hBad⟩
    exact ⟨u.val,u.property,v.val,v.property,hUV,hBad⟩

private theorem eval_measure_tight_of_finset_weakLimit {D : Type*} [TopologicalSpace D]
    [LocallyCompactSpace D] [SecondCountableTopology D]
    {μ : ℕ → ProbabilityMeasure C(D,ℝ)} {ν : ProbabilityMeasure C(D,ℝ)}
    (hFDD : ∀ S : Finset D,
      Tendsto (fun n ↦ (μ n).map (fun f ↦ S.restrict (⇑f))) atTop
        (𝓝 (ν.map (fun f ↦ S.restrict (⇑f)))))
    (x : D) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ n, (μ n : Measure C(D,ℝ)) {f | B < |f x|} ≤ ε := by
  classical
  let S : Finset D := {x}
  let y : S := ⟨x,Finset.mem_singleton_self _⟩
  let e (f : C(D,ℝ)) : S → ℝ := S.restrict (⇑f)
  let ev (f : C(D,ℝ)) := f x
  let π (g : S → ℝ) := g y
  have me : Measurable e := S.measurable_restrict.comp (Measurable.of_eval ContinuousMap.measurable_eval)
  have mπ : Measurable π := measurable_pi_apply y
  have mev : Measurable ev := ContinuousMap.measurable_eval x
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n ↦ (μ n).map e) (ν.map e) (hFDD S)
    (f := π) (continuous_apply y)
  have he (p : ProbabilityMeasure C(D,ℝ)) :
      (p.map e).map π = p.map ev := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((p : Measure C(D,ℝ)).map e).map π = (p : Measure C(D,ℝ)).map ev
    rw [Measure.map_map mπ me]
    rfl
  have hEval : Tendsto (fun n ↦ (μ n).map ev) atTop (𝓝 (ν.map ev)) := by
    simpa only [he] using h
  let Q (n : ℕ) : ProbabilityMeasure ℝ := (μ n).map ev
  have hCpt : IsCompact (closure (range Q)) := hEval.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) hEval.isCompact_insert_range.isClosed)
  have hT : IsTightMeasureSet (range fun n ↦ (Q n : Measure ℝ)) := by
    have heQ : {(p : Measure ℝ) | ∃ q ∈ range Q, (q : Measure ℝ) = p} =
        range fun n ↦ (Q n : Measure ℝ) := by
      ext p
      constructor
      · rintro ⟨q,⟨n,rfl⟩,rfl⟩
        exact mem_range_self n
      · rintro ⟨n,rfl⟩
        exact ⟨Q n,mem_range_self n,rfl⟩
    rw [← heQ]
    exact isTightMeasureSet_of_isCompact_closure hCpt
  obtain ⟨B,hB⟩ := ((tendsto_measure_norm_gt_of_isTightMeasureSet hT).eventually_lt_const hε).exists
  refine ⟨B,fun n ↦ ?_⟩
  have hP := (le_iSup_of_le (Q n : Measure ℝ) (le_iSup_of_le (mem_range_self n) le_rfl)).trans hB.le
  change (μ n : Measure C(D,ℝ)).map ev {z | B < ‖z‖} ≤ ε at hP
  rw [Measure.map_apply mev (measurableSet_lt measurable_const continuous_norm.measurable)] at hP
  simpa only [Set.preimage_ofPred_eq,Real.norm_eq_abs] using hP

/-- Finite-dimensional convergence and rankwise eighth increment bounds
give compact-open weak convergence of a fixed finite collection of lines. -/
theorem tendsto_rankedPaths_of_eighthMoment_of_finset_weakLimit {d : ℕ}
    {μ : ℕ → ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ)}
    {ν : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ)}
    {C : ℝ} (hC : 0 ≤ C)
    (hMoment : ∀ n (i : Fin (d+1)) (s t : ℝ),
      Integrable (fun f : C(Fin (d+1) × ℝ,ℝ) ↦ (f (i,s)-f (i,t))^8) (μ n : Measure _) ∧
        (∫ f : C(Fin (d+1) × ℝ,ℝ), (f (i,s)-f (i,t))^8 ∂(μ n : Measure _)) ≤ C*dist s t^4)
    (hFDD : ∀ S : Finset (Fin (d+1) × ℝ),
      Tendsto (fun n ↦ (μ n).map (fun f ↦ S.restrict (⇑f))) atTop
        (𝓝 (ν.map (fun f ↦ S.restrict (⇑f))))) : Tendsto μ atTop (𝓝 ν) := by
  have hPoint (x : Fin (d+1) × ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ B : ℝ, ∀ n, (μ n : Measure C(Fin (d+1) × ℝ,ℝ)) {f | B < |f x|} ≤ ε :=
    eval_measure_tight_of_finset_weakLimit (μ := μ) (ν := ν) hFDD x ε hε
  let M (n : ℕ) : Measure C(Fin (d+1) × ℝ,ℝ) := (μ n).toMeasure
  have hT : IsTightMeasureSet (range M) := by
    apply isTightMeasureSet_rankedPaths_of_eighthMoment (d := d) M (C := C)
    · intro x ε hε
      exact hPoint x ε hε
    · exact hC
    · intro n i s t
      exact hMoment n i s t
  exact tendsto_pathLaw_of_isTightMeasureSet_of_map_finset_tendsto (μ := μ) (ν := ν) hT hFDD

end HalfSpaceKPZ.Polymer
