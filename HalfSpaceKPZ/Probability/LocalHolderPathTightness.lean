module

public import HalfSpaceKPZ.Polymer.CompactOpenChartTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Compact-open tightness from eventual stochastic Hölder bounds -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

private def realUnitPathChart (q : ℚ) : C(Icc (0:ℝ) 1,ℝ) :=
  ⟨fun u ↦ (q:ℝ)+(u:ℝ),continuous_const.add continuous_subtypeVal⟩

private theorem injective_realUnitPathChart (q : ℚ) : Function.Injective (realUnitPathChart q) :=
  fun _ _ h ↦ Subtype.ext (add_left_cancel h)

private theorem exists_realUnitPathChart_mem_nhds (x : ℝ) : ∃ q, range (realUnitPathChart q) ∈ 𝓝 x := by
  obtain ⟨q,h₀,h₁⟩ := exists_rat_btwn (x := x-1) (y := x) (by linarith)
  have hx : x ∈ Ioo (q:ℝ) ((q:ℝ)+1) := ⟨h₁,by linarith only [h₀]⟩
  refine ⟨q,mem_of_superset (isOpen_Ioo.mem_nhds hx) ?_⟩
  intro y hy
  refine ⟨⟨y-(q:ℝ),⟨by linarith only [hy.1],by linarith only [hy.2]⟩⟩,?_⟩
  change (q:ℝ)+(y-(q:ℝ)) = y
  ring

/-- Failure of a prescribed unit-window Hölder estimate is an open event
on the compact-open path space. -/
theorem isOpen_continuousPath_unit_holder_bad (a α K : ℝ) :
    IsOpen {f : C(ℝ,ℝ) | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
      K*dist s u^α < dist (f (a+s)) (f (a+u))} := by
  have e : {f : C(ℝ,ℝ) | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
       K*dist s u^α < dist (f (a+s)) (f (a+u))} =
      ⋃ s : Icc (0:ℝ) 1, ⋃ u : Icc (0:ℝ) 1,
      {f : C(ℝ,ℝ) | K*dist (s:ℝ) (u:ℝ)^α < dist (f (a+s)) (f (a+u))} := by
    ext f
    simp only [mem_ofPred_eq,mem_iUnion,Subtype.exists,exists_prop]
  rw [e]
  apply isOpen_iUnion
  intro s
  apply isOpen_iUnion
  intro u
  exact isOpen_lt continuous_const ((continuous_eval_const _).dist (continuous_eval_const _))

/-- For continuous real paths, eventual Hölder bounds in probability on all
unit windows and pointwise tightness give compact-open tightness. -/
theorem isTightMeasureSet_continuousPath_of_eventually_unit_holder
    (μ : ℕ → ProbabilityMeasure C(ℝ,ℝ))
    (hPoint : ∀ x : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : ℝ, ∀ n,
      (μ n).toMeasure {f | B < |f x|} ≤ ε)
    (hHolder : ∀ (a : ℝ) (ε : ℝ≥0∞), 0 < ε →
      ∃ α K : ℝ, 0 < α ∧ 0 ≤ K ∧ ∀ᶠ n in atTop,
        (μ n).toMeasure {f | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
          K*dist s t^α < dist (f (a+s)) (f (a+t))} ≤ ε) :
    IsTightMeasureSet (range fun n ↦ (μ n).toMeasure) := by
  have h := Polymer.isTightMeasureSet_range_map_continuousMap_of_chart_moduli realUnitPathChart
    injective_realUnitPathChart exists_realUnitPathChart_mem_nhds (fun n ↦ (μ n).toMeasure)
    (fun _ ↦ id) (fun _ ↦ measurable_id) hPoint ?_
  · simpa only [Measure.map_id] using h
  · intro q η hη ε hε
    obtain ⟨α,K,hα,hK,hev⟩ := hHolder (q:ℝ) ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    have hSmall : Tendsto (fun d : ℝ ↦ K*d^α) (𝓝 0) (𝓝 0) := by
      simpa only [zero_rpow hα.ne',mul_zero] using
        ((continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.const_mul K)
    obtain ⟨d,hD,hBd⟩ := Metric.mem_nhds_iff.mp (hSmall (Iio_mem_nhds hη))
    let U := Icc (0:ℝ) 1
    have hOne (i : Fin N) : ∃ K : Set C(ℝ,ℝ), IsCompact K ∧ (μ i.val).toMeasure Kᶜ ≤ ε := by
      obtain ⟨K,hK,hB⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (μ i.val).toMeasure)) ε hε
      exact ⟨K,hK,hB _ (mem_singleton _)⟩
    choose J hJ hMass using hOne
    let CK := ⋃ i, J i
    have cCK : IsCompact CK := isCompact_iUnion hJ
    have cU : IsCompact (univ : Set U) := isCompact_univ
    let R (f : C(ℝ,ℝ)) : C(U,ℝ) := f.comp (realUnitPathChart q)
    have cR : Continuous R := ContinuousMap.continuous_precomp _
    let V (f : C(U,ℝ) × U) := f.1 f.2
    have cV : Continuous V := continuous_fst.eval continuous_snd
    have hUC := ((cCK.image cR).prod cU).uniformContinuousOn_of_continuous cV.continuousOn
    obtain ⟨e,he,hE⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
    let δ := min d e
    have hδ : 0 < δ := lt_min hD he
    refine ⟨δ,hδ,fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · refine (measure_mono ?_).trans (hN n hn)
      rintro f ⟨u,v,huv,huv'⟩
      have hUv : dist (u:ℝ) (v:ℝ) < d := huv.trans_le (min_le_left _ _)
      have hb : K*dist (u:ℝ) (v:ℝ)^α < η := hBd (by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
        exact hUv)
      refine ⟨u.val,u.property,v.val,v.property,hb.trans ?_⟩
      rwa [Real.dist_eq]
    · let i : Fin N := ⟨n,lt_of_not_ge hn⟩
      refine (measure_mono ?_).trans (hMass i)
      rintro f ⟨u,v,huv,huv'⟩ hf
      have hF : f ∈ CK := mem_iUnion.mpr ⟨i,hf⟩
      have hClose : dist (R f,u) (R f,v) < e := by
        rw [Prod.dist_eq,max_lt_iff,dist_self]
        exact ⟨he,huv.trans_le (min_le_right _ _)⟩
      have hV := hE (x := (R f,u)) ⟨mem_image_of_mem _ hF,mem_univ _⟩
        (y := (R f,v)) ⟨mem_image_of_mem _ hF,mem_univ _⟩ hClose
      exact (not_lt_of_ge (le_of_lt hV)) (show η < dist (V (R f,u)) (V (R f,v)) by rwa [Real.dist_eq])

end HalfSpaceKPZ
