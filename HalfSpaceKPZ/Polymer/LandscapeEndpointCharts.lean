module

public import HalfSpaceKPZ.Polymer.LandscapeCompactBoxModulus

/-! # A countable compact chart cover of the directed endpoint domain -/

noncomputable section

public section

open Filter MeasureTheory Real Set TopologicalSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- An affine compact box with positive side lengths at most one and with
the earlier and later time intervals strictly separated. -/
structure LandscapeEndpointChart where
  lower : Fin 4 → ℝ
  width : Fin 4 → ℝ
  width_pos : ∀ i, 0 < width i
  width_le : ∀ i, width i ≤ 1
  time_separated : lower 1+width 1 < lower 3

/-- The chart as a continuous map from the unit cube. -/
@[expose] def LandscapeEndpointChart.point (b : LandscapeEndpointChart) :
    C(UnitCube (Fin 4), SHEEndpointDomain univ) :=
  ⟨landscapeEndpointBox b.lower b.width (fun i => ⟨(b.width_pos i).le,b.width_le i⟩) b.time_separated,
    by
      let F (i : Fin 4) (u : UnitCube (Fin 4)) := b.lower i+b.width i*(u i:ℝ)
      have h (i : Fin 4) : Continuous (F i) :=
        continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i)))
      exact ((h 0).prodMk (h 1) |>.prodMk ((h 2).prodMk (h 3))).subtype_mk _⟩

private def endpointCoordinate (e : SHEEndpointDomain univ) : Fin 4 → ℝ :=
  ![e.val.1.1,e.val.1.2,e.val.2.1,e.val.2.2]

private theorem continuous_endpointCoordinate (i : Fin 4) :
    Continuous (fun e : SHEEndpointDomain univ => endpointCoordinate e i) := by
  fin_cases i
  · exact continuous_subtypeVal.fst.fst
  · exact continuous_subtypeVal.fst.snd
  · exact continuous_subtypeVal.snd.fst
  · exact continuous_subtypeVal.snd.snd

private theorem endpointCoordinate_injective : Function.Injective endpointCoordinate := by
  intro e f h
  apply Subtype.ext
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1))
    (Prod.ext (congrFun h 2) (congrFun h 3))

private theorem endpointCoordinate_chartPoint (b : LandscapeEndpointChart)
    (u : UnitCube (Fin 4)) (i : Fin 4) :
    endpointCoordinate (b.point u) i = b.lower i+b.width i*(u i:ℝ) := by
  fin_cases i <;> rfl

theorem LandscapeEndpointChart.injective_point (b : LandscapeEndpointChart) :
    Function.Injective b.point := by
  intro u v h
  funext i
  apply Subtype.ext
  have he := congrArg (fun e : SHEEndpointDomain univ => endpointCoordinate e i) h
  rw [endpointCoordinate_chartPoint,endpointCoordinate_chartPoint] at he
  exact mul_left_cancel₀ (b.width_pos i).ne' (add_left_cancel he)

private theorem mem_range_chartPoint {b : LandscapeEndpointChart} {e : SHEEndpointDomain univ}
    (h : ∀ i, endpointCoordinate e i ∈ Icc (b.lower i) (b.lower i+b.width i)) :
    e ∈ range b.point := by
  let u (i : Fin 4) : Icc (0:ℝ) 1 :=
    ⟨(endpointCoordinate e i-b.lower i)/b.width i, by
      refine ⟨div_nonneg (sub_nonneg.mpr (h i).1) (b.width_pos i).le,
        (div_le_one (b.width_pos i)).mpr ?_⟩
      linarith [(h i).2]⟩
  refine ⟨u,endpointCoordinate_injective ?_⟩
  funext i
  rw [endpointCoordinate_chartPoint]
  change b.lower i+b.width i*((endpointCoordinate e i-b.lower i)/b.width i) =
    endpointCoordinate e i
  field_simp [(b.width_pos i).ne']
  ring

/-- Each endpoint lies in the interior of one compact affine chart. -/
theorem exists_landscapeEndpointChart_mem_nhds (e : SHEEndpointDomain univ) :
    ∃ b : LandscapeEndpointChart, range b.point ∈ 𝓝 e := by
  let d := e.val.2.2-e.val.1.2
  have hd : 0 < d := sub_pos.mpr e.property.2.2
  let δ := min (1/4:ℝ) (d/4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/4 := min_le_left _ _
  have hδ₂ : δ ≤ d/4 := min_le_right _ _
  let b : LandscapeEndpointChart :=
    ⟨fun i => endpointCoordinate e i-δ,fun _ => 2*δ,
      fun _ => by positivity,fun _ => by linarith,
      by
        change e.val.1.2-δ+2*δ < e.val.2.2-δ
        unfold d at hδ₂
        linarith⟩
  let V := ⋂ i : Fin 4, (fun e' : SHEEndpointDomain univ => endpointCoordinate e' i) ⁻¹'
    Ioo (endpointCoordinate e i-δ) (endpointCoordinate e i+δ)
  have hOpen : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_endpointCoordinate i)
  have he : e ∈ V := mem_iInter.mpr fun i => ⟨by linarith,by linarith⟩
  refine ⟨b,mem_of_superset (hOpen.mem_nhds he) ?_⟩
  intro e' he'
  apply mem_range_chartPoint
  intro i
  have h := mem_iInter.mp he' i
  change endpointCoordinate e i-δ < endpointCoordinate e' i ∧
    endpointCoordinate e' i < endpointCoordinate e i+δ at h
  change endpointCoordinate e i-δ ≤ endpointCoordinate e' i ∧
    endpointCoordinate e' i ≤ endpointCoordinate e i-δ+2*δ
  exact ⟨h.1.le,by linarith [h.2]⟩

/-- The endpoint domain admits a countable cover by neighborhoods from
compact affine charts. -/
theorem exists_countable_landscapeEndpointChart_cover :
    ∃ B : Set LandscapeEndpointChart, B.Countable ∧
      ∀ e : SHEEndpointDomain univ, ∃ b ∈ B, range b.point ∈ 𝓝 e := by
  let V (b : LandscapeEndpointChart) := interior (range b.point)
  obtain ⟨B,hB,hCover⟩ := isOpen_iUnion_countable V fun b => isOpen_interior
  refine ⟨B,hB,?_⟩
  intro e
  obtain ⟨b,hb⟩ := exists_landscapeEndpointChart_mem_nhds e
  have he : e ∈ ⋃ b', V b' := mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr hb⟩
  rw [← hCover] at he
  obtain ⟨b',he'⟩ := mem_iUnion.mp he
  obtain ⟨hb',hm⟩ := mem_iUnion.mp he'
  exact ⟨b',hb',mem_interior_iff_mem_nhds.mp hm⟩

end HalfSpaceKPZ.Polymer
