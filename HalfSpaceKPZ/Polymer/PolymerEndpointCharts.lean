module

public import HalfSpaceKPZ.Polymer.JointPolymerSheetLimit
public import HalfSpaceKPZ.Polymer.LandscapeEndpointCharts

/-! # Compact endpoint charts on the line and half-line -/

noncomputable section
public section

open Filter Set TopologicalSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- A box contained in the spatial domain, with the two times separated. -/
abbrev PolymerEndpointChart (kind : WalkKind) :=
  {b : LandscapeEndpointChart // kind = .full ∨ (0 ≤ b.lower 0 ∧ 0 ≤ b.lower 2)}

instance (kind : WalkKind) : Nonempty (PolymerSheetEndpoint kind) :=
  ⟨⟨((0,0),(0,1)),by cases kind <;> simp [polymerSheetSpatialDomain],
    by cases kind <;> simp [polymerSheetSpatialDomain],zero_lt_one⟩⟩

private def forgetSpatialDomain (kind : WalkKind) :
    C(PolymerSheetEndpoint kind, SHEEndpointDomain univ) :=
  ⟨fun e ↦ ⟨e.val,mem_univ _,mem_univ _,e.property.2.2⟩,continuous_subtypeVal.subtype_mk _⟩

/-- The affine chart on the boundary-dependent endpoint domain. -/
@[expose] def PolymerEndpointChart.point {kind : WalkKind} (b : PolymerEndpointChart kind) :
    C(UnitCube (Fin 4), PolymerSheetEndpoint kind) := by
  let F := fun u : UnitCube (Fin 4) ↦ (b.val.point u).val
  have hPos (u : UnitCube (Fin 4)) (i : Fin 4) (hi : 0 ≤ b.val.lower i) :
      0 ≤ b.val.lower i + b.val.width i*(u i:ℝ) :=
    add_nonneg hi (mul_nonneg (b.val.width_pos i).le (u i).property.1)
  have hDom (i : Fin 4) (hi : i = 0 ∨ i = 2) (u : UnitCube (Fin 4)) :
      b.val.lower i + b.val.width i*(u i:ℝ) ∈ polymerSheetSpatialDomain kind := by
    rcases b.property with rfl|⟨hp,hq⟩
    · exact mem_univ _
    · have h := hPos u i (by rcases hi with rfl|rfl <;> assumption)
      cases kind
      · exact mem_univ _
      · exact h
      · exact h
  exact ⟨fun u ↦ ⟨F u,hDom 0 (Or.inl rfl) u,hDom 2 (Or.inr rfl) u,
    (b.val.point u).property.2.2⟩,(continuous_subtypeVal.comp b.val.point.continuous).subtype_mk _⟩

theorem PolymerEndpointChart.injective_point {kind : WalkKind} (b : PolymerEndpointChart kind) :
    Function.Injective b.point := by
  intro u v h
  apply b.val.injective_point
  exact Subtype.ext (congrArg (fun e : PolymerSheetEndpoint kind ↦ e.val) h)

private def sheetCoordinate {kind : WalkKind} (e : PolymerSheetEndpoint kind) : Fin 4 → ℝ :=
  endpointCoordinate (forgetSpatialDomain kind e)

private theorem continuous_sheetCoordinate {kind : WalkKind} (i : Fin 4) :
    Continuous (fun e : PolymerSheetEndpoint kind ↦ sheetCoordinate e i) := by
  fin_cases i
  · exact continuous_subtypeVal.fst.fst
  · exact continuous_subtypeVal.fst.snd
  · exact continuous_subtypeVal.snd.fst
  · exact continuous_subtypeVal.snd.snd

private theorem exists_polymerEndpointChart_mem_nhds {kind : WalkKind} (e : PolymerSheetEndpoint kind) :
    ∃ b : PolymerEndpointChart kind, range (PolymerEndpointChart.point b) ∈ 𝓝 e := by
  let d := e.val.2.2-e.val.1.2
  have hd : 0 < d := sub_pos.mpr e.property.2.2
  let δ := min (1/4:ℝ) (d/4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/4 := min_le_left _ _
  have hδ₂ : δ ≤ d/4 := min_le_right _ _
  let wall (i : Fin 4) : Prop := kind ≠ .full ∧ (i = 0 ∨ i = 2)
  classical
  let a (i : Fin 4) : ℝ := if wall i then max 0 (sheetCoordinate e i-δ) else sheetCoordinate e i-δ
  let b (i : Fin 4) : ℝ := sheetCoordinate e i+δ
  have hx (e' : PolymerSheetEndpoint kind) (i : Fin 4) (hi : wall i) :
      0 ≤ sheetCoordinate e' i := by
    obtain ⟨hk,hc⟩ := hi
    rcases hc with rfl|rfl
    · cases kind
      · exact (hk rfl).elim
      · exact e'.property.1
      · exact e'.property.1
    · cases kind
      · exact (hk rfl).elim
      · exact e'.property.2.1
      · exact e'.property.2.1
  have hL (i : Fin 4) : sheetCoordinate e i-δ ≤ a i := by
    unfold a
    split
    · exact le_max_right ..
    · rfl
  have hW (i : Fin 4) : 0 < b i-a i := by
    unfold a b
    split
    · rename_i h
      rw [sub_pos,max_lt_iff]
      exact ⟨add_pos_of_nonneg_of_pos (hx e i h) hδ,by linarith⟩
    · linarith
  have hEq (i : Fin 4) (hi : i = 1 ∨ i = 3) : a i = sheetCoordinate e i-δ := by
    unfold a
    rcases hi with rfl|rfl <;> simp [wall]
  let B : LandscapeEndpointChart :=
    ⟨a,fun i ↦ b i-a i,hW,fun i ↦ by have := hL i; dsimp [b]; linarith,
      by
        rw [hEq 3 (Or.inr rfl)]
        change a 1+(e.val.1.2+δ-a 1) < e.val.2.2-δ
        unfold d at hδ₂
        linarith⟩
  have hB : kind = .full ∨ (0 ≤ B.lower 0 ∧ 0 ≤ B.lower 2) := by
    by_cases hk : kind = .full
    · exact Or.inl hk
    · exact Or.inr ⟨by simp [B,a,wall,hk],by simp [B,a,wall,hk]⟩
  let V := ⋂ i : Fin 4, (fun e' : PolymerSheetEndpoint kind ↦ sheetCoordinate e' i) ⁻¹'
    Ioo (sheetCoordinate e i-δ) (sheetCoordinate e i+δ)
  have hOpen : IsOpen V := isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (continuous_sheetCoordinate i)
  have he : e ∈ V := mem_iInter.mpr fun i ↦ ⟨by linarith,by linarith⟩
  refine ⟨⟨B,hB⟩,mem_of_superset (hOpen.mem_nhds he) ?_⟩
  intro e' he'
  have hRange : forgetSpatialDomain kind e' ∈ range B.point := by
    apply mem_range_chartPoint
    intro i
    have h := mem_iInter.mp he' i
    change sheetCoordinate e i-δ < sheetCoordinate e' i ∧ sheetCoordinate e' i < b i at h
    change a i ≤ sheetCoordinate e' i ∧ sheetCoordinate e' i ≤ a i+(b i-a i)
    refine ⟨?_,by linarith [h.2]⟩
    unfold a
    split
    · rename_i hw
      exact max_le (hx e' i hw) h.1.le
    · exact h.1.le
  obtain ⟨u,hu⟩ := hRange
  exact ⟨u,Subtype.ext (congrArg (fun e : SHEEndpointDomain univ ↦ e.val) hu)⟩

/-- A countable family of boxes covers the directed domain by chart neighborhoods. -/
theorem exists_countable_polymerEndpointChart_cover (kind : WalkKind) :
    ∃ B : Set (PolymerEndpointChart kind), B.Countable ∧
      ∀ e : PolymerSheetEndpoint kind, ∃ b ∈ B, range (PolymerEndpointChart.point b) ∈ 𝓝 e := by
  let V (b : PolymerEndpointChart kind) := interior (range (PolymerEndpointChart.point b))
  obtain ⟨B,hB,hCover⟩ := isOpen_iUnion_countable V fun b ↦ isOpen_interior
  refine ⟨B,hB,?_⟩
  intro e
  obtain ⟨b,hb⟩ := exists_polymerEndpointChart_mem_nhds e
  have he : e ∈ ⋃ b', V b' := mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr hb⟩
  rw [← hCover] at he
  obtain ⟨b',he'⟩ := mem_iUnion.mp he
  obtain ⟨hb',hm⟩ := mem_iUnion.mp he'
  exact ⟨b',hb',mem_interior_iff_mem_nhds.mp hm⟩

end HalfSpaceKPZ.Polymer
