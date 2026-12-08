import SixVertexJams.InsertionGeometry

/-!
# The ice configuration produced by insertion

Occupied north edges consist of the retained ranks and the new
rank-zero path. Cumulative ice conservation reconstructs the horizontal
edges, including the edges that cross into the added right column.
-/

namespace SixVertexJams.Deletion

open scoped BigOperators

theorem occupied_eq_coordinates {N : ℕ} (σ : Configuration N) :
    (Configuration.pathCoordinatesEquiv N σ).occupied = σ.val.occupiedColumns := by
  have h := PathRows.pathCoordinates_pathRows σ.pathRows
  exact congrArg PathRows.occupied h

namespace Extension

def enlarged {N : ℕ} (E : Extension N) : Configuration (N + 1) :=
  (configurationEquiv N).symm E

@[simp] theorem coordinates_enlarged {N : ℕ} (E : Extension N) :
    Configuration.pathCoordinatesEquiv (N + 1) E.enlarged = E.insert :=
  (Configuration.pathCoordinatesEquiv (N + 1)).apply_symm_apply _

@[simp] theorem coordinates_baseConfiguration {N : ℕ} (E : Extension N) :
    Configuration.pathCoordinatesEquiv N E.baseConfiguration = E.base :=
  (Configuration.pathCoordinatesEquiv N).apply_symm_apply _

/-- There is no overlap between the inserted north edge and an already
occupied north edge of the old grid. -/
theorem outer_not_mem {N : ℕ} (E : Extension N) (k : Fin (N + 1)) :
    E.outer k ∉ (E.base.occupied k).image Fin.castSucc := by
  intro hm
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
  rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
  have hlt := E.insert.strictAnti_column k.succ
    (show (⟨0, Nat.succ_pos k.val⟩ : Fin k.succ.val) < j.succ from Nat.zero_lt_succ j.val)
  change (E.base.column k j).castSucc < E.outer k at hlt
  exact hlt.ne he

theorem occupied_enlarged {N : ℕ} (E : Extension N) (k : Fin (N + 1)) :
    E.enlarged.val.occupiedColumns k.succ =
      Insert.insert (E.outer k) ((E.baseConfiguration.val.occupiedColumns k).image Fin.castSucc) := by
  rw [← occupied_eq_coordinates E.enlarged, ← occupied_eq_coordinates E.baseConfiguration,
    E.coordinates_enlarged, E.coordinates_baseConfiguration]
  apply Finset.ext
  intro col
  simp only [PathCoordinates.occupied, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Extension.insert]
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.cases with
    | zero => exact Or.inl hj.symm
    | succ j => exact Or.inr ⟨E.base.column k j, ⟨j,rfl⟩,hj⟩
  · rintro (rfl | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨⟨0, Nat.succ_pos k.val⟩, rfl⟩
    · exact ⟨j.succ, rfl⟩

theorem vertical_enlarged_base {N : ℕ} (E : Extension N) (k : Fin (N + 1)) (c : Fin N) :
    E.enlarged.val.vertical k.succ c.castSucc =
      (E.baseConfiguration.val.vertical k c || decide (E.outer k = c.castSucc)) := by
  have h : E.enlarged.val.vertical k.succ c.castSucc = true ↔
      E.outer k = c.castSucc ∨ E.baseConfiguration.val.vertical k c = true := by
    rw [← Edges.mem_occupiedColumns, occupied_enlarged, Finset.mem_insert]
    simp only [Finset.mem_image, Fin.castSucc_inj, exists_eq_right, Edges.mem_occupiedColumns]
    rw [eq_comm]
  have hBool : (E.baseConfiguration.val.vertical k c ||
      decide (E.outer k = c.castSucc)) = true ↔
      E.outer k = c.castSucc ∨ E.baseConfiguration.val.vertical k c = true := by
    simp [or_comm]
  exact Bool.eq_iff_iff.mpr (h.trans hBool.symm)

theorem vertical_enlarged_right {N : ℕ} (E : Extension N) (k : Fin (N + 1)) :
    E.enlarged.val.vertical k.succ (Fin.last N) = decide (E.outer k = Fin.last N) := by
  have h : E.enlarged.val.vertical k.succ (Fin.last N) = true ↔ E.outer k = Fin.last N := by
    rw [← Edges.mem_occupiedColumns, occupied_enlarged, Finset.mem_insert]
    have hn : Fin.last N ∉ (E.baseConfiguration.val.occupiedColumns k).image Fin.castSucc := by
      rintro hm
      obtain ⟨a, _, h⟩ := Finset.mem_image.mp hm
      exact Fin.castSucc_ne_last a h
    simp [hn, eq_comm]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using h

private theorem prefixCount_image_castSucc {N : ℕ} (S : Finset (Fin N)) (c : Fin (N + 1)) :
    prefixCount (S.image Fin.castSucc) c.castSucc = prefixCount S c := by
  unfold prefixCount
  have he : (S.image Fin.castSucc).filter (fun j => j.val < c.castSucc.val) =
      (S.filter fun j => j.val < c.val).image Fin.castSucc := by
    ext j
    constructor
    · rintro hj
      obtain ⟨hm, hj⟩ := Finset.mem_filter.mp hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hj⟩)
    · rintro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  rw [he, Finset.card_image_of_injective _ (Fin.castSucc_injective N)]

theorem prefixCount_enlarged {N : ℕ} (E : Extension N) (k c : Fin (N + 1)) :
    prefixCount (E.enlarged.val.occupiedColumns k.succ) c.castSucc =
      prefixCount (E.baseConfiguration.val.occupiedColumns k) c +
        (if (E.outer k).val < c.val then 1 else 0) := by
  let S := (E.baseConfiguration.val.occupiedColumns k).image Fin.castSucc
  have hOld : prefixCount S c.castSucc =
      prefixCount (E.baseConfiguration.val.occupiedColumns k) c :=
    prefixCount_image_castSucc _ _
  have hNew : E.outer k ∉ S := by
    unfold S
    rw [← occupied_eq_coordinates E.baseConfiguration, E.coordinates_baseConfiguration]
    exact E.outer_not_mem k
  rw [occupied_enlarged, ← hOld]
  change prefixCount (Insert.insert (E.outer k) S) c.castSucc = _
  unfold prefixCount
  rw [Finset.filter_insert]
  by_cases h : (E.outer k).val < c.val
  · have h' : (E.outer k).val < c.castSucc.val := h
    have hnf : E.outer k ∉ S.filter (fun j => j.val < c.castSucc.val) :=
      fun hm => hNew (Finset.mem_filter.mp hm).1
    rw [if_pos h', if_pos h]
    exact Finset.card_insert_of_notMem hnf
  · have h' : ¬(E.outer k).val < c.castSucc.val := h
    rw [if_neg h', if_neg h, add_zero]

/-- Horizontal edges in the bulk are the old horizontal edges plus the
crossings of the inserted path. -/
theorem horizontal_enlarged_base {N : ℕ} (E : Extension N) (r : Fin N) (c : Fin (N + 1)) :
    E.enlarged.val.horizontal r.succ c.castSucc =
      (E.baseConfiguration.val.horizontal r c ||
        decide ((E.outer r.castSucc).val < c.val ∧ c.val ≤ (E.outer r.succ).val)) := by
  have hBig := E.enlarged.prop.prefix_balance r.succ c.castSucc
  have hSmall := E.baseConfiguration.prop.prefix_balance r c
  have hIndex : r.succ.castSucc = r.castSucc.succ := rfl
  rw [hIndex, E.prefixCount_enlarged, E.prefixCount_enlarged] at hBig
  have hMono : (E.outer r.castSucc).val ≤ (E.outer r.succ).val :=
    E.monotone_outer (show r.castSucc ≤ r.succ from Nat.le_succ _)
  let probe := decide ((E.outer r.castSucc).val < c.val ∧ c.val ≤ (E.outer r.succ).val)
  have hProbe : (if (E.outer r.castSucc).val < c.val then 1 else 0) =
      (if (E.outer r.succ).val < c.val then 1 else 0) + probe.toNat := by
    rcases lt_or_ge (E.outer r.castSucc).val c.val with hIn | hIn <;>
      rcases lt_or_ge (E.outer r.succ).val c.val with hOut | hOut <;>
      simp [probe, Bool.toNat, hIn, hOut, not_lt_of_ge, not_le_of_gt]
    all_goals omega
  have hCount : (E.enlarged.val.horizontal r.succ c.castSucc).toNat =
      (E.baseConfiguration.val.horizontal r c).toNat + probe.toNat := by omega
  change _ = (_ || probe)
  cases hNew : E.enlarged.val.horizontal r.succ c.castSucc <;>
    cases hOld : E.baseConfiguration.val.horizontal r c <;>
    cases hp : probe <;> simp_all [Bool.toNat]

theorem enlarged_outer_eq {N : ℕ} (E : Extension N) (r : Fin (N + 1)) :
    Probe.outerColumn E.enlarged r = E.outer r := by
  rw [pathRows_column_eq, E.coordinates_enlarged]
  rfl

theorem enlarged_bottomExit_eq {N : ℕ} (E : Extension N) :
    BoundaryTransform.bottomExit E.enlarged = (E.outer 0).val + 1 := by
  rw [BoundaryTransform.bottomExit, enlarged_outer_eq]

/-- The bulk vertex is the bitwise union of the old vertex with the
rank-zero segment, even for a trace already in the extra column. -/
theorem occupation_enlarged_base {N : ℕ} (E : Extension N) (r c : Fin N) :
    E.enlarged.val.occupation r.succ c.castSucc =
    Probe.merge (E.baseConfiguration.val.occupation r c)
      (oldSegmentVertex (E.outer r.castSucc) (E.outer r.succ) c.castSucc).occupation := by
  rw [oldSegment_occupation (E.monotone_outer (Nat.le_succ r.val))]
  have hr : r.castSucc.succ = r.succ.castSucc := rfl
  have hc : c.succ.castSucc = c.castSucc.succ := rfl
  unfold Edges.occupation Probe.merge
  simp only [← hr, ← hc, E.horizontal_enlarged_base, E.vertical_enlarged_base]
  congr 3 <;> try rfl
  · apply propext
    exact eq_comm
  · apply propext
    change ((E.outer r.castSucc).val < c.val + 1 ∧ c.val + 1 ≤ (E.outer r.succ).val) ↔
        ((E.outer r.castSucc).val ≤ c.val ∧ c.val < (E.outer r.succ).val)
    omega
  · apply propext
    exact eq_comm

theorem trace_occupation_eq {N : ℕ} (E : Extension N) (h : (E.outer 0).val < N)
    (r c : Fin N) :
    ((E.trace h).walk.occupation (E.trace h).offset r c) =
      (oldSegmentVertex (E.outer r.castSucc) (E.outer r.succ) c.castSucc).occupation := by
  rw [oldSegment_occupation (E.monotone_outer (Nat.le_succ r.val))]
  unfold Probe.Walk.occupation
  simp only [Trace.shifted_column, Extension.trace]
  congr 2 <;> apply propext
  · change ((E.outer r.castSucc).val + (1 : ℤ) < c.val + 1 ∧
      (c.val : ℤ) + 1 ≤ (E.outer r.succ).val + 1) ↔
      ((E.outer r.castSucc).val < c.val ∧ c.val ≤ (E.outer r.succ).val)
    omega
  · rw [Fin.ext_iff]
    change ((E.outer r.castSucc).val + (1 : ℤ) = c.val + 1) ↔
      (c.val = (E.outer r.castSucc).val)
    omega
  · change ((E.outer r.castSucc).val + (1 : ℤ) ≤ c.val + 1 ∧
      (c.val : ℤ) + 1 < (E.outer r.succ).val + 1) ↔
      ((E.outer r.castSucc).val ≤ c.val ∧ c.val < (E.outer r.succ).val)
    omega
  · rw [Fin.ext_iff]
    change ((E.outer r.succ).val + (1 : ℤ) = c.val + 1) ↔
      (c.val = (E.outer r.succ).val)
    omega

theorem occupation_enlarged_right {N : ℕ} (E : Extension N) (r : Fin N) :
    E.enlarged.val.occupation r.succ (Fin.last N) =
    if E.outer r.castSucc = Fin.last N then Vertex.vertical.occupation
    else if E.outer r.succ = Fin.last N then Vertex.westToNorth.occupation
    else Vertex.empty.occupation := by
  have hCut : (Fin.last N).castSucc = (Fin.last N : Fin (N + 1)).castSucc := rfl
  have hCol : ((Fin.last N : Fin (N + 1)).castSucc).val = N := rfl
  have hr : r.castSucc.succ = r.succ.castSucc := rfl
  have hEast : E.enlarged.val.horizontal r.succ (Fin.last N).succ = false :=
    E.enlarged.prop.east r.succ
  unfold Edges.occupation
  rw [hCut, ← hr, E.horizontal_enlarged_base, E.baseConfiguration.prop.east,
    E.vertical_enlarged_right, E.vertical_enlarged_right, hEast]
  have hIn (x : Fin (N + 1)) : x.val < N ↔ x ≠ Fin.last N := by
    constructor
    · rintro h rfl
      exact (lt_irrefl N) h
    · intro h
      have hx := x.isLt
      have hn : x.val ≠ N := fun he => h (Fin.ext he)
      omega
  have hOut (x : Fin (N + 1)) : N ≤ x.val ↔ x = Fin.last N := by
    constructor
    · intro h
      apply Fin.ext
      have hx := x.isLt
      change x.val = N
      omega
    · rintro rfl
      exact le_rfl
  have hMono : E.outer r.castSucc ≤ E.outer r.succ := E.monotone_outer (Nat.le_succ r.val)
  simp only [Fin.val_last, hOut, hIn, Bool.false_or]
  by_cases hi : E.outer r.castSucc = Fin.last N
  · have ho : E.outer r.succ = Fin.last N := le_antisymm (Fin.le_last _) (hi ▸ hMono)
    simp [hi, ho, Vertex.occupation]
  · by_cases ho : E.outer r.succ = Fin.last N <;> simp [hi, ho, Vertex.occupation]

end Extension

end SixVertexJams.Deletion
