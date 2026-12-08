import SixVertexJams.Resampling

open scoped BigOperators

namespace SixVertexJams.RowBridge

noncomputable section

private abbrev WeightedIndex (m n : ℕ) :=
  (Fin (m + 1) × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin n ⊕ Fin n))

private def weightedFactor {m n : ℕ} : WeightedIndex m n → Factor m n
  | .inl (j, t) => .step j t
  | .inr (.inl (j, t)) => .contact j t
  | .inr (.inr (.inl t)) => .lowerContact t
  | .inr (.inr (.inr t)) => .upperContact t

private def weightedFactorEmbedding (m n : ℕ) : WeightedIndex m n ↪ Factor m n :=
  ⟨weightedFactor, by
    rintro (⟨i, t⟩ | ⟨i, t⟩ | t | t) (⟨j, u⟩ | ⟨j, u⟩ | u | u) <;>
      simp [weightedFactor]⟩

private theorem lowerOrder_eq_one {m n B : ℕ} (W : Weights) (D : Data m n B)
    {x : Array m n B} (hx : Allowed 0 D x) (t : Fin (n + 1)) :
    factorWeight W 0 D (.lowerOrder t) x = 1 := by
  cases h : D.lower.orderAt t with
  | none => simp only [factorWeight, h]; rfl
  | some y =>
    have hAllow := hx (.lowerOrder t)
    change ∀ w : ℤ, D.lower.orderAt t = some w → w < column 0 (x (Fin.last m, t)) at hAllow
    have hlt := hAllow y h
    simp only [factorWeight, h]
    change contactPair 0 y (column 0 (x (Fin.last m, t))) = 1
    simp [contactPair, hlt]

private theorem upperOrder_eq_one {m n B : ℕ} (W : Weights) (D : Data m n B)
    {x : Array m n B} (hx : Allowed 0 D x) (t : Fin (n + 1)) :
    factorWeight W 0 D (.upperOrder t) x = 1 := by
  cases h : D.upper.orderAt t with
  | none => simp only [factorWeight, h]; rfl
  | some y =>
    have hAllow := hx (.upperOrder t)
    change ∀ w : ℤ, D.upper.orderAt t = some w → column 0 (x (0, t)) < w at hAllow
    have hlt := hAllow y h
    simp only [factorWeight, h]
    change contactPair 0 (column 0 (x (0, t))) y = 1
    simp [contactPair, hlt]

/-- A compatible bridge's indicators all equal one. Its weight consists
exactly of its steps and its three kinds of contact factors. -/
theorem weight_eq_products {m n B : ℕ} (W : Weights) (D : Data m n B)
    {x : Array m n B} (hx : Allowed 0 D x) :
    weight W 0 D x =
      (∏ p : Fin (m + 1) × Fin n, factorWeight W 0 D (.step p.1 p.2) x) *
      ((∏ p : Fin m × Fin n, factorWeight W 0 D (.contact p.1 p.2) x) *
       ((∏ t : Fin n, factorWeight W 0 D (.lowerContact t) x) *
        (∏ t : Fin n, factorWeight W 0 D (.upperContact t) x))) := by
  let E := weightedFactorEmbedding m n
  have h (k : Factor m n) (hk : k ∉ Finset.univ.map E) : factorWeight W 0 D k x = 1 := by
    have exclude (i : WeightedIndex m n) : k ≠ weightedFactor i := by
      intro hk'
      apply hk
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hk'.symm⟩
    cases k with
    | start j =>
      have hj : x (j, 0) = D.start j := hx (.start j)
      simp [factorWeight, hj]
    | finish j =>
      have hj : x (j, Fin.last n) = D.finish j := hx (.finish j)
      simp [factorWeight, hj]
    | step j t => exact False.elim (exclude (.inl (j, t)) rfl)
    | order j t =>
      have ho : x (j.succ, t) < x (j.castSucc, t) := hx (.order j t)
      have hcol : column 0 (x (j.succ, t)) < column 0 (x (j.castSucc, t)) := by
        simpa [column] using ho
      simp [factorWeight, contactPair, hcol]
    | contact j t => exact False.elim (exclude (.inr (.inl (j, t))) rfl)
    | lowerOrder t => exact lowerOrder_eq_one W D hx t
    | upperOrder t => exact upperOrder_eq_one W D hx t
    | lowerContact t => exact False.elim (exclude (.inr (.inr (.inl t))) rfl)
    | upperContact t => exact False.elim (exclude (.inr (.inr (.inr t))) rfl)
  unfold weight
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map E)) (fun k _ hk => h k hk),
    Finset.prod_map]
  simp [Fintype.prod_sum_type, E, weightedFactorEmbedding, weightedFactor]

end

end SixVertexJams.RowBridge

namespace SixVertexJams.Resampling

noncomputable section

/-- A location of a global step (and of a possible contact below the path
taking that step). -/
abbrev Slot (N : ℕ) := Σ s : Fin N, Fin s.val

namespace Slot

def before {N : ℕ} (p : Slot N) : Point N := ⟨p.1.castSucc, p.2⟩

def after {N : ℕ} (p : Slot N) : Point N := ⟨p.1.succ, p.2.castSucc⟩

def afterBelow {N : ℕ} (p : Slot N) : Point N := ⟨p.1.succ, p.2.succ⟩

end Slot

def read {N : ℕ} (P : PathCoordinates N) (p : Point N) : Fin N :=
  P.column p.1 p.2

def entryPoint {N : ℕ} (r : Fin N) : Point N := ⟨r.succ, Fin.last r.val⟩

def entryFactor {N : ℕ} (W : Weights) (P : PathCoordinates N) (r : Fin N) : ℝ :=
  W.straightRatio ^ (read P (entryPoint r)).val * W.turnRatio

def stepFactor {N : ℕ} (W : Weights) (P : PathCoordinates N) (p : Slot N) : ℝ :=
  rowWeight W ((read P p.after).val - (read P p.before).val)

def contactFactorAt {N : ℕ} (W : Weights) (P : PathCoordinates N) (p : Slot N) : ℝ :=
  if read P p.before = read P p.afterBelow then W.contactFactor else 1

theorem entryFactor_pos {N : ℕ} (W : Weights) (P : PathCoordinates N) (r : Fin N) :
    0 < entryFactor W P r :=
  mul_pos (pow_pos W.straightRatio_pos _) W.turnRatio_pos

theorem stepFactor_pos {N : ℕ} (W : Weights) (P : PathCoordinates N) (p : Slot N) :
    0 < stepFactor W P p := by
  unfold stepFactor
  cases (read P p.after).val - (read P p.before).val with
  | zero => exact W.straightRatio_pos
  | succ k => exact mul_pos (pow_pos W.turnRatio_pos _) (pow_pos W.straightRatio_pos _)

theorem contactFactorAt_pos {N : ℕ} (W : Weights) (P : PathCoordinates N) (p : Slot N) :
    0 < contactFactorAt W P p := by
  unfold contactFactorAt
  split_ifs
  · exact W.contactFactor_pos
  · exact zero_lt_one

theorem configuration_weight_eq_factors {N : ℕ} (W : Weights) (σ : Configuration N) :
    Configuration.weight W σ =
      W.a ^ (N * N) *
        (∏ r : Fin N, entryFactor W (Configuration.pathCoordinatesEquiv N σ) r) *
        (∏ p : Slot N, stepFactor W (Configuration.pathCoordinatesEquiv N σ) p) *
        (∏ p : Slot N, contactFactorAt W (Configuration.pathCoordinatesEquiv N σ) p) := by
  let P := Configuration.pathCoordinatesEquiv N σ
  have hcontact (r : Fin N) :
      (∏ j : Fin r.val, contactFactorAt W P ⟨r, j⟩) =
        W.contactFactor ^ (σ.pathRows.contactRanks r).card := by
    change (∏ j : Fin r.val,
      if σ.pathRows.pathColumn r.castSucc j = σ.pathRows.pathColumn r.succ j.succ then
        W.contactFactor else 1) = _
    rw [Finset.prod_ite (fun _ : Fin r.val => W.contactFactor) (fun _ => (1 : ℝ)),
      Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  have hnorm (r : Fin N) :
      (∏ c : Fin N, (σ.val.occupation r c).weight W) =
        W.a ^ N *
          (entryFactor W P r * (∏ j : Fin r.val, stepFactor W P ⟨r, j⟩)) *
          ∏ j : Fin r.val, contactFactorAt W P ⟨r, j⟩ := by
    have hscale (c : Fin N) :
        (σ.val.occupation r c).weight W = W.a * ((σ.val.occupation r c).weight W / W.a) := by
      field_simp [ne_of_gt W.a_pos]
    have hnorm' := σ.normalized_row_weight W r
    change (∏ c : Fin N, (σ.val.occupation r c).weight W / W.a) =
      (entryFactor W P r * ∏ j : Fin r.val, stepFactor W P ⟨r, j⟩) *
        W.contactFactor ^ (σ.pathRows.contactRanks r).card at hnorm'
    calc
      _ = ∏ c : Fin N, W.a * ((σ.val.occupation r c).weight W / W.a) :=
        Finset.prod_congr rfl fun c _ => hscale c
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hnorm', ← hcontact]
        ring
  unfold Configuration.weight
  rw [Fintype.prod_prod_type]
  simp_rw [hnorm]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← Fintype.prod_sigma']
  simp [P, mul_assoc]

private theorem slot_eq {N : ℕ} {p q : Slot N}
    (hs : p.1.val = q.1.val) (hj : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨s, j⟩
  rcases q with ⟨s', j'⟩
  obtain rfl := Fin.ext hs
  obtain rfl := Fin.ext hj
  rfl

namespace Block

def stepSlot {N m n : ℕ} (B : Block N m n) (j : Fin (m + 1)) (t : Fin n) : Slot N :=
  ⟨⟨B.absRow t.castSucc, by
      have hb := B.absRow_le t.succ
      simp only [absRow, Fin.val_succ, Fin.coe_castSucc] at hb ⊢
      omega⟩,
    ⟨B.absRank j, B.absRank_lt_absRow j t.castSucc⟩⟩

def upperSlot {N m n : ℕ} (B : Block N m n) (h : 0 < B.firstRank) (t : Fin n) : Slot N :=
  ⟨(B.stepSlot 0 t).1, ⟨B.firstRank - 1, by
    have hb := B.absRank_lt_absRow 0 t.castSucc
    rw [B.absRank_zero] at hb
    change B.firstRank - 1 < B.absRow t.castSucc
    omega⟩⟩

def stepSlotEmbedding {N m n : ℕ} (B : Block N m n) : (Fin (m + 1) × Fin n) ↪ Slot N :=
  ⟨fun p => B.stepSlot p.1 p.2, by
    rintro ⟨i, s⟩ ⟨j, t⟩ heq
    have hs := congrArg (fun p : Slot N => p.1.val) heq
    have hj := congrArg (fun p : Slot N => p.2.val) heq
    change B.firstRow + s.val = B.firstRow + t.val at hs
    change B.firstRank + i.val = B.firstRank + j.val at hj
    exact Prod.ext (Fin.ext (by change i.val = j.val; omega))
      (Fin.ext (by change s.val = t.val; omega))⟩

def upperSlotEmbedding {N m n : ℕ} (B : Block N m n) (h : 0 < B.firstRank) : Fin n ↪ Slot N :=
  ⟨B.upperSlot h, by
    intro s t heq
    have hs := congrArg (fun p : Slot N => p.1.val) heq
    dsimp only [upperSlot, stepSlot, absRow, Fin.coe_castSucc] at hs
    exact Fin.ext (by omega)⟩

def selectedSlots {N m n : ℕ} (B : Block N m n) : Finset (Slot N) :=
  Finset.univ.filter fun p => B.firstRow ≤ p.1.val ∧ p.1.val < B.endRow ∧
    B.firstRank ≤ p.2.val ∧ p.2.val ≤ B.lastRank

def upperSlots {N m n : ℕ} (B : Block N m n) : Finset (Slot N) :=
  Finset.univ.filter fun p => B.firstRow ≤ p.1.val ∧ p.1.val < B.endRow ∧
    p.2.val + 1 = B.firstRank

@[simp] theorem mem_selectedSlots {N m n : ℕ} (B : Block N m n) (p : Slot N) :
    p ∈ B.selectedSlots ↔ B.firstRow ≤ p.1.val ∧ p.1.val < B.endRow ∧
      B.firstRank ≤ p.2.val ∧ p.2.val ≤ B.lastRank := by simp [selectedSlots]

@[simp] theorem mem_upperSlots {N m n : ℕ} (B : Block N m n) (p : Slot N) :
    p ∈ B.upperSlots ↔ B.firstRow ≤ p.1.val ∧ p.1.val < B.endRow ∧
      p.2.val + 1 = B.firstRank := by simp [upperSlots]

theorem selectedSlots_eq_map {N m n : ℕ} (B : Block N m n) :
    B.selectedSlots = Finset.univ.map B.stepSlotEmbedding := by
  ext p
  simp only [mem_selectedSlots, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlo, hhi, hFirst, hLast⟩
    let j := B.rankAt p.2.val hFirst hLast
    let t := B.transitionAt p.1.val hlo hhi
    refine ⟨(j, t), slot_eq ?_ ?_⟩
    · exact B.absRow_transition_left p.1.val hlo hhi
    · exact B.absRank_rankAt p.2.val hFirst hLast
  · rintro ⟨⟨j, t⟩, rfl⟩
    have hj := j.isLt
    have ht := t.isLt
    change B.firstRow ≤ B.firstRow + t.val ∧ B.firstRow + t.val < B.endRow ∧
      B.firstRank ≤ B.firstRank + j.val ∧ B.firstRank + j.val ≤ B.lastRank
    unfold endRow lastRank
    omega

theorem upperSlots_eq_map {N m n : ℕ} (B : Block N m n) (h : 0 < B.firstRank) :
    B.upperSlots = Finset.univ.map (B.upperSlotEmbedding h) := by
  ext p
  simp only [mem_upperSlots, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlo, hhi, hRank⟩
    let t := B.transitionAt p.1.val hlo hhi
    refine ⟨t, slot_eq (B.absRow_transition_left p.1.val hlo hhi) ?_⟩
    change B.firstRank - 1 = p.2.val
    omega
  · rintro ⟨t, rfl⟩
    have ht := t.isLt
    change B.firstRow ≤ B.firstRow + t.val ∧ B.firstRow + t.val < B.endRow ∧
      B.firstRank - 1 + 1 = B.firstRank
    unfold endRow
    omega

theorem upperSlots_eq_empty {N m n : ℕ} (B : Block N m n) (h : ¬ 0 < B.firstRank) :
    B.upperSlots = ∅ := by
  ext p
  simp only [mem_upperSlots, Finset.notMem_empty, iff_false]
  omega

theorem selectedSlots_disjoint_upperSlots {N m n : ℕ} (B : Block N m n) :
    Disjoint B.selectedSlots B.upperSlots := by
  rw [Finset.disjoint_left]
  intro p h₁ h₂
  have hFirst := (B.mem_selectedSlots p).mp h₁
  have hUpper := (B.mem_upperSlots p).mp h₂
  omega

theorem stepSlot_before {N m n : ℕ} (B : Block N m n) (j : Fin (m + 1)) (t : Fin n) :
    (B.stepSlot j t).before = B.address j t.castSucc := by
  apply point_eq <;> rfl

theorem stepSlot_after {N m n : ℕ} (B : Block N m n) (j : Fin (m + 1)) (t : Fin n) :
    (B.stepSlot j t).after = B.address j t.succ := by
  apply point_eq
  · change B.firstRow + t.val + 1 = B.firstRow + (t.val + 1)
    omega
  · rfl

theorem stepSlot_afterBelow {N m n : ℕ} (B : Block N m n) (j : Fin m) (t : Fin n) :
    (B.stepSlot j.castSucc t).afterBelow = B.address j.succ t.succ := by
  apply point_eq
  · change B.firstRow + t.val + 1 = B.firstRow + (t.val + 1)
    omega
  · change B.firstRank + j.val + 1 = B.firstRank + (j.val + 1)
    omega

theorem lowerContact_present {N m n : ℕ} (B : Block N m n) (t : Fin n) :
    B.lowerRank < B.absRow t.succ := by
  have := B.allPresent
  simp only [lowerRank, lastRank, absRow, Fin.val_succ]
  omega

theorem stepSlot_lowerColumn {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N) (t : Fin n) :
    read P (B.stepSlot (Fin.last m) t).afterBelow =
      B.lowerColumn P t.succ (B.lowerContact_present t) := by
  unfold read lowerColumn coordinate
  have h : (B.stepSlot (Fin.last m) t).afterBelow =
      ⟨⟨B.absRow t.succ, Nat.lt_succ_of_le (B.absRow_le t.succ)⟩,
        ⟨B.lowerRank, B.lowerContact_present t⟩⟩ := by
    apply point_eq
    · change B.firstRow + t.val + 1 = B.firstRow + (t.val + 1)
      omega
    · rfl
  rw [h]
  rfl

theorem upperSlot_upperColumn {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (h : 0 < B.firstRank) (t : Fin n) :
    read P (B.upperSlot h t).before = B.upperColumn P t.castSucc h := by
  rfl

theorem upperSlot_afterBelow {N m n : ℕ} (B : Block N m n)
    (h : 0 < B.firstRank) (t : Fin n) :
    (B.upperSlot h t).afterBelow = B.address 0 t.succ := by
  apply point_eq
  · change B.firstRow + t.val + 1 = B.firstRow + (t.val + 1)
    omega
  · change B.firstRank - 1 + 1 = B.absRank 0
    rw [B.absRank_zero]
    omega

@[simp] theorem read_address {N m n : ℕ} (B : Block N m n) (P : PathCoordinates N)
    (j : Fin (m + 1)) (t : Fin (n + 1)) :
    read P (B.address j t) = B.extract P (j, t) := rfl

theorem stepFactor_stepSlot {N m n : ℕ} (B : Block N m n) (W : Weights) (P Q : PathCoordinates N)
    (j : Fin (m + 1)) (t : Fin n) :
    stepFactor W P (B.stepSlot j t) =
      RowBridge.factorWeight W 0 (B.data Q) (.step j t) (B.extract P) := by
  rw [stepFactor, B.stepSlot_before, B.stepSlot_after, B.read_address, B.read_address]
  let start := B.extract P (j, t.castSucc)
  let finish := B.extract P (j, t.succ)
  have hstep : start ≤ finish := (B.extract_compatible (P := P) (Q := P) rfl).step j t
  have hstep' : start.val ≤ finish.val := hstep
  have hnonneg : 0 ≤ (finish.val : ℤ) - (start.val : ℤ) := by omega
  change rowWeight W (finish.val - start.val) =
    rowKernel W (0 + (finish.val : ℤ) - (0 + (start.val : ℤ)))
  rw [zero_add, zero_add, rowKernel, if_pos hnonneg]
  congr 1
  omega

theorem contactFactorAt_eq_pair {N : ℕ} (W : Weights) (P : PathCoordinates N) (p : Slot N) :
    contactFactorAt W P p =
      RowBridge.contactPair W.contactFactor (RowBridge.column 0 (read P p.afterBelow))
        (RowBridge.column 0 (read P p.before)) := by
  let right : Fin N := read P p.before
  let left : Fin N := read P p.afterBelow
  have hle : left ≤ right := (P.stagger p.1 p.2).1
  change (if right = left then W.contactFactor else 1) =
    RowBridge.contactPair W.contactFactor (RowBridge.column 0 left) (RowBridge.column 0 right)
  by_cases heq : right = left
  · simp [heq, RowBridge.contactPair]
  · have hlt : left < right := lt_of_le_of_ne hle (Ne.symm heq)
    have hcol : RowBridge.column 0 left < RowBridge.column 0 right := by
      simpa [RowBridge.column] using hlt
    simp [heq, RowBridge.contactPair, hcol]

theorem contactFactorAt_stepSlot {N m n : ℕ} (B : Block N m n) (W : Weights) (P Q : PathCoordinates N)
    (j : Fin m) (t : Fin n) :
    contactFactorAt W P (B.stepSlot j.castSucc t) =
      RowBridge.factorWeight W 0 (B.data Q) (.contact j t) (B.extract P) := by
  rw [contactFactorAt_eq_pair, B.stepSlot_before, B.stepSlot_afterBelow,
    B.read_address, B.read_address]
  simp only [RowBridge.factorWeight, RowBridge.contactKernel_eq_contactPair]

theorem contactFactorAt_lowerSlot {N m n : ℕ} (B : Block N m n) (W : Weights) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) (t : Fin n) :
    contactFactorAt W P (B.stepSlot (Fin.last m) t) =
      RowBridge.factorWeight W 0 (B.data Q) (.lowerContact t) (B.extract P) := by
  have hPresent := B.lowerContact_present t
  have hOption : (B.data Q).lower.lowerContactAt t =
      some ((B.lowerColumn Q t.succ hPresent).val : ℤ) := by
    simp [data, RowBridge.Wall.lowerContactAt, hPresent]
  rw [contactFactorAt_eq_pair, B.stepSlot_before, B.stepSlot_lowerColumn, B.read_address,
    B.lowerColumn_eq_of_exterior h, RowBridge.factorWeight, hOption]
  simp only [RowBridge.column, zero_add]
  rfl

theorem contactFactorAt_upperSlot {N m n : ℕ} (B : Block N m n) (W : Weights) {P Q : PathCoordinates N}
    (h : B.exterior P = B.exterior Q) (hp : 0 < B.firstRank) (t : Fin n) :
    contactFactorAt W P (B.upperSlot hp t) =
      RowBridge.factorWeight W 0 (B.data Q) (.upperContact t) (B.extract P) := by
  have hOption : (B.data Q).upper.upperContactAt t =
      some ((B.upperColumn Q t.castSucc hp).val : ℤ) := by
    simp [data, RowBridge.Wall.upperContactAt, hp]
  rw [contactFactorAt_eq_pair, B.upperSlot_upperColumn, B.upperSlot_afterBelow, B.read_address,
    B.upperColumn_eq_of_exterior h, RowBridge.factorWeight, hOption]
  simp only [RowBridge.column, zero_add]
  rfl

private theorem upperContact_inactive {N m n : ℕ} (B : Block N m n) (W : Weights)
    (P Q : PathCoordinates N) (hOff : ¬ 0 < B.firstRank) (t : Fin n) :
    RowBridge.factorWeight W 0 (B.data Q) (.upperContact t) (B.extract P) = 1 := by
  have hOption : (B.data Q).upper.upperContactAt t = none := by
    simp [data, RowBridge.Wall.upperContactAt, hOff]
  rw [RowBridge.factorWeight, hOption]
  rfl

theorem selected_step_product {N m n : ℕ} (B : Block N m n) (W : Weights) (P Q : PathCoordinates N) :
    (∏ p ∈ B.selectedSlots, stepFactor W P p) =
      ∏ j : Fin (m + 1) × Fin n,
        RowBridge.factorWeight W 0 (B.data Q) (.step j.1 j.2) (B.extract P) := by
  rw [B.selectedSlots_eq_map, Finset.prod_map]
  exact Finset.prod_congr rfl fun p _ => B.stepFactor_stepSlot W P Q p.1 p.2

theorem selected_contact_product {N m n : ℕ} (B : Block N m n) (W : Weights)
    {P Q : PathCoordinates N} (h : B.exterior P = B.exterior Q) :
    (∏ p ∈ B.selectedSlots, contactFactorAt W P p) =
      (∏ j : Fin m × Fin n, RowBridge.factorWeight W 0 (B.data Q) (.contact j.1 j.2) (B.extract P)) *
      ∏ t : Fin n, RowBridge.factorWeight W 0 (B.data Q) (.lowerContact t) (B.extract P) := by
  rw [B.selectedSlots_eq_map, Finset.prod_map]
  change (∏ p : Fin (m + 1) × Fin n, contactFactorAt W P (B.stepSlot p.1 p.2)) = _
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc]
  simp_rw [B.contactFactorAt_stepSlot W P Q, B.contactFactorAt_lowerSlot W h]
  rw [Fintype.prod_prod_type]

theorem upper_contact_product {N m n : ℕ} (B : Block N m n) (W : Weights)
    {P Q : PathCoordinates N} (h : B.exterior P = B.exterior Q) :
    (∏ p ∈ B.upperSlots, contactFactorAt W P p) =
      ∏ t : Fin n, RowBridge.factorWeight W 0 (B.data Q) (.upperContact t) (B.extract P) := by
  by_cases hp : 0 < B.firstRank
  · rw [B.upperSlots_eq_map hp, Finset.prod_map]
    exact Finset.prod_congr rfl fun t _ => B.contactFactorAt_upperSlot W h hp t
  · rw [B.upperSlots_eq_empty hp, Finset.prod_empty]
    simp [B.upperContact_inactive W P Q hp]

theorem entryPoint_exterior {N m n : ℕ} (B : Block N m n) (r : Fin N) :
    ¬ B.Inside (entryPoint r) := by
  have h := B.allPresent
  simp only [Inside, entryPoint, Fin.val_succ, Fin.val_last, lastRank]
  omega

theorem outside_selectedSlots {N m n : ℕ} (B : Block N m n) (p : Slot N)
    (h : p ∉ B.selectedSlots) :
    ¬ B.Inside p.before ∧ ¬ B.Inside p.after := by
  have hOutside := mt (B.mem_selectedSlots p).mpr h
  constructor
  · intro hin
    simp only [Inside, Slot.before, Fin.coe_castSucc] at hin
    omega
  · intro hin
    simp only [Inside, Slot.after, Fin.val_succ, Fin.coe_castSucc] at hin
    omega

theorem outside_contactSlots {N m n : ℕ} (B : Block N m n) (p : Slot N)
    (h : p ∉ B.selectedSlots ∪ B.upperSlots) :
    ¬ B.Inside p.before ∧ ¬ B.Inside p.afterBelow := by
  have hStep : p ∉ B.selectedSlots := fun hs => h (Finset.mem_union_left _ hs)
  have hUpper : p ∉ B.upperSlots := fun hu => h (Finset.mem_union_right _ hu)
  refine ⟨(B.outside_selectedSlots p hStep).1, ?_⟩
  intro hin
  have hNoStep := mt (B.mem_selectedSlots p).mpr hStep
  have hNoUpper := mt (B.mem_upperSlots p).mpr hUpper
  simp only [Inside, Slot.afterBelow, Fin.val_succ] at hin
  omega

theorem entryFactor_eq_of_exterior {N m n : ℕ} (B : Block N m n) (W : Weights)
    {P Q : PathCoordinates N} (h : B.exterior P = B.exterior Q) (r : Fin N) :
    entryFactor W P r = entryFactor W Q r := by
  unfold entryFactor read
  rw [B.column_eq_of_exterior h _ (B.entryPoint_exterior r)]

theorem stepFactor_eq_of_exterior {N m n : ℕ} (B : Block N m n) (W : Weights)
    {P Q : PathCoordinates N} (h : B.exterior P = B.exterior Q)
    (p : Slot N) (hp : p ∉ B.selectedSlots) :
    stepFactor W P p = stepFactor W Q p := by
  rcases B.outside_selectedSlots p hp with ⟨hBefore, hAfter⟩
  unfold stepFactor read
  rw [B.column_eq_of_exterior h _ hBefore, B.column_eq_of_exterior h _ hAfter]

theorem contactFactorAt_eq_of_exterior {N m n : ℕ} (B : Block N m n) (W : Weights)
    {P Q : PathCoordinates N} (h : B.exterior P = B.exterior Q)
    (p : Slot N) (hp : p ∉ B.selectedSlots ∪ B.upperSlots) :
    contactFactorAt W P p = contactFactorAt W Q p := by
  rcases B.outside_contactSlots p hp with ⟨hBefore, hAfter⟩
  unfold contactFactorAt read
  rw [B.column_eq_of_exterior h _ hBefore, B.column_eq_of_exterior h _ hAfter]

/-- The positive part of the partition weight determined entirely by the
frozen exterior of the resampling block. -/
def exteriorScale {N m n : ℕ} (B : Block N m n) (W : Weights) (P : PathCoordinates N) : ℝ :=
  W.a ^ (N * N) * (∏ r : Fin N, entryFactor W P r) *
    (∏ p ∈ Finset.univ \ B.selectedSlots, stepFactor W P p) *
    ∏ p ∈ Finset.univ \ (B.selectedSlots ∪ B.upperSlots), contactFactorAt W P p

theorem exteriorScale_pos {N m n : ℕ} (B : Block N m n) (W : Weights) (P : PathCoordinates N) :
    0 < B.exteriorScale W P := by
  unfold exteriorScale
  exact mul_pos (mul_pos (mul_pos (pow_pos W.a_pos _)
    (Finset.prod_pos fun r _ => entryFactor_pos W P r))
    (Finset.prod_pos fun p _ => stepFactor_pos W P p))
    (Finset.prod_pos fun p _ => contactFactorAt_pos W P p)

theorem exteriorScale_eq_of_exterior {N m n : ℕ} (B : Block N m n) (W : Weights)
    {P Q : PathCoordinates N} (h : B.exterior P = B.exterior Q) :
    B.exteriorScale W P = B.exteriorScale W Q := by
  have hEntry : (∏ r : Fin N, entryFactor W P r) = ∏ r : Fin N, entryFactor W Q r :=
    Finset.prod_congr rfl fun r _ => B.entryFactor_eq_of_exterior W h r
  have hStep :
      (∏ p ∈ Finset.univ \ B.selectedSlots, stepFactor W P p) =
        ∏ p ∈ Finset.univ \ B.selectedSlots, stepFactor W Q p :=
    Finset.prod_congr rfl fun p hp => B.stepFactor_eq_of_exterior W h p (Finset.mem_sdiff.mp hp).2
  have hContact :
      (∏ p ∈ Finset.univ \ (B.selectedSlots ∪ B.upperSlots), contactFactorAt W P p) =
        ∏ p ∈ Finset.univ \ (B.selectedSlots ∪ B.upperSlots), contactFactorAt W Q p :=
    Finset.prod_congr rfl fun p hp =>
      B.contactFactorAt_eq_of_exterior W h p (Finset.mem_sdiff.mp hp).2
  rw [exteriorScale, exteriorScale, hEntry, hStep, hContact]

/-- Exact partition-weight factorization on the exterior fiber. -/
theorem configuration_weight_factorization {N m n : ℕ} (B : Block N m n) (W : Weights)
    (σ : Configuration N) (τ : ↥(B.configurationFiberFinset σ)) :
    Configuration.weight W τ.val =
      B.exteriorScale W (Configuration.pathCoordinatesEquiv N σ) *
      RowBridge.weight W 0 (B.data (Configuration.pathCoordinatesEquiv N σ))
        (B.configurationFiberFinsetEquiv σ τ).val := by
  let P := Configuration.pathCoordinatesEquiv N τ.val
  let Q := Configuration.pathCoordinatesEquiv N σ
  have h : B.exterior P = B.exterior Q := (B.mem_configurationFiberFinset σ τ.val).mp τ.property
  have hAllowed : RowBridge.Allowed 0 (B.data Q) (B.extract P) :=
    (B.compatible_iff_allowed Q _).mp (B.extract_compatible h)
  rw [configuration_weight_eq_factors, B.configurationFiberFinsetEquiv_apply]
  change W.a ^ (N * N) * (∏ r : Fin N, entryFactor W P r) *
      (∏ p : Slot N, stepFactor W P p) * (∏ p : Slot N, contactFactorAt W P p) =
    B.exteriorScale W Q * RowBridge.weight W 0 (B.data Q) (B.extract P)
  rw [← Finset.prod_sdiff (f := stepFactor W P) (Finset.subset_univ B.selectedSlots),
    ← Finset.prod_sdiff (f := contactFactorAt W P) (Finset.subset_univ (B.selectedSlots ∪ B.upperSlots)),
    Finset.prod_union B.selectedSlots_disjoint_upperSlots,
    B.selected_step_product W P Q, B.selected_contact_product W h, B.upper_contact_product W h,
    ← B.exteriorScale_eq_of_exterior W h, RowBridge.weight_eq_products W (B.data Q) hAllowed]
  unfold exteriorScale
  ring

/-- The finite path Gibbs law on the fiber of an actual domain-wall
configuration. This uses exactly the endpoints and adjacent walls of the
fixed exterior. -/
theorem conditional_eq_rowBridge {N m n : ℕ} (B : Block N m n) (W : Weights)
    (σ : Configuration N) (event : RowBridge.Array m n N → Prop) [DecidablePred event] :
    Gibbs.probabilityOn (B.configurationFiberFinset σ) (Configuration.weight W)
      (fun τ => event (B.extract (Configuration.pathCoordinatesEquiv N τ))) =
    RowBridge.eventProbability W 0 (B.data (Configuration.pathCoordinatesEquiv N σ)) event := by
  rw [← Gibbs.probabilityOn_compatibleArrays]
  exact Gibbs.probabilityOn_eq_of_factorization (B.configurationFiberFinsetEquiv σ)
    (Configuration.weight W) (RowBridge.weight W 0 (B.data (Configuration.pathCoordinatesEquiv N σ)))
    (B.exteriorScale_pos W _) (B.configuration_weight_factorization W σ) _ event (fun _ => Iff.rfl)

/-- The conditional law in the exponentially tilted form (2.6). -/
theorem conditional_eq_tiltedRowBridge {N m n : ℕ} (B : Block N m n) (W : Weights)
    {lam : ℝ} (hLam : 0 < lam) (σ : Configuration N)
    (event : RowBridge.Array m n N → Prop) [DecidablePred event] :
    Gibbs.probabilityOn (B.configurationFiberFinset σ) (Configuration.weight W)
      (fun τ => event (B.extract (Configuration.pathCoordinatesEquiv N τ))) =
    ∑ x ∈ Finset.univ.filter event,
      RowBridge.tiltedMass W lam 0 (B.data (Configuration.pathCoordinatesEquiv N σ)) x := by
  rw [B.conditional_eq_rowBridge W σ event, RowBridge.eventProbability_eq_sum_mass]
  simp_rw [RowBridge.mass_eq_tiltedMass W hLam]

end Block

/-- Actual configurations with the prescribed exterior and chosen block. -/
def stoppedConfigurationFiber {N : ℕ} {Domain : Type*} {m n : Domain → ℕ}
    (blocks : (d : Domain) → Block N (m d) (n d)) (choose : Configuration N → Domain)
    (d : Domain) (σ : Configuration N) : Finset (Configuration N) := by
  classical
  exact Gibbs.stoppedFiber (fun k => (blocks k).configurationExterior) choose d
    ((blocks d).configurationExterior σ)

theorem stoppedConfigurationFiber_eq {N : ℕ} {Domain : Type*} {m n : Domain → ℕ}
    (blocks : (d : Domain) → Block N (m d) (n d)) (choose : Configuration N → Domain)
    (hStopping : Gibbs.IsStoppingDomain (fun k => (blocks k).configurationExterior) choose)
    (d : Domain) (σ : Configuration N) (hChosen : choose σ = d) :
    stoppedConfigurationFiber blocks choose d σ = (blocks d).configurationFiberFinset σ := by
  classical
  unfold stoppedConfigurationFiber Block.configurationFiberFinset
  exact Gibbs.stoppedFiber_eq_fiber hStopping rfl hChosen

/-- The stopping-domain version of Proposition 2.1 on the actual
configuration law, in the tilted form of (2.6). Blocks may have different
numbers of ranks and transitions. -/
theorem stoppedConditional_eq_tiltedRowBridge {N : ℕ} {Domain : Type*} {m n : Domain → ℕ}
    (blocks : (d : Domain) → Block N (m d) (n d)) (choose : Configuration N → Domain)
    (hStopping : Gibbs.IsStoppingDomain (fun k => (blocks k).configurationExterior) choose)
    (d : Domain) (σ : Configuration N) (hChosen : choose σ = d)
    (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (event : RowBridge.Array (m d) (n d) N → Prop) [DecidablePred event] :
    Gibbs.probabilityOn (stoppedConfigurationFiber blocks choose d σ) (Configuration.weight W)
      (fun τ => event ((blocks d).extract (Configuration.pathCoordinatesEquiv N τ))) =
    ∑ x ∈ Finset.univ.filter event,
      RowBridge.tiltedMass W lam 0 ((blocks d).data (Configuration.pathCoordinatesEquiv N σ)) x := by
  rw [stoppedConfigurationFiber_eq blocks choose hStopping d σ hChosen]
  exact (blocks d).conditional_eq_tiltedRowBridge W hLam σ event

end

end SixVertexJams.Resampling
