module

public import HalfSpaceKPZ.Polymer.GeometricRSKPrefix

/-! # Logarithmic volume for the symmetric geometric RSK correspondence -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- One independent coordinate of a symmetric square, including the diagonal. -/
abbrev GRSKLowerIndex (n : ℕ) := {p : Fin n × Fin n // p.2 ≤ p.1}

/-- The representative in the lower triangle of a transposition orbit. -/
@[expose] def grskLowerRepresentative {n : ℕ} (p : Fin n × Fin n) : GRSKLowerIndex n :=
  if hp : p.2 ≤ p.1 then ⟨p, hp⟩ else ⟨p.swap, le_of_not_ge hp⟩

private theorem grskLowerRepresentative_coe {n : ℕ} (p : GRSKLowerIndex n) :
    grskLowerRepresentative p.val = p := dite_eq_left p.property

private theorem grskLowerRepresentative_swap {n : ℕ} (p : Fin n × Fin n) :
    grskLowerRepresentative p.swap = grskLowerRepresentative p := by
  by_cases h₁ : p.2 ≤ p.1 <;> by_cases h₂ : p.1 ≤ p.2
  · have h : p.swap = p := Prod.ext (le_antisymm h₁ h₂) (le_antisymm h₂ h₁)
    rw [h]
  · apply Subtype.ext
    simp [grskLowerRepresentative, h₁, h₂]
  · apply Subtype.ext
    simp [grskLowerRepresentative, h₁, h₂]
  · exact (h₂ (le_of_not_ge h₁)).elim

private theorem grskDiagonal_nonneg_of_lower {n : ℕ} {p : Fin n × Fin n} (hp : p.2 ≤ p.1) :
    0 ≤ grskDiagonal p := by
  have hf : p.2.val ≤ p.1.val := hp
  simp only [grskDiagonal]
  omega

private theorem lower_of_grskDiagonal_nonneg {n : ℕ} {p : Fin n × Fin n} (hp : 0 ≤ grskDiagonal p) :
    p.2 ≤ p.1 := by
  change p.2.val ≤ p.1.val
  simp only [grskDiagonal] at hp
  omega

private theorem grskDiagonal_lowerRepresentative {n : ℕ} (p : Fin n × Fin n) :
    grskDiagonal (grskLowerRepresentative p).val = |grskDiagonal p| := by
  by_cases hp : p.2 ≤ p.1
  · rw [grskLowerRepresentative, dite_eq_left hp, abs_of_nonneg (grskDiagonal_nonneg_of_lower hp)]
  · rw [grskLowerRepresentative, dite_eq_right hp, abs_of_nonpos (le_of_not_ge
        (fun h ↦ hp (lower_of_grskDiagonal_nonneg h)))]
    simp only [grskDiagonal, Prod.fst_swap, Prod.snd_swap]
    omega

/-- Copy each independent lower-triangular entry to its reflected position. -/
@[expose] def grskReflectLower {n : ℕ} (f : GRSKLowerIndex n → PositiveWeight) :
    GRSKRectangle n n :=
  fun p ↦ f (grskLowerRepresentative p)

/-- Read the independent coordinates of a square. -/
@[expose] def grskRestrictLower {n : ℕ} (w : GRSKRectangle n n) : GRSKLowerIndex n → PositiveWeight :=
  fun p ↦ w p.val

theorem grskRestrictLower_reflect {n : ℕ} (f : GRSKLowerIndex n → PositiveWeight) :
    grskRestrictLower (grskReflectLower f) = f := by
  funext p
  exact congrArg f (grskLowerRepresentative_coe p)

theorem grskTranspose_reflectLower {n : ℕ} (f : GRSKLowerIndex n → PositiveWeight) :
    grskTranspose (grskReflectLower f) = grskReflectLower f := by
  funext p
  exact congrArg f (grskLowerRepresentative_swap p)

theorem grskReflectLower_restrict_of_symmetric {n : ℕ} {w : GRSKRectangle n n}
    (hw : grskTranspose w = w) : grskReflectLower (grskRestrictLower w) = w := by
  funext p
  by_cases hp : p.2 ≤ p.1
  · simp only [grskReflectLower, grskRestrictLower, grskLowerRepresentative, dite_eq_left hp]
  · simp only [grskReflectLower, grskRestrictLower, grskLowerRepresentative, dite_eq_right hp]
    exact congrFun hw p

private theorem grskReflectLower_restrict_apply_of_lower {n : ℕ} (w : GRSKRectangle n n)
    {p : Fin n × Fin n} (hp : p.2 ≤ p.1) :
    grskReflectLower (grskRestrictLower w) p = w p := by
  simp only [grskReflectLower, grskRestrictLower, grskLowerRepresentative, dite_eq_left hp]

private theorem grskRestrictLower_update {n : ℕ} (w : GRSKRectangle n n)
    (p : GRSKLowerIndex n) (a : PositiveWeight) :
    grskRestrictLower (Function.update w p.val a) = Function.update (grskRestrictLower w) p a := by
  funext q
  by_cases h : q = p
  · subst q
    simp only [grskRestrictLower, Function.update_self]
  · have h' : q.val ≠ p.val := fun h' ↦ h (Subtype.ext h')
    simp only [grskRestrictLower, Function.update_of_ne h, Function.update_of_ne h']

private noncomputable def grskLowerLocal {n : ℕ} (p : GRSKLowerIndex n)
    (f : GRSKLowerIndex n → PositiveWeight) : GRSKLowerIndex n → PositiveWeight :=
  grskRestrictLower (grskLocalMove p.val.1 p.val.2 (grskReflectLower f))

private theorem grskLowerLocal_agree {n : ℕ} (p : GRSKLowerIndex n) (w : GRSKRectangle n n)
    (h : p.val.2 < p.val.1 ∨ grskTranspose w = w) :
    grskLowerLocal p (grskRestrictLower w) = grskRestrictLower (grskLocalMove p.val.1 p.val.2 w) := by
  rcases h with h | h
  · have hd : 1 ≤ grskDiagonal p.val := by
      change p.val.2.val < p.val.1.val at h
      simp only [grskDiagonal]
      omega
    funext q
    unfold grskLowerLocal grskRestrictLower
    by_cases hq : grskDiagonal q.val = grskDiagonal p.val
    · apply grskLocalMove_agree p.val.1 p.val.2 _ q.val hq
      intro z hz _
      change grskDiagonal p.val - 1 ≤ grskDiagonal z at hz
      exact grskReflectLower_restrict_apply_of_lower w (lower_of_grskDiagonal_nonneg (by omega))
    · rw [grskLocalMove_off_diagonal _ _ _ _ hq, grskLocalMove_off_diagonal _ _ _ _ hq]
      exact grskReflectLower_restrict_apply_of_lower w q.property
  · simp only [grskLowerLocal, grskReflectLower_restrict_of_symmetric h]

private theorem measurePreserving_log_grskLowerLocal {n : ℕ} (p : GRSKLowerIndex n) :
    MeasurePreserving (fun x ↦ logArray (grskLowerLocal p (expArray x))) volume volume := by
  classical
  obtain ⟨⟨i, j⟩, hij⟩ := p
  change j ≤ i at hij
  let p : GRSKLowerIndex n := ⟨(i, j), hij⟩
  change MeasurePreserving (fun x ↦ logArray (grskLowerLocal p (expArray x))) volume volume
  by_cases hi : i.val = 0
  · have hj : j.val = 0 := Nat.eq_zero_of_le_zero (hi ▸ hij)
    have he (f : GRSKLowerIndex n → PositiveWeight) : grskLowerLocal p f = f := by
      simp only [grskLowerLocal, p, grskLocalMove, hi, hj, dite_eq_left, Equiv.refl_apply,
        grskRestrictLower_reflect]
    simpa only [he, show (fun x : GRSKLowerIndex n → ℝ ↦ logArray (expArray x)) = id from
      funext fun _ ↦ funext fun _ ↦ Real.log_exp _] using
        (MeasurePreserving.id (volume : Measure (GRSKLowerIndex n → ℝ)))
  by_cases hj : j.val = 0
  · let a : GRSKLowerIndex n := ⟨(previousIndex i, j), by
      change j.val ≤ (previousIndex i).val
      exact hj.symm ▸ Nat.zero_le _⟩
    have ha : a ≠ p := fun h ↦ previousIndex_ne hi (congrArg (Prod.fst ∘ Subtype.val) h)
    have he (f : GRSKLowerIndex n → PositiveWeight) :
        grskLowerLocal p f = boundaryArrayMove a p ha f := by
      simp only [grskLowerLocal, p, grskLocalMove, hi, hj, dite_eq_left]
      change grskRestrictLower (Function.update (grskReflectLower f) p.val
        (grskBoundaryMove ((grskReflectLower f) a.val) ((grskReflectLower f) p.val))) =
          Function.update f p (grskBoundaryMove (f a) (f p))
      rw [grskRestrictLower_update, grskRestrictLower_reflect]
      simp only [grskReflectLower, grskLowerRepresentative_coe]
    simp only [he]
    exact measurePreserving_grskLogged_boundaryArrayMove a p ha
  let a : GRSKLowerIndex n := ⟨(previousIndex i, previousIndex j), by
    change j.val - 1 ≤ i.val - 1
    exact Nat.sub_le_sub_right hij _⟩
  let b := grskLowerRepresentative (previousIndex i, j)
  let c := grskLowerRepresentative (i, previousIndex j)
  let d := grskDiagonal (i, j)
  have hd : 0 ≤ d := grskDiagonal_nonneg_of_lower hij
  have ha' : grskDiagonal a.val = d := by
    simp only [a, d, grskDiagonal, previousIndex_val_int hi, previousIndex_val_int hj]
    omega
  have hb' : grskDiagonal b.val = |d - 1| := by
    rw [grskDiagonal_lowerRepresentative]
    congr 1
    simp only [d, grskDiagonal, previousIndex_val_int hi]
    omega
  have hc' : grskDiagonal c.val = d + 1 := by
    rw [grskDiagonal_lowerRepresentative]
    have heq : grskDiagonal (i, previousIndex j) = d + 1 := by
      simp only [d, grskDiagonal, previousIndex_val_int hj]
      omega
    rw [heq, abs_of_nonneg (by omega)]
  have hAbs : |d - 1| ≠ d := by
    intro he
    by_cases hz : d = 0
    · simp [hz] at he
    · rw [abs_of_nonneg (by omega)] at he
      omega
  have hbp : b ≠ p := by
    intro h
    have he := congrArg (grskDiagonal ∘ Subtype.val) h
    change grskDiagonal b.val = d at he
    rw [hb'] at he
    exact hAbs he
  have hba : b ≠ a := by
    intro h
    have he := congrArg (grskDiagonal ∘ Subtype.val) h
    change grskDiagonal b.val = grskDiagonal a.val at he
    rw [ha', hb'] at he
    exact hAbs he
  have hcp : c ≠ p := by
    intro h
    have he := congrArg (grskDiagonal ∘ Subtype.val) h
    change grskDiagonal c.val = d at he
    rw [hc'] at he
    omega
  have hca : c ≠ a := by
    intro h
    have he := congrArg (grskDiagonal ∘ Subtype.val) h
    change grskDiagonal c.val = grskDiagonal a.val at he
    rw [hc', ha'] at he
    omega
  have hap : a ≠ p := fun h ↦ previousIndex_ne hi (congrArg (Prod.fst ∘ Subtype.val) h)
  have he (f : GRSKLowerIndex n → PositiveWeight) :
      grskLowerLocal p f = squareArrayMove a b c p hba hbp hca hcp hap f := by
    simp only [grskLowerLocal, p, grskLocalMove, hi, hj]
    let v : GRSKSquare := ⟨f a, f b, f c, f p⟩
    have hV : (⟨(grskReflectLower f) a.val, (grskReflectLower f) (previousIndex i, j),
        (grskReflectLower f) (i, previousIndex j), (grskReflectLower f) p.val⟩ : GRSKSquare) = v := by
      simp only [grskReflectLower, grskLowerRepresentative_coe, v, b, c]
    change grskRestrictLower (Function.update (Function.update (grskReflectLower f) a.val
      (grskSquareMove ⟨_, _, _, _⟩).nw) p.val (grskSquareMove ⟨_, _, _, _⟩).se) =
      Function.update (Function.update f a (grskSquareMove v).nw) p (grskSquareMove v).se
    rw [hV, grskRestrictLower_update, grskRestrictLower_update, grskRestrictLower_reflect]
  simp only [he]
  exact measurePreserving_grskLogged_squareArrayMove a b c p hba hbp hca hcp hap

private def insertionCells {n : ℕ} (p : Fin n × Fin n) : List (Fin n × Fin n) :=
  (List.range (min p.1.val p.2.val + 1)).map fun k ↦
    (⟨p.1.val - k, (Nat.sub_le ..).trans_lt p.1.isLt⟩,
      ⟨p.2.val - k, (Nat.sub_le ..).trans_lt p.2.isLt⟩)

private theorem grskDiagonal_mem_insertionCells {n : ℕ} {p q : Fin n × Fin n}
    (hq : q ∈ insertionCells p) : grskDiagonal q = grskDiagonal p := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' : k ≤ min p.1.val p.2.val := Nat.le_of_lt_succ (List.mem_range.mp hk)
  rw [le_min_iff] at hk'
  simp only [grskDiagonal, Int.ofNat_sub hk'.1, Int.ofNat_sub hk'.2]
  omega

private theorem grskInsert_apply_foldl {n : ℕ} (p : Fin n × Fin n) (w : GRSKRectangle n n) :
    grskInsert p.1 p.2 w = (insertionCells p).foldl (fun v q ↦ grskLocalMove q.1 q.2 v) w := by
  simp only [grskInsert, insertionCells, List.foldl_map]
  generalize List.range (min p.1.val p.2.val + 1) = L
  let f (k : ℕ) := grskLocalMove
    (⟨p.1.val - k, (Nat.sub_le ..).trans_lt p.1.isLt⟩ : Fin n)
    (⟨p.2.val - k, (Nat.sub_le ..).trans_lt p.2.isLt⟩ : Fin n)
  change (L.foldl (fun A k ↦ A.trans (f k)) (Equiv.refl _)) w = _
  have heq (T : GRSKRectangle n n ≃ GRSKRectangle n n) :
      (L.foldl (fun A k ↦ A.trans (f k)) T) w = L.foldl (fun v k ↦ f k v) (T w) := by
    induction L generalizing T with
    | nil => rfl
    | cons k L ih => simp only [List.foldl_cons, ih, Equiv.trans_apply]
  exact heq _

private theorem grskTranspose_localMove_of_diagonal {n : ℕ} (q : Fin n × Fin n)
    (hq : grskDiagonal q = 0) {w : GRSKRectangle n n} (hw : grskTranspose w = w) :
    grskTranspose (grskLocalMove q.1 q.2 w) = grskLocalMove q.1 q.2 w := by
  have he : q.1 = q.2 := by
    apply Fin.ext
    simp only [grskDiagonal] at hq
    omega
  rw [grskTranspose_localMove, hw, he]

private noncomputable def grskLowerInsert {n : ℕ} (p : GRSKLowerIndex n)
    (f : GRSKLowerIndex n → PositiveWeight) : GRSKLowerIndex n → PositiveWeight :=
  (insertionCells p.val).foldl (fun v q ↦ grskLowerLocal (grskLowerRepresentative q) v) f

private theorem grskLowerInsert_agree {n : ℕ} (p : GRSKLowerIndex n) (w : GRSKRectangle n n)
    (hw : grskTranspose w = w) :
    grskLowerInsert p (grskRestrictLower w) = grskRestrictLower (grskInsert p.val.1 p.val.2 w) := by
  rw [grskLowerInsert, grskInsert_apply_foldl]
  suffices ∀ (L : List (Fin n × Fin n)) (v : GRSKRectangle n n),
      (∀ q ∈ L, grskDiagonal q = grskDiagonal p.val) →
      (0 < grskDiagonal p.val ∨ grskTranspose v = v) →
      L.foldl (fun u q ↦ grskLowerLocal (grskLowerRepresentative q) u) (grskRestrictLower v) =
        grskRestrictLower (L.foldl (fun u q ↦ grskLocalMove q.1 q.2 u) v) from
    this _ _ (fun _ ↦ grskDiagonal_mem_insertionCells) (Or.inr hw)
  intro L
  induction L with
  | nil => intro v _ _; rfl
  | cons q L ih =>
    intro v hL hv
    have hq := hL q (List.mem_cons_self ..)
    have hd : 0 ≤ grskDiagonal p.val := grskDiagonal_nonneg_of_lower p.property
    let r : GRSKLowerIndex n := grskLowerRepresentative q
    have hr : r.val = q := by
      show (grskLowerRepresentative q).val = q
      rw [grskLowerRepresentative, dite_eq_left (lower_of_grskDiagonal_nonneg (hq.symm ▸ hd))]
    have hstate (v : GRSKRectangle n n) (h : 0 < grskDiagonal p.val ∨ grskTranspose v = v) :
        r.val.2 < r.val.1 ∨ grskTranspose v = v := by
      rcases h with h | h
      · left
        rw [hr]
        change q.2.val < q.1.val
        have hq' : 0 < grskDiagonal q := by rwa [hq]
        simp only [grskDiagonal] at hq'
        omega
      · exact Or.inr h
    have hnext : 0 < grskDiagonal p.val ∨ grskTranspose (grskLocalMove q.1 q.2 v) =
        grskLocalMove q.1 q.2 v := by
      by_cases hd' : 0 < grskDiagonal p.val
      · exact Or.inl hd'
      · exact Or.inr (grskTranspose_localMove_of_diagonal q (by omega) (hv.resolve_left hd'))
    simp only [List.foldl_cons]
    rw [grskLowerLocal_agree r v (hstate v hv), hr]
    exact ih _ (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)) hnext

private theorem measurePreserving_log_grskLowerInsert {n : ℕ} (p : GRSKLowerIndex n) :
    MeasurePreserving (fun x ↦ logArray (grskLowerInsert p (expArray x))) volume volume := by
  have hlogexp (x : GRSKLowerIndex n → ℝ) : logArray (expArray x) = x :=
    funext fun _ ↦ Real.log_exp _
  have hexplog (f : GRSKLowerIndex n → PositiveWeight) : expArray (logArray f) = f :=
    funext fun i ↦ Subtype.ext (Real.exp_log (f i).property)
  unfold grskLowerInsert
  generalize insertionCells p.val = L
  induction L with
  | nil =>
    simp only [List.foldl_nil, hlogexp]
    exact MeasurePreserving.id _
  | cons q L ih =>
    simp only [List.foldl_cons]
    have h := ih.comp (measurePreserving_log_grskLowerLocal (grskLowerRepresentative q))
    simpa only [Function.comp_def, hexplog] using h

private noncomputable def grskOrbitInsert {n : ℕ} (p : GRSKLowerIndex n) (w : GRSKRectangle n n) :
    GRSKRectangle n n :=
  if p.val.2 < p.val.1 then
    grskInsert p.val.2 p.val.1 (grskInsert p.val.1 p.val.2 w)
  else grskInsert p.val.1 p.val.2 w

private theorem grskRestrictLower_orbitInsert {n : ℕ} (p : GRSKLowerIndex n)
    {w : GRSKRectangle n n} (hw : grskTranspose w = w) :
    grskRestrictLower (grskOrbitInsert p w) = grskLowerInsert p (grskRestrictLower w) := by
  unfold grskOrbitInsert
  rw [grskLowerInsert_agree p w hw]
  split_ifs with hp
  · funext q
    apply grskInsert_off_diagonal
    have hq := grskDiagonal_nonneg_of_lower q.property
    have hp' : p.val.2.val < p.val.1.val := hp
    simp only [grskDiagonal] at hq ⊢
    omega
  · rfl

private theorem grskTranspose_orbitInsert {n : ℕ} (p : GRSKLowerIndex n)
    {w : GRSKRectangle n n} (hw : grskTranspose w = w) :
    grskTranspose (grskOrbitInsert p w) = grskOrbitInsert p w := by
  unfold grskOrbitInsert
  split_ifs with hp
  · rw [grskTranspose_insert, grskTranspose_insert, hw]
    have hc : Function.Commute (grskInsert p.val.1 p.val.2) (grskInsert p.val.2 p.val.1) := by
      apply grskInsert_commute ((p.val.1, p.val.2) : Fin n × Fin n) (p.val.2, p.val.1)
      right
      have hp' : p.val.2.val < p.val.1.val := hp
      simp only [grskDiagonal]
      omega
    exact hc w
  · have he : p.val.1 = p.val.2 := le_antisymm (le_of_not_gt hp) p.property
    rw [grskTranspose_insert, hw, he]

private def lowerShellCell {n : ℕ} (i : Fin n) (j : Fin (i.val + 1)) : GRSKLowerIndex n :=
  ⟨(i, Fin.castLE i.isLt j), Nat.le_of_lt_succ j.isLt⟩

private def lowerSweepOrder (n : ℕ) : List (GRSKLowerIndex n) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange (i.val + 1)).map (lowerShellCell i)

private theorem lowerSweepOrder_pairwise (n : ℕ) :
    (lowerSweepOrder n).Pairwise (fun x y ↦ x.val.1 < y.val.1 ∨
      x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) := by
  rw [lowerSweepOrder, List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun {_ _} h ↦ Or.inr ⟨rfl, h⟩
  · refine (List.pairwise_lt_finRange _).imp fun {i j} hij x hx y hy ↦ ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl hij

private theorem mem_lowerSweepOrder {n : ℕ} (p : GRSKLowerIndex n) : p ∈ lowerSweepOrder n := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  let j' : Fin (i.val + 1) := ⟨j.val, Nat.lt_succ_of_le h⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j', List.mem_finRange _, rfl⟩⟩

private def symmetricOrbit {n : ℕ} (p : GRSKLowerIndex n) : List (Fin n × Fin n) :=
  if p.val.2 < p.val.1 then [p.val, p.val.swap] else [p.val]

private theorem symmetricOrbit_pairwise {n : ℕ} (p : GRSKLowerIndex n) :
    (symmetricOrbit p).Pairwise (fun x y ↦ ¬ y ≤ x) := by
  unfold symmetricOrbit
  split_ifs with h
  · have hrel : ¬p.val.swap ≤ p.val := fun h' ↦ (not_le_of_gt h) h'.2
    simp [hrel]
  · simp

private theorem maxMin_mem_symmetricOrbit {n : ℕ} {p : GRSKLowerIndex n} {q : Fin n × Fin n}
    (hq : q ∈ symmetricOrbit p) : max q.1 q.2 = p.val.1 ∧ min q.1 q.2 = p.val.2 := by
  have h₀ : max p.val.1 p.val.2 = p.val.1 := max_eq_left p.property
  have h₁ : min p.val.1 p.val.2 = p.val.2 := min_eq_right p.property
  unfold symmetricOrbit at hq
  split_ifs at hq
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨h₀, h₁⟩
    · simpa only [Prod.fst_swap, Prod.snd_swap, max_comm p.val.2 p.val.1,
        min_comm p.val.2 p.val.1] using And.intro h₀ h₁
  · have he := List.mem_singleton.mp hq
    subst q
    exact ⟨h₀, h₁⟩

private def symmetricSweepOrder (n : ℕ) : List (Fin n × Fin n) :=
  (lowerSweepOrder n).flatMap symmetricOrbit

private theorem symmetricSweepOrder_pairwise (n : ℕ) :
    (symmetricSweepOrder n).Pairwise (fun x y ↦ ¬ y ≤ x) := by
  rw [symmetricSweepOrder, List.pairwise_flatMap]
  refine ⟨fun p _ ↦ symmetricOrbit_pairwise p, ?_⟩
  refine (lowerSweepOrder_pairwise n).imp fun {p q} hp x hx y hy hle ↦ ?_
  have ⟨hxm, hxi⟩ := maxMin_mem_symmetricOrbit hx
  have ⟨hym, hyi⟩ := maxMin_mem_symmetricOrbit hy
  have hmax := max_le_max hle.1 hle.2
  have hmin := min_le_min hle.1 hle.2
  rw [hxm, hym] at hmax
  rw [hxi, hyi] at hmin
  rcases hp with hp | hp
  · exact hp.not_ge hmax
  · exact hp.2.not_ge hmin

private theorem mem_symmetricSweepOrder {n : ℕ} (q : Fin n × Fin n) : q ∈ symmetricSweepOrder n := by
  refine List.mem_flatMap.mpr ⟨grskLowerRepresentative q, mem_lowerSweepOrder _, ?_⟩
  by_cases h : q.2 ≤ q.1
  · let p : GRSKLowerIndex n := ⟨q, h⟩
    rw [show grskLowerRepresentative q = p from grskLowerRepresentative_coe p]
    unfold symmetricOrbit
    split_ifs <;> simp [p]
  · have hlt : q.1 < q.2 := lt_of_not_ge h
    have he : grskLowerRepresentative q = ⟨q.swap, hlt.le⟩ := dite_eq_right h
    rw [he, symmetricOrbit]
    change q ∈ if q.1 < q.2 then [q.swap, q.swap.swap] else [q.swap]
    rw [ite_eq_left hlt]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (Prod.swap_swap _).symm)

private def rowSweepOrder (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map (fun j ↦ (i, j))

private theorem rowSweepOrder_pairwise (n : ℕ) :
    (rowSweepOrder n).Pairwise (fun x y ↦ ¬ y ≤ x) := by
  rw [rowSweepOrder, List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun {_ _} h hh ↦ h.not_ge hh.2
  · refine (List.pairwise_lt_finRange _).imp fun {i j} hij x hx y hy hge ↦ ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact hij.not_ge hge.1

private theorem mem_rowSweepOrder {n : ℕ} (q : Fin n × Fin n) : q ∈ rowSweepOrder n :=
  List.mem_flatMap.mpr ⟨q.1, List.mem_finRange _, List.mem_map.mpr ⟨q.2, List.mem_finRange _, rfl⟩⟩

private theorem rowSweepOrder_perm_symmetric (n : ℕ) : (rowSweepOrder n).Perm (symmetricSweepOrder n) := by
  have nodup_of_pairwise {L : List (Fin n × Fin n)} (h : L.Pairwise (fun x y ↦ ¬ y ≤ x)) :
      L.Nodup := by
    show L.Pairwise (fun x y ↦ x ≠ y)
    refine h.imp ?_
    intro x y hxy heq
    subst y
    exact hxy le_rfl
  exact (List.perm_ext_iff_of_nodup (nodup_of_pairwise (rowSweepOrder_pairwise n))
    (nodup_of_pairwise (symmetricSweepOrder_pairwise n))).mpr fun q ↦
      ⟨fun _ ↦ mem_symmetricSweepOrder q, fun _ ↦ mem_rowSweepOrder q⟩

private theorem geometricRSKRectangle_eq_orbitSweep {n : ℕ} (w : GRSKRectangle n n) :
    geometricRSKRectangle n n w = (lowerSweepOrder n).foldl (fun u p ↦ grskOrbitInsert p u) w := by
  calc
    _ = (rowSweepOrder n).foldl (fun u p ↦ grskInsert p.1 p.2 u) w := by
      rw [geometricRSKRectangle_apply, rowSweepOrder, List.foldl_flatMap]
      simp only [List.foldl_map]
    _ = (symmetricSweepOrder n).foldl (fun u p ↦ grskInsert p.1 p.2 u) w :=
      grskSweep_eq_of_linearExtensions _ _ (rowSweepOrder_perm_symmetric n)
        (rowSweepOrder_pairwise n) (symmetricSweepOrder_pairwise n) w
    _ = _ := by
      rw [symmetricSweepOrder, List.foldl_flatMap]
      have heq (u : GRSKRectangle n n) (p : GRSKLowerIndex n) :
          (symmetricOrbit p).foldl (fun u p ↦ grskInsert p.1 p.2 u) u = grskOrbitInsert p u := by
        unfold symmetricOrbit grskOrbitInsert
        split_ifs <;> rfl
      simp only [heq]

private theorem grskRestrictLower_foldl_orbitInsert {n : ℕ} (L : List (GRSKLowerIndex n))
    (w : GRSKRectangle n n) (hw : grskTranspose w = w) :
    grskRestrictLower (L.foldl (fun u p ↦ grskOrbitInsert p u) w) =
      L.foldl (fun u p ↦ grskLowerInsert p u) (grskRestrictLower w) := by
  induction L generalizing w with
  | nil => rfl
  | cons p L ih =>
    simp only [List.foldl_cons]
    rw [ih _ (grskTranspose_orbitInsert p hw), grskRestrictLower_orbitInsert p hw]

private theorem measurePreserving_log_lowerSweep {n : ℕ} (L : List (GRSKLowerIndex n)) :
    MeasurePreserving (fun x ↦ logArray (L.foldl (fun u p ↦ grskLowerInsert p u) (expArray x))) volume volume := by
  have hlogexp (x : GRSKLowerIndex n → ℝ) : logArray (expArray x) = x :=
    funext fun _ ↦ Real.log_exp _
  have hexplog (f : GRSKLowerIndex n → PositiveWeight) : expArray (logArray f) = f :=
    funext fun i ↦ Subtype.ext (Real.exp_log (f i).property)
  induction L with
  | nil =>
    simp only [List.foldl_nil, hlogexp]
    exact MeasurePreserving.id _
  | cons p L ih =>
    have h := ih.comp (measurePreserving_log_grskLowerInsert p)
    simpa only [List.foldl_cons, Function.comp_def, hexplog] using h

/-- Symmetric geometric RSK preserves Lebesgue measure in the independent
logarithmic coordinates on and below the diagonal. -/
theorem measurePreserving_log_geometricRSKSymmetric (n : ℕ) :
    MeasurePreserving (fun x : GRSKLowerIndex n → ℝ ↦
      logArray (grskRestrictLower ((geometricRSKSymmetric n
        ⟨grskReflectLower (expArray x), grskTranspose_reflectLower (expArray x)⟩).val))) volume volume := by
  have heq (x : GRSKLowerIndex n → ℝ) :
      grskRestrictLower ((geometricRSKSymmetric n
        ⟨grskReflectLower (expArray x), grskTranspose_reflectLower (expArray x)⟩).val) =
        (lowerSweepOrder n).foldl (fun u p ↦ grskLowerInsert p u) (expArray x) := by
    change grskRestrictLower (geometricRSKRectangle n n (grskReflectLower (expArray x))) = _
    rw [geometricRSKRectangle_eq_orbitSweep,
      grskRestrictLower_foldl_orbitInsert _ _ (grskTranspose_reflectLower _),
      grskRestrictLower_reflect]
  simpa only [heq] using measurePreserving_log_lowerSweep (lowerSweepOrder n)

/-- Filtering the symmetric sweep by a swap-closed set of cells preserves Lebesgue measure in
the logarithms of the full square's independent coordinates. -/
theorem measurePreserving_log_grskSymmetricFilteredSweep {n : ℕ} (D : Finset (Fin n × Fin n))
    (hD : ∀ p, p.swap ∈ D ↔ p ∈ D) :
    MeasurePreserving (fun x : GRSKLowerIndex n → ℝ ↦ logArray (grskRestrictLower
      (grskSweep ((grskRowMajor n n).filter (fun p ↦ decide (p ∈ D)))
        (grskReflectLower (expArray x))))) volume volume := by
  classical
  let keep (q : Fin n × Fin n) := decide (q ∈ D)
  let L := (lowerSweepOrder n).filter (fun p ↦ keep p.val)
  have horbit (p : GRSKLowerIndex n) : (symmetricOrbit p).filter keep =
      if p.val ∈ D then symmetricOrbit p else [] := by
    rcases em (p.val ∈ D) with hp | hp <;> rcases em (p.val.2 < p.val.1) with hl | hl <;>
      simp [symmetricOrbit,keep,hD,hp,hl]
  have hfiltered (U : List (GRSKLowerIndex n)) : (U.flatMap symmetricOrbit).filter keep =
      (U.filter (fun p ↦ keep p.val)).flatMap symmetricOrbit := by
    induction U with
    | nil => rfl
    | cons p U ih =>
      rw [List.flatMap_cons, List.filter_append, horbit, ih]
      by_cases hp : p.val ∈ D <;> simp [keep,hp]
  have heq (w : GRSKRectangle n n) :
      grskSweep ((grskRowMajor n n).filter keep) w =
        L.foldl (fun u p ↦ grskOrbitInsert p u) w := by
    unfold grskSweep
    change ((rowSweepOrder n).filter keep).foldl _ _ = _
    rw [grskSweep_eq_of_linearExtensions _ _ ((rowSweepOrder_perm_symmetric n).filter keep)
      ((rowSweepOrder_pairwise n).sublist (List.filter_sublist ..))
      ((symmetricSweepOrder_pairwise n).sublist (List.filter_sublist ..))]
    rw [symmetricSweepOrder, hfiltered, List.foldl_flatMap]
    have horbitFold (u : GRSKRectangle n n) (p : GRSKLowerIndex n) :
        (symmetricOrbit p).foldl (fun v q ↦ grskInsert q.1 q.2 v) u = grskOrbitInsert p u := by
      unfold symmetricOrbit grskOrbitInsert
      split_ifs <;> rfl
    simp_rw [horbitFold]
    rfl
  have hout (x : GRSKLowerIndex n → ℝ) :
      grskRestrictLower (grskSweep ((grskRowMajor n n).filter keep) (grskReflectLower (expArray x))) =
        L.foldl (fun u p ↦ grskLowerInsert p u) (expArray x) := by
    rw [heq, grskRestrictLower_foldl_orbitInsert _ _ (grskTranspose_reflectLower _),
      grskRestrictLower_reflect]
  simpa only [keep, hout] using measurePreserving_log_lowerSweep L

end HalfSpaceKPZ.Polymer
