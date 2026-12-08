import SixVertexJams.ScalarWallBridge

/-!
# Rounded staircase comparisons for scalar row bridges
-/

open Set
open scoped BigOperators

namespace SixVertexJams.RowBridge

noncomputable section

/-- The upper reference height bounds the endpoint heights after centering,
and all lower-wall heights used by the actual row factors. -/
structure UpperTailReference {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (v H : ℝ) : Prop where
  start : (column origin (D.start 0) : ℝ) ≤ H
  finish : (column origin (D.finish 0) : ℝ) - v * n ≤ H
  wallOrder : ∀ t y, D.lower.orderAt t = some y → (y : ℝ) ≤ H + v * (t.val : ℝ)
  wallContact : ∀ t y, D.lower.lowerContactAt t = some y → (y : ℝ) ≤ H + v * (t.val + 1 : ℝ)

/-- The lower reference height includes the predecessor heights read by
staggered upper-wall factors. -/
structure LowerTailReference {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (v H : ℝ) : Prop where
  start : H ≤ (column origin (D.start 0) : ℝ)
  finish : H ≤ (column origin (D.finish 0) : ℝ) - v * n
  wallOrder : ∀ t y, D.upper.orderAt t = some y → H + v * (t.val : ℝ) ≤ (y : ℝ)
  wallContact : ∀ t y, D.upper.upperContactAt t = some y → H + v * (t.val : ℝ) ≤ (y : ℝ)

def upperTailEvent {n : ℕ} (v H u : ℝ) : Set (Fin (n + 1) → ℤ) :=
  {x | ∃ t, H + u < (x t : ℝ) - v * (t.val : ℝ)}

def lowerTailEvent {n : ℕ} (v H u : ℝ) : Set (Fin (n + 1) → ℤ) :=
  {x | ∃ t, (x t : ℝ) - v * (t.val : ℝ) < H - u}

private def fullWall {n : ℕ} (height : Fin (n + 1) → ℤ) : Wall n :=
  ⟨height, fun _ => true, fun _ => true⟩

theorem column_le_iff {B : ℕ} (origin : ℤ) (a b : Fin B) :
    column origin a ≤ column origin b ↔ a ≤ b := by
  unfold column
  rw [add_le_add_iff_left]
  exact Int.ofNat_le

theorem expand_has_endpoints (origin y₀ y₁ : ℤ) (B : ℕ) :
    ∃ shift B', ∃ (_hWide : shift + B ≤ B'), ∃ a b : Fin B',
      column (origin - shift) a = y₀ ∧ column (origin - shift) b = y₁ := by
  let base := min origin (min y₀ y₁)
  let shift := (origin - base).toNat
  let v₀ := (y₀ - base).toNat
  let v₁ := (y₁ - base).toNat
  let B' := shift + B + v₀ + v₁ + 1
  have h₀ : base ≤ y₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₁ : base ≤ y₁ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBase : origin - (shift : ℤ) = base := by
    dsimp only [shift]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    ring
  refine ⟨shift, B', by dsimp [B']; omega, ⟨v₀, by dsimp [B']; omega⟩, ⟨v₁, by dsimp [B']; omega⟩, ?_, ?_⟩
  · change origin - (shift : ℤ) + (v₀ : ℤ) = _
    rw [hBase, show (v₀ : ℤ) = y₀ - base from Int.toNat_of_nonneg (sub_nonneg.mpr h₀)]
    ring
  · change origin - (shift : ℤ) + (v₁ : ℤ) = _
    rw [hBase, show (v₁ : ℤ) = y₁ - base from Int.toNat_of_nonneg (sub_nonneg.mpr h₁)]
    ring

theorem column_expand_endpoint {n B B' : ℕ} (origin : ℤ) (D : Data 0 n B)
    (shift : ℕ) (hW : shift + B ≤ B') :
    column (origin - shift) ((D.expand shift hW).start 0) = column origin (D.start 0) ∧
    column (origin - shift) ((D.expand shift hW).finish 0) = column origin (D.finish 0) := by
  constructor
  · change origin - (shift : ℤ) + ((shift + (D.start 0).val : ℕ) : ℤ) = origin + (D.start 0).val
    rw [Nat.cast_add]
    ring
  · change origin - (shift : ℤ) + ((shift + (D.finish 0).val : ℕ) : ℤ) = origin + (D.finish 0).val
    rw [Nat.cast_add]
    ring

private theorem roundedEndpoints_bounds {n : ℕ} (hn : 0 < n) (base v : ℝ) :
    let y₀ := (⌈base⌉ : ℤ)
    let y₁ := (⌈base + v * n⌉ : ℤ)
    let q := ((y₁ : ℝ) - (y₀ : ℝ)) / n
    |q - v| ≤ 1 / (n : ℝ) ∧
      ∀ t : ℕ, t ≤ n → base ≤ (y₀ : ℝ) + q * t - v * t ∧
      (y₀ : ℝ) + q * t - v * t ≤ base + 1 := by
  dsimp only
  let y₀ := (⌈base⌉ : ℤ)
  let y₁ := (⌈base + v * n⌉ : ℤ)
  let q := ((y₁ : ℝ) - (y₀ : ℝ)) / n
  let e₀ := (y₀ : ℝ) - base
  let e₁ := (y₁ : ℝ) - (base + v * n)
  have h₀ : 0 ≤ e₀ ∧ e₀ ≤ 1 := ⟨sub_nonneg.mpr (Int.le_ceil _), by
    have h := Int.ceil_lt_add_one base
    dsimp only [e₀, y₀]
    linarith⟩
  have h₁ : 0 ≤ e₁ ∧ e₁ ≤ 1 := ⟨sub_nonneg.mpr (Int.le_ceil _), by
    have h := Int.ceil_lt_add_one (base + v * n)
    dsimp only [e₁, y₁]
    linarith⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : q - v = (e₁ - e₀) / n := by
    dsimp only [q, e₀, e₁]
    field_simp
    ring
  constructor
  · change |q - v| ≤ _
    rw [hq, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    exact abs_le.mpr ⟨by linarith [h₀.2, h₁.1], by linarith [h₀.1, h₁.2]⟩
  · intro t ht
    let a := (t : ℝ) / n
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have ha1 : a ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast ht)
    have hR : (y₀ : ℝ) + q * t - v * t = base + ((1 - a) * e₀ + a * e₁) := by
      have hEq : (y₀ : ℝ) + q * t - v * t = (y₀ : ℝ) + (q - v) * t := by ring
      rw [hEq, hq]
      dsimp only [e₀, a]
      ring
    have hLo : 0 ≤ (1 - a) * e₀ + a * e₁ :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) h₀.1) (mul_nonneg ha h₁.1)
    have hHi := add_le_add (mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.mpr ha1))
      (mul_le_mul_of_nonneg_left h₁.2 ha)
    change base ≤ (y₀ : ℝ) + q * t - v * t ∧ (y₀ : ℝ) + q * t - v * t ≤ base + 1
    rw [hR]
    exact ⟨by linarith, by linarith⟩

private theorem shift_of_columns {B : ℕ} (origin : ℤ) (a b : Fin B) (h : a ≤ b) :
    (column origin b : ℝ) - (column origin a : ℝ) = ((b.val - a.val : ℕ) : ℝ) := by
  have hab : a.val ≤ b.val := h
  unfold column
  push_cast
  rw [Nat.cast_sub hab]
  ring

private def lowerStaircase (n : ℕ) (H v : ℝ) : Wall n :=
  fullWall (fun t => ⌈H + v * (t.val : ℝ)⌉)

private def upperStaircase (n : ℕ) (H v : ℝ) : Wall n :=
  fullWall (fun t => ⌊H + v * (t.val : ℝ)⌋)

private theorem away_from_lowerStaircase {n : ℕ} {H v r a q : ℝ} (hv : 0 ≤ v) (hr : v + 2 < r / 2)
    (hChord : ∀ t : ℕ, t ≤ n → H + r ≤ a + q * t - v * t)
    {x : Fin (n + 1) → ℤ} (hx : x ∉ absoluteChordEvent a q (r / 2)) :
    StrictlyAway (lowerStaircase n H v) (Wall.absent n) x := by
  have hNear (t : Fin (n + 1)) : |(x t : ℝ) - a - q * (t.val : ℝ)| ≤ r / 2 :=
    not_lt.mp (fun h => hx ⟨t, h⟩)
  have hAbove (t : Fin (n + 1)) : H + v * (t.val : ℝ) + r / 2 ≤ (x t : ℝ) := by
    have h₁ := (abs_le.mp (hNear t)).1
    have h₂ := hChord t.val (Nat.le_of_lt_succ t.isLt)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t y hy
    have hY : (⌈H + v * (t.val : ℝ)⌉ : ℤ) = y := Option.some.inj hy
    have h := Int.ceil_lt_add_one (H + v * (t.val : ℝ))
    rw [hY] at h
    exact_mod_cast (show (y : ℝ) < (x t : ℝ) by linarith [hAbove t])
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    have hY : (⌈H + v * ((t.val + 1 : ℕ) : ℝ)⌉ : ℤ) = y := Option.some.inj hy
    have h := Int.ceil_lt_add_one (H + v * ((t.val + 1 : ℕ) : ℝ))
    rw [hY, Nat.cast_add, Nat.cast_one] at h
    have hA := hAbove t.castSucc
    change H + v * (t.val : ℝ) + r / 2 ≤ (x t.castSucc : ℝ) at hA
    exact_mod_cast (show (y : ℝ) < (x t.castSucc : ℝ) by nlinarith)
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)

private theorem away_from_upperStaircase {n : ℕ} {H v r a q : ℝ} (hv : 0 ≤ v) (hr : v + 2 < r / 2)
    (hChord : ∀ t : ℕ, t ≤ n → a + q * t - v * t ≤ H - r + 1)
    {x : Fin (n + 1) → ℤ} (hx : x ∉ absoluteChordEvent a q (r / 2)) :
    StrictlyAway (Wall.absent n) (upperStaircase n H v) x := by
  have hNear (t : Fin (n + 1)) : |(x t : ℝ) - a - q * (t.val : ℝ)| ≤ r / 2 :=
    not_lt.mp (fun h => hx ⟨t, h⟩)
  have hBelow (t : Fin (n + 1)) : (x t : ℝ) ≤ H + v * (t.val : ℝ) - r / 2 + 1 := by
    have h₁ := (abs_le.mp (hNear t)).2
    have h₂ := hChord t.val (Nat.le_of_lt_succ t.isLt)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    have hY : (⌊H + v * (t.val : ℝ)⌋ : ℤ) = y := Option.some.inj hy
    have h := Int.lt_floor_add_one (H + v * (t.val : ℝ))
    rw [hY] at h
    exact_mod_cast (show (x t : ℝ) < (y : ℝ) by linarith [hBelow t])
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    have hY : (⌊H + v * (t.val : ℝ)⌋ : ℤ) = y := Option.some.inj hy
    have h := Int.lt_floor_add_one (H + v * (t.val : ℝ))
    rw [hY] at h
    have hA := hBelow t.succ
    change (x t.succ : ℝ) ≤ H + v * ((t.val + 1 : ℕ) : ℝ) - r / 2 + 1 at hA
    rw [Nat.cast_add, Nat.cast_one] at hA
    exact_mod_cast (show (x t.succ : ℝ) < (y : ℝ) by nlinarith)

private theorem upperTail_subset_chord {n : ℕ} {H v r a q u : ℝ} (hu : 2 * (r + 1) ≤ u)
    (hChord : ∀ t : ℕ, t ≤ n → a + q * t - v * t ≤ H + r + 1) :
    upperTailEvent (n := n) v H u ⊆ absoluteChordEvent a q (u / 2) := by
  rintro x ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have h := hChord t.val (Nat.le_of_lt_succ t.isLt)
  have h' : u / 2 < (x t : ℝ) - a - q * (t.val : ℝ) := by linarith
  exact h'.trans_le (le_abs_self _)

private theorem lowerTail_subset_chord {n : ℕ} {H v r a q u : ℝ} (hu : 2 * (r + 1) ≤ u)
    (hChord : ∀ t : ℕ, t ≤ n → H - r ≤ a + q * t - v * t) :
    lowerTailEvent (n := n) v H u ⊆ absoluteChordEvent a q (u / 2) := by
  rintro x ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have h := hChord t.val (Nat.le_of_lt_succ t.isLt)
  have h' : u / 2 < -((x t : ℝ) - a - q * (t.val : ℝ)) := by linarith
  exact h'.trans_le (neg_le_abs _)

private def upperComparisonData {n B : ℕ} (a b : Fin B) (H v : ℝ) : Data 0 n B :=
  ⟨fun _ => a, fun _ => b, lowerStaircase n H v, Wall.absent n⟩

private def lowerComparisonData {n B : ℕ} (a b : Fin B) (H v : ℝ) : Data 0 n B :=
  ⟨fun _ => a, fun _ => b, Wall.absent n, upperStaircase n H v⟩

private theorem oneRank_eq_zero (j : Fin (0 + 1)) : j = 0 := by
  apply Fin.ext
  have h := j.isLt
  omega

private theorem upperComparison_ordered {n B : ℕ} {origin : ℤ} {D : Data 0 n B} {v H : ℝ}
    (hRef : UpperTailReference origin D v H) (a b : Fin B)
    (ha : H ≤ (column origin a : ℝ)) (hb : H + v * n ≤ (column origin b : ℝ)) :
    D.Ordered (upperComparisonData a b H v) := by
  constructor
  · intro j
    rw [oneRank_eq_zero j]
    apply (column_le_iff origin _ _).mp
    exact_mod_cast hRef.start.trans ha
  · intro j
    rw [oneRank_eq_zero j]
    apply (column_le_iff origin _ _).mp
    exact_mod_cast (show (column origin (D.finish 0) : ℝ) ≤ (column origin b : ℝ) from
      (sub_le_iff_le_add.mp hRef.finish).trans hb)
  · intro t y hy
    refine ⟨⌈H + v * (t.val : ℝ)⌉, rfl, ?_⟩
    exact_mod_cast (hRef.wallOrder t y hy).trans (Int.le_ceil _)
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    refine ⟨⌈H + v * (t.val + 1 : ℝ)⌉, ?_, ?_⟩
    · change some (⌈H + v * ((t.val + 1 : ℕ) : ℝ)⌉ : ℤ) = _
      rw [Nat.cast_add, Nat.cast_one]
    · exact_mod_cast (hRef.wallContact t y hy).trans (Int.le_ceil _)
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)

private theorem lowerComparison_ordered {n B : ℕ} {origin : ℤ} {D : Data 0 n B} {v H : ℝ}
    (hRef : LowerTailReference origin D v H) (a b : Fin B)
    (ha : (column origin a : ℝ) ≤ H) (hb : (column origin b : ℝ) ≤ H + v * n) :
    (lowerComparisonData a b H v).Ordered D := by
  constructor
  · intro j
    rw [oneRank_eq_zero j]
    apply (column_le_iff origin _ _).mp
    exact_mod_cast ha.trans hRef.start
  · intro j
    rw [oneRank_eq_zero j]
    apply (column_le_iff origin _ _).mp
    exact_mod_cast hb.trans (le_sub_iff_add_le.mp hRef.finish)
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    refine ⟨⌊H + v * (t.val : ℝ)⌋, rfl, ?_⟩
    exact_mod_cast (Int.floor_le _).trans (hRef.wallOrder t y hy)
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    refine ⟨⌊H + v * (t.val : ℝ)⌋, rfl, ?_⟩
    exact_mod_cast (Int.floor_le _).trans (hRef.wallContact t y hy)

private theorem upperReference_expand {n B B' : ℕ} {origin : ℤ} {D : Data 0 n B} {v H : ℝ}
    (hRef : UpperTailReference origin D v H) (shift : ℕ) (hW : shift + B ≤ B') :
    UpperTailReference (origin - shift) (D.expand shift hW) v H := by
  obtain ⟨hStart, hFinish⟩ := column_expand_endpoint origin D shift hW
  exact ⟨by rw [hStart]; exact hRef.start, by rw [hFinish]; exact hRef.finish,
    hRef.wallOrder, hRef.wallContact⟩

private theorem lowerReference_expand {n B B' : ℕ} {origin : ℤ} {D : Data 0 n B} {v H : ℝ}
    (hRef : LowerTailReference origin D v H) (shift : ℕ) (hW : shift + B ≤ B') :
    LowerTailReference (origin - shift) (D.expand shift hW) v H := by
  obtain ⟨hStart, hFinish⟩ := column_expand_endpoint origin D shift hW
  exact ⟨by rw [hStart]; exact hRef.start, by rw [hFinish]; exact hRef.finish,
    hRef.wallOrder, hRef.wallContact⟩

private theorem upperTail_increasing {n : ℕ} {v H u : ℝ} :
    ∀ ⦃x y : Fin (n + 1) → ℤ⦄, x ≤ y → x ∈ upperTailEvent v H u → y ∈ upperTailEvent v H u := by
  rintro x y hxy ⟨t, ht⟩
  refine ⟨t, ht.trans_le (sub_le_sub_right ?_ _)⟩
  exact_mod_cast hxy t

private theorem lowerTail_decreasing {n : ℕ} {v H u : ℝ} :
    ∀ ⦃x y : Fin (n + 1) → ℤ⦄, x ≤ y → y ∈ lowerTailEvent v H u → x ∈ lowerTailEvent v H u := by
  rintro x y hxy ⟨t, ht⟩
  refine ⟨t, (sub_le_sub_right ?_ _).trans_lt ht⟩
  exact_mod_cast hxy t

theorem roundedComparison_bounds {n B : ℕ} (hn : 0 < n) {alpha beta v base : ℝ}
    (hAlpha : 0 < alpha) (hV : v ∈ Icc alpha beta) (hN : 1 / (n : ℝ) ≤ alpha / 2)
    (origin : ℤ) (a b : Fin B) (ha : column origin a = ⌈base⌉) (hb : column origin b = ⌈base + v * n⌉) :
    let q := ((b.val - a.val : ℕ) : ℝ) / n
    a ≤ b ∧ q ∈ Icc (alpha / 2) (beta + 1) ∧
      ∀ t : ℕ, t ≤ n → base ≤ (column origin a : ℝ) + q * t - v * t ∧
      (column origin a : ℝ) + q * t - v * t ≤ base + 1 := by
  let q := ((column origin b : ℝ) - (column origin a : ℝ)) / n
  have hq : |q - v| ≤ 1 / (n : ℝ) := by
    dsimp only [q]
    rw [ha, hb]
    exact (roundedEndpoints_bounds hn base v).1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hInv : 1 / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr hn1
  have hQ : q ∈ Icc (alpha / 2) (beta + 1) :=
    ⟨by linarith [(abs_le.mp hq).1, hV.1], by linarith [(abs_le.mp hq).2, hV.2]⟩
  have hPos : 0 < q := (half_pos hAlpha).trans_le hQ.1
  have hAB : a ≤ b := by
    apply (column_le_iff origin _ _).mp
    have hh : 0 < (column origin b : ℝ) - (column origin a : ℝ) := (div_pos_iff_of_pos_right hnR).mp hPos
    exact_mod_cast (sub_pos.mp hh).le
  have hEq : ((b.val - a.val : ℕ) : ℝ) / n = q := by
    rw [← shift_of_columns origin a b hAB]
  rw [hEq]
  refine ⟨hAB, hQ, ?_⟩
  intro t ht
  dsimp only [q]
  rw [ha, hb]
  exact (roundedEndpoints_bounds hn base v).2 t ht

private theorem halfDeviationExponent {u n c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    Real.exp (-c * min ((u / 2) ^ 2 / n) (u / 2)) ≤
      Real.exp (-(c / 4) * min (u ^ 2 / n) u) := by
  have hM : min (u ^ 2 / n) u / 4 ≤ min ((u / 2) ^ 2 / n) (u / 2) := by
    apply le_min
    · calc
        _ ≤ (u ^ 2 / n) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        _ = _ := by ring
    · calc
        _ ≤ u / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ ≤ _ := by linarith
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -c * (min (u ^ 2 / n) u / 4) := mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr hc.le)
    _ = _ := by ring

private theorem comparisonWallTail {n B : ℕ} (W : Weights) (hW : W.admissible)
    (origin : ℤ) (D : Data 0 n B) (hn : 0 < n) (hend : D.start 0 ≤ D.finish 0)
    {C c k q u : ℝ} (hC : 0 < C) (hc : 0 < c) (hk : 1 ≤ k) (hu : 0 ≤ u)
    (hConstant : C * Real.exp (-c * k) ≤ 1 / 2)
    (hFree : ∀ s ≥ 0, scalarEventProbability W origin D.withoutWalls
      (absoluteChordEvent (column origin (D.start 0)) q s) ≤ C * Real.exp (-c * min (s ^ 2 / n) s))
    (hGood : (absoluteChordEvent (column origin (D.start 0)) q (k * Real.sqrt n))ᶜ ⊆
      {x | StrictlyAway D.lower D.upper x})
    (A : Set (Fin (n + 1) → ℤ)) (hA : A ⊆ absoluteChordEvent (column origin (D.start 0)) q (u / 2)) :
    0 < partition W origin D ∧ scalarEventProbability W origin D A ≤
      2 * C * Real.exp (-(c / 4) * min (u ^ 2 / n) u) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hRoot : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hRate : k ≤ min ((k * Real.sqrt n) ^ 2 / (n : ℝ)) (k * Real.sqrt n) := by
    apply le_min
    · rw [mul_pow, Real.sq_sqrt hnR.le, mul_div_cancel_right₀ _ hnR.ne']
      nlinarith [mul_le_mul_of_nonneg_left hk (zero_le_one.trans hk)]
    · exact le_mul_of_one_le_right (zero_le_one.trans hk) hRoot
  have hBad := hFree (k * Real.sqrt n) (by positivity : 0 ≤ k * Real.sqrt n)
  have hHalf : scalarEventProbability W origin D.withoutWalls
      (absoluteChordEvent (column origin (D.start 0)) q (k * Real.sqrt n)) ≤ 1 / 2 := by
    refine hBad.trans (le_trans ?_ hConstant)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hRate (neg_nonpos.mpr hc.le))) hC.le
  have hPart := partition_withoutWalls_pos W origin D hn hend
  have hAvoid := scalarEventProbability_mono_set W origin D.withoutWalls hGood
  rw [scalarEventProbability_compl W origin D.withoutWalls hPart] at hAvoid
  have hGoodProb : 1 / 2 ≤ scalarEventProbability W origin D.withoutWalls {x | StrictlyAway D.lower D.upper x} := by
    linarith
  obtain ⟨hPartition, hDom⟩ := scalarEventProbability_wall_le_twice W hW origin D hPart hGoodProb
  refine ⟨hPartition, (hDom A).trans ?_⟩
  have hA' := (scalarEventProbability_mono_set W origin D.withoutWalls hA).trans (hFree (u / 2) (by positivity))
  calc
    _ ≤ 2 * (C * Real.exp (-c * min ((u / 2) ^ 2 / (n : ℝ)) (u / 2))) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (halfDeviationExponent hu hc) (by positivity)

private def FreeScalarTailBound (W : Weights) (S : Set ℝ) (C c : ℝ) : Prop :=
  ∀ {n B : ℕ} (origin : ℤ) (D : Data 0 n B), 0 < n → D.start 0 ≤ D.finish 0 →
    let q := (((D.finish 0).val - (D.start 0).val : ℕ) : ℝ) / n
    q ∈ S → ∀ u : ℝ, 0 ≤ u →
      scalarEventProbability W origin D.withoutWalls (absoluteChordEvent (column origin (D.start 0)) q u) ≤
        C * Real.exp (-c * min (u ^ 2 / n) u)

private theorem upperTail_bound_for_large_threshold {n B : ℕ} (W : Weights) (hW : W.admissible)
    (origin : ℤ) (D : Data 0 n B) (hPart : 0 < partition W origin D) (hn : 0 < n)
    {alpha beta v H u C c k : ℝ} (hAlpha : 0 < alpha) (hV : v ∈ Icc alpha beta)
    (hN : 1 / (n : ℝ) ≤ alpha / 2) (hC : 0 < C) (hc : 0 < c) (hk : 1 ≤ k)
    (hkLarge : beta + 2 < k) (hConstant : C * Real.exp (-c * k) ≤ 1 / 2)
    (hFree : FreeScalarTailBound W (Icc (alpha / 2) (beta + 1)) C c)
    (hRef : UpperTailReference origin D v H) (hu : 2 * (2 * k * Real.sqrt n + 1) ≤ u) :
    scalarEventProbability W origin D (upperTailEvent v H u) ≤
      2 * C * Real.exp (-(c / 4) * min (u ^ 2 / n) u) := by
  let r := 2 * k * Real.sqrt n
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hrHalf : r / 2 = k * Real.sqrt n := by dsimp only [r]; ring
  have hv : 0 ≤ v := hAlpha.le.trans hV.1
  have hRoot : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hMargin : v + 2 < r / 2 := by
    rw [hrHalf]
    exact ((add_le_add_right hV.2 2).trans_lt hkLarge).trans_le
      (le_mul_of_one_le_right (zero_le_one.trans hk) hRoot)
  let y₀ : ℤ := ⌈H + r⌉
  let y₁ : ℤ := ⌈H + r + v * n⌉
  obtain ⟨shift, B', hWidth, a, b, ha, hb⟩ := expand_has_endpoints origin y₀ y₁ B
  let base := origin - (shift : ℤ)
  let old := D.expand shift hWidth
  let new : Data 0 n B' := upperComparisonData a b H v
  let q := ((b.val - a.val : ℕ) : ℝ) / n
  obtain ⟨hAB, hQ, hChord⟩ := roundedComparison_bounds hn hAlpha hV hN base a b ha hb
  have hAvoid : (absoluteChordEvent (column base (new.start 0)) q (k * Real.sqrt n))ᶜ ⊆
      {x | StrictlyAway new.lower new.upper x} := by
    intro x hx
    apply away_from_lowerStaircase hv hMargin (fun t ht => (hChord t ht).1)
    rwa [hrHalf]
  have hA : upperTailEvent (n := n) v H u ⊆ absoluteChordEvent (column base (new.start 0)) q (u / 2) :=
    upperTail_subset_chord hu (fun t ht => (hChord t ht).2)
  have hu0 : 0 ≤ u := (by nlinarith : 0 ≤ 2 * (r + 1)).trans hu
  obtain ⟨hNewPart, hBound⟩ := comparisonWallTail W hW base new hn hAB hC hc hk hu0 hConstant
    (hFree base new hn hAB hQ) hAvoid _ hA
  have hOrd : old.Ordered new := upperComparison_ordered (upperReference_expand hRef shift hWidth) a b
    (by rw [ha]; exact (le_add_of_nonneg_right hr).trans (Int.le_ceil _))
    (by rw [hb]; exact (by dsimp only [y₁]; linarith [Int.le_ceil (H + r + v * (n : ℝ))]))
  have hOldPart : 0 < partition W base old := by dsimp only [base, old]; rwa [partition_expand]
  rw [← scalarEventProbability_expand W origin D shift hWidth]
  exact (scalarEventProbability_increasing_data W hW base hOrd hOldPart hNewPart _ upperTail_increasing).trans hBound

private theorem lowerTail_bound_for_large_threshold {n B : ℕ} (W : Weights) (hW : W.admissible)
    (origin : ℤ) (D : Data 0 n B) (hPart : 0 < partition W origin D) (hn : 0 < n)
    {alpha beta v H u C c k : ℝ} (hAlpha : 0 < alpha) (hV : v ∈ Icc alpha beta)
    (hN : 1 / (n : ℝ) ≤ alpha / 2) (hC : 0 < C) (hc : 0 < c) (hk : 1 ≤ k)
    (hkLarge : beta + 2 < k) (hConstant : C * Real.exp (-c * k) ≤ 1 / 2)
    (hFree : FreeScalarTailBound W (Icc (alpha / 2) (beta + 1)) C c)
    (hRef : LowerTailReference origin D v H) (hu : 2 * (2 * k * Real.sqrt n + 1) ≤ u) :
    scalarEventProbability W origin D (lowerTailEvent v H u) ≤
      2 * C * Real.exp (-(c / 4) * min (u ^ 2 / n) u) := by
  let r := 2 * k * Real.sqrt n
  have hrHalf : r / 2 = k * Real.sqrt n := by dsimp only [r]; ring
  have hv : 0 ≤ v := hAlpha.le.trans hV.1
  have hRoot : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hMargin : v + 2 < r / 2 := by
    rw [hrHalf]
    exact ((add_le_add_right hV.2 2).trans_lt hkLarge).trans_le
      (le_mul_of_one_le_right (zero_le_one.trans hk) hRoot)
  have hr : 1 ≤ r := by linarith
  let y₀ : ℤ := ⌈H - r⌉
  let y₁ : ℤ := ⌈H - r + v * n⌉
  obtain ⟨shift, B', hWidth, a, b, ha, hb⟩ := expand_has_endpoints origin y₀ y₁ B
  let base := origin - (shift : ℤ)
  let old := D.expand shift hWidth
  let new : Data 0 n B' := lowerComparisonData a b H v
  let q := ((b.val - a.val : ℕ) : ℝ) / n
  obtain ⟨hAB, hQ, hChord⟩ := roundedComparison_bounds hn hAlpha hV hN base a b ha hb
  have hAvoid : (absoluteChordEvent (column base (new.start 0)) q (k * Real.sqrt n))ᶜ ⊆
      {x | StrictlyAway new.lower new.upper x} := by
    intro x hx
    apply away_from_upperStaircase hv hMargin (fun t ht => (hChord t ht).2)
    rwa [hrHalf]
  have hA : lowerTailEvent (n := n) v H u ⊆ absoluteChordEvent (column base (new.start 0)) q (u / 2) :=
    lowerTail_subset_chord hu (fun t ht => (hChord t ht).1)
  have hu0 : 0 ≤ u := (by linarith : 0 ≤ 2 * (r + 1)).trans hu
  obtain ⟨hNewPart, hBound⟩ := comparisonWallTail W hW base new hn hAB hC hc hk hu0 hConstant
    (hFree base new hn hAB hQ) hAvoid _ hA
  have hOrd : new.Ordered old := lowerComparison_ordered (lowerReference_expand hRef shift hWidth) a b
    (by rw [ha]; dsimp only [y₀]; linarith [Int.ceil_lt_add_one (H - r)])
    (by rw [hb]; dsimp only [y₁]; linarith [Int.ceil_lt_add_one (H - r + v * (n : ℝ))])
  have hOldPart : 0 < partition W base old := by dsimp only [base, old]; rwa [partition_expand]
  rw [← scalarEventProbability_expand W origin D shift hWidth]
  exact (scalarEventProbability_decreasing_data W hW base hOrd hNewPart hOldPart _ lowerTail_decreasing).trans hBound

private theorem scalarEventProbability_eq_zero_of_impossible {n B : ℕ} (W : Weights) (origin : ℤ)
    (D : Data 0 n B) (A : Set (Fin (n + 1) → ℤ))
    (h : ∀ x, Allowed origin D x → scalarColumns origin x ∉ A) :
    scalarEventProbability W origin D A = 0 := by
  classical
  unfold scalarEventProbability eventProbability
  have hZero : (∑ x ∈ Finset.univ.filter (fun x => scalarColumns origin x ∈ A), weight W origin D x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    refine le_antisymm (le_of_not_gt ?_) (weight_nonneg _ _ _ _)
    intro hPos
    exact (h x ((weight_pos_iff _ _ _ _).mp hPos)) (Finset.mem_filter.mp hx).2
  rw [hZero, zero_div]

private theorem upperTail_zero_if_large {n B : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    {v H u : ℝ} (hv : 0 ≤ v) (hRef : UpperTailReference origin D v H) (hu : v * n ≤ u) :
    scalarEventProbability W origin D (upperTailEvent v H u) = 0 := by
  apply scalarEventProbability_eq_zero_of_impossible
  rintro x hx ⟨t, ht⟩
  have hSupport := scalarEndpointSupport_of_allowed origin D hx
  have hCol := (column_le_iff origin (x (0, t)) (x (0, Fin.last n))).mpr (hSupport.2.2 (Fin.le_last t))
  rw [hSupport.2.1] at hCol
  change H + u < (column origin (x (0, t)) : ℝ) - v * (t.val : ℝ) at ht
  have hx' : (column origin (x (0, t)) : ℝ) ≤ (column origin (D.finish 0) : ℝ) := by exact_mod_cast hCol
  have ht0 : 0 ≤ v * (t.val : ℝ) := by positivity
  linarith [hRef.finish]

private theorem lowerTail_zero_if_large {n B : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    {v H u : ℝ} (hv : 0 ≤ v) (hRef : LowerTailReference origin D v H) (hu : v * n ≤ u) :
    scalarEventProbability W origin D (lowerTailEvent v H u) = 0 := by
  apply scalarEventProbability_eq_zero_of_impossible
  rintro x hx ⟨t, ht⟩
  have hSupport := scalarEndpointSupport_of_allowed origin D hx
  have hCol := (column_le_iff origin (x (0, 0)) (x (0, t))).mpr (hSupport.2.2 (Fin.zero_le t))
  rw [hSupport.1] at hCol
  change (column origin (x (0, t)) : ℝ) - v * (t.val : ℝ) < H - u at ht
  have hx' : (column origin (D.start 0) : ℝ) ≤ (column origin (x (0, t)) : ℝ) := by exact_mod_cast hCol
  have htN : (t.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ t.isLt
  linarith [hRef.start, mul_le_mul_of_nonneg_left htN hv]

private theorem smallThreshold_exponent {n : ℕ} (hn : 0 < n) {k u : ℝ} (hu : 0 ≤ u)
    (hSmall : u < 2 * (2 * k * Real.sqrt n + 1)) :
    min (u ^ 2 / (n : ℝ)) u ≤ (4 * k + 2) ^ 2 := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hS : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hU : u ≤ (4 * k + 2) * Real.sqrt n := by nlinarith
  refine (min_le_left _ _).trans ((div_le_iff₀ hN).mpr ?_)
  have hSq := pow_le_pow_left₀ hu hU 2
  simpa only [mul_pow, Real.sq_sqrt hN.le] using hSq

private theorem exists_comparisonMargin {beta C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ k ≥ 1, beta + 2 < k ∧ C * Real.exp (-c * k) ≤ 1 / 2 := by
  let k := max (beta + 3) (max 1 (Real.log (2 * C) / c))
  have hK : 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hL : beta + 2 < k := (by linarith : beta + 2 < beta + 3).trans_le (le_max_left _ _)
  have hR : Real.log (2 * C) ≤ c * k := by
    have h := (le_max_right (1 : ℝ) (Real.log (2 * C) / c)).trans (le_max_right (beta + 3) _)
    exact (div_le_iff₀' hc).mp h
  have hExp := Real.exp_le_exp.mpr (neg_le_neg hR)
  rw [Real.exp_neg (Real.log (2 * C)), Real.exp_log (by positivity : 0 < 2 * C)] at hExp
  refine ⟨k, hK, hL, ?_⟩
  rw [show -c * k = -(c * k) by ring]
  refine (mul_le_mul_of_nonneg_left hExp hC.le).trans_eq ?_
  field_simp [hC.ne']

set_option maxHeartbeats 600000 in
/-- Lemma 5.6 with the predecessor correction: both scalar row-bridge tails
have the Bernstein rate uniformly over a compact positive range of slopes. -/
theorem exists_corrected_scalarWall_tail (W : Weights) (hW : W.admissible) {S : Set ℝ}
    (hS : IsCompact S) (hPos : S ⊆ Ioi 0) :
    ∃ C > 0, ∃ c > 0, ∀ {n B : ℕ} (origin : ℤ) (D : Data 0 n B),
      0 < partition W origin D → 0 < n → ∀ {v Hplus Hminus u : ℝ}, v ∈ S → 0 ≤ u →
      UpperTailReference origin D v Hplus → LowerTailReference origin D v Hminus →
      scalarEventProbability W origin D (upperTailEvent v Hplus u) +
        scalarEventProbability W origin D (lowerTailEvent v Hminus u) ≤
        C * Real.exp (-c * min (u ^ 2 / (n : ℝ)) u) := by
  by_cases hNE : S.Nonempty
  · obtain ⟨alpha, ha⟩ := hS.exists_isLeast hNE
    obtain ⟨beta, hb⟩ := hS.exists_isGreatest hNE
    have hAlpha : 0 < alpha := hPos ha.1
    have hBeta : 0 < beta := hPos hb.1
    let T := Icc (alpha / 2) (beta + 1)
    have hT : T ⊆ Ioi 0 := fun _ ht => (half_pos hAlpha).trans_le ht.1
    obtain ⟨C₀, hC₀, c₀, hc₀, hFree⟩ := exists_freeScalarDeviation_tail W (S := T) isCompact_Icc hT
    obtain ⟨k, hk, hkLarge, hkHalf⟩ := exists_comparisonMargin (beta := beta) hC₀ hc₀
    let c := c₀ / 4
    let R := max ((4 * k + 2) ^ 2) (beta * (2 / alpha))
    let M := max (2 * C₀) (Real.exp (c * R))
    have hc : 0 < c := by dsimp only [c]; positivity
    have hM : 0 < M := (Real.exp_pos _).trans_le (le_max_right _ _)
    refine ⟨2 * M, by positivity, c, hc, ?_⟩
    intro n B origin D hD hn v Hplus Hminus u hv hu hUpper hLower
    have hN : 0 < (n : ℝ) := by exact_mod_cast hn
    have hV : v ∈ Icc alpha beta := ⟨ha.2 hv, hb.2 hv⟩
    have hV0 : 0 ≤ v := hAlpha.le.trans hV.1
    let t := min (u ^ 2 / (n : ℝ)) u
    have hAbsorb (ht : t ≤ R) : 1 ≤ M * Real.exp (-c * t) := by
      calc
        _ ≤ Real.exp (c * R + -c * t) := Real.one_le_exp_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht hc.le])
        _ = Real.exp (c * R) * Real.exp (-c * t) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    by_cases hSize : 1 / (n : ℝ) ≤ alpha / 2
    · by_cases hBig : 2 * (2 * k * Real.sqrt n + 1) ≤ u
      · have hUpper' := upperTail_bound_for_large_threshold W hW origin D hD hn hAlpha hV hSize hC₀ hc₀
          hk hkLarge hkHalf hFree hUpper hBig
        have hLower' := lowerTail_bound_for_large_threshold W hW origin D hD hn hAlpha hV hSize hC₀ hc₀
          hk hkLarge hkHalf hFree hLower hBig
        have hCap : 2 * C₀ * Real.exp (-c * t) ≤ M * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        rw [mul_assoc, two_mul]
        exact add_le_add (hUpper'.trans hCap) (hLower'.trans hCap)
      · have ht : t ≤ R := (smallThreshold_exponent hn hu (lt_of_not_ge hBig)).trans (le_max_left _ _)
        rw [mul_assoc, two_mul]
        exact add_le_add ((scalarEventProbability_le_one W origin D hD _).trans (hAbsorb ht))
          ((scalarEventProbability_le_one W origin D hD _).trans (hAbsorb ht))
    · by_cases hBig : v * (n : ℝ) ≤ u
      · rw [upperTail_zero_if_large W origin D hV0 hUpper hBig, lowerTail_zero_if_large W origin D hV0 hLower hBig]
        rw [zero_add]
        positivity
      · have hSmall : (n : ℝ) ≤ 2 / alpha := by
          have h := (lt_div_iff₀ hN).mp (lt_of_not_ge hSize)
          exact (le_div_iff₀ hAlpha).mpr (by nlinarith)
        have ht : t ≤ R := (min_le_right _ _).trans
          ((le_of_lt (lt_of_not_ge hBig)).trans ((mul_le_mul hV.2 hSmall hN.le hBeta.le).trans (le_max_right _ _)))
        rw [mul_assoc, two_mul]
        exact add_le_add ((scalarEventProbability_le_one W origin D hD _).trans (hAbsorb ht))
          ((scalarEventProbability_le_one W origin D hD _).trans (hAbsorb ht))
  · refine ⟨1, one_pos, 1, one_pos, ?_⟩
    intro _ _ _ _ _ _ v _ _ _ hv
    exact (hNE ⟨v, hv⟩).elim

def Wall.orderRows {n : ℕ} (w : Wall n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun t => w.orderActive t = true

def Wall.lowerReadRows {n : ℕ} (w : Wall n) : Finset (Fin (n + 1)) :=
  w.orderRows ∪ (Finset.univ.filter fun t => w.contactActive t = true).image Fin.succ

/-- Rows read by the upper order and staggered contact factors. -/
def Wall.upperReadRows {n : ℕ} (w : Wall n) : Finset (Fin (n + 1)) :=
  w.orderRows ∪ (Finset.univ.filter fun t => w.contactActive t = true).image Fin.castSucc

theorem Wall.lowerReadRows_eq_orderRows {n : ℕ} (w : Wall n)
    (h : ∀ t, w.contactActive t = true → w.orderActive t.succ = true) :
    w.lowerReadRows = w.orderRows := by
  apply Finset.union_eq_left.mpr
  rintro _ hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h t (Finset.mem_filter.mp ht).2⟩

private def scalarReferenceHeights {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (v : ℝ)
    (w : Wall n) (rows : Finset (Fin (n + 1))) : Finset ℝ := by
  classical
  exact insert (column origin (D.start 0) : ℝ) (insert ((column origin (D.finish 0) : ℝ) - v * n)
    (rows.image fun t => (w.height t : ℝ) - v * (t.val : ℝ)))

private theorem scalarReferenceHeights_nonempty {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (v : ℝ)
    (w : Wall n) (rows : Finset (Fin (n + 1))) : (scalarReferenceHeights origin D v w rows).Nonempty := by
  classical
  exact Finset.insert_nonempty _ _

def upperTailReferenceHeight {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (v : ℝ) : ℝ :=
  (scalarReferenceHeights origin D v D.lower D.lower.lowerReadRows).max'
    (scalarReferenceHeights_nonempty origin D v D.lower D.lower.lowerReadRows)

/-- The corrected `H⁻` from Lemma 5.6, using every predecessor row read by an
active upper-wall contact factor. -/
def lowerTailReferenceHeight {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (v : ℝ) : ℝ :=
  (scalarReferenceHeights origin D v D.upper D.upper.upperReadRows).min'
    (scalarReferenceHeights_nonempty origin D v D.upper D.upper.upperReadRows)

private theorem readOrder {n : ℕ} (w : Wall n) (t : Fin (n + 1)) {y : ℤ}
    (h : w.orderAt t = some y) : w.orderActive t = true ∧ w.height t = y := by
  unfold Wall.orderAt at h
  split_ifs at h with ht
  exact ⟨ht, Option.some.inj h⟩

private theorem readLowerContact {n : ℕ} (w : Wall n) (t : Fin n) {y : ℤ}
    (h : w.lowerContactAt t = some y) : w.contactActive t = true ∧ w.height t.succ = y := by
  unfold Wall.lowerContactAt at h
  split_ifs at h with ht
  exact ⟨ht, Option.some.inj h⟩

private theorem readUpperContact {n : ℕ} (w : Wall n) (t : Fin n) {y : ℤ}
    (h : w.upperContactAt t = some y) : w.contactActive t = true ∧ w.height t.castSucc = y := by
  unfold Wall.upperContactAt at h
  split_ifs at h with ht
  exact ⟨ht, Option.some.inj h⟩

theorem upperTailReferenceHeight_is_reference {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (v : ℝ) :
    UpperTailReference origin D v (upperTailReferenceHeight origin D v) := by
  classical
  let S := scalarReferenceHeights origin D v D.lower D.lower.lowerReadRows
  have hMax {z : ℝ} (hz : z ∈ S) : z ≤ upperTailReferenceHeight origin D v := Finset.le_max' S z hz
  have hHeight {row : Fin (n + 1)} (hr : row ∈ D.lower.lowerReadRows) :
      (D.lower.height row : ℝ) ≤ upperTailReferenceHeight origin D v + v * (row.val : ℝ) :=
    sub_le_iff_le_add.mp (hMax (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))))
  constructor
  · exact hMax (Finset.mem_insert_self _ _)
  · exact hMax (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · intro t y hy
    obtain ⟨hActive, hY⟩ := readOrder D.lower t hy
    rw [← hY]
    exact hHeight (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hActive⟩))
  · intro t y hy
    obtain ⟨hActive, hY⟩ := readLowerContact D.lower t hy
    rw [← hY]
    have h := hHeight (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hActive⟩)))
    simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using h

theorem lowerTailReferenceHeight_is_reference {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (v : ℝ) :
    LowerTailReference origin D v (lowerTailReferenceHeight origin D v) := by
  classical
  let S := scalarReferenceHeights origin D v D.upper D.upper.upperReadRows
  have hMin {z : ℝ} (hz : z ∈ S) : lowerTailReferenceHeight origin D v ≤ z := Finset.min'_le S z hz
  have hHeight {row : Fin (n + 1)} (hr : row ∈ D.upper.upperReadRows) :
      lowerTailReferenceHeight origin D v + v * (row.val : ℝ) ≤ (D.upper.height row : ℝ) :=
    le_sub_iff_add_le.mp (hMin (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))))
  constructor
  · exact hMin (Finset.mem_insert_self _ _)
  · exact hMin (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · intro t y hy
    obtain ⟨hActive, hY⟩ := readOrder D.upper t hy
    rw [← hY]
    exact hHeight (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hActive⟩))
  · intro t y hy
    obtain ⟨hActive, hY⟩ := readUpperContact D.upper t hy
    rw [← hY]
    exact hHeight (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hActive⟩)))

/-- Canonical form of the corrected Lemma 5.6 for the actual row-bridge factors. -/
theorem exists_corrected_scalarWall_tail_canonical (W : Weights) (hW : W.admissible) {S : Set ℝ}
    (hS : IsCompact S) (hPos : S ⊆ Ioi 0) :
    ∃ C > 0, ∃ c > 0, ∀ {n B : ℕ} (origin : ℤ) (D : Data 0 n B),
      0 < partition W origin D → 0 < n → ∀ {v u : ℝ}, v ∈ S → 0 ≤ u →
      scalarEventProbability W origin D (upperTailEvent v (upperTailReferenceHeight origin D v) u) +
        scalarEventProbability W origin D (lowerTailEvent v (lowerTailReferenceHeight origin D v) u) ≤
        C * Real.exp (-c * min (u ^ 2 / (n : ℝ)) u) := by
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_corrected_scalarWall_tail W hW hS hPos
  refine ⟨C, hC, c, hc, ?_⟩
  intro _ _ origin D hD hn v u hv hu
  exact hTail origin D hD hn hv hu (upperTailReferenceHeight_is_reference origin D v)
    (lowerTailReferenceHeight_is_reference origin D v)

end

end SixVertexJams.RowBridge
