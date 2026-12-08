import SixVertexJams.GeometricRectangleRestriction
import SixVertexJams.GeometricRectangularDecay
import SixVertexJams.LPPIndependentExtensionBound

/-! # Upper bound for a block of endpoints in one row -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory
open scoped ENNReal

noncomputable section

def columnSuffix {m : ℕ} (i : Fin (m + 1)) : Fin (m - i.val + 1) ↪ Fin (m + 1) where
  toFun k := ⟨i.val + k.val, by have := k.isLt; have := i.isLt; omega⟩
  inj' := by
    intro k l h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only at this
    omega

def suffixBulk {m r : ℕ} (i : Fin (m + 1)) (w : Fin (r + 1) → Fin (m + 1) → ℕ) :
    Fin (r + 1) → Fin (m - i.val + 1) → ℕ :=
  restrictGeometricBulk (columnSuffix i) (Function.Embedding.refl _) w

private theorem interiorHeight_pre_append {m n r : ℕ} (pre : Fin (n + 1) → Fin (m + 1) → ℕ)
    (post : Fin (r + 1) → Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    interiorHeight (gridWeight (Fin.append pre post)) i n =
      interiorHeight (gridWeight pre) i n := by
  apply interiorHeight_congr_on
  intro a ha b hb
  let ia : Fin (m + 1) := ⟨a, by have := i.isLt; omega⟩
  let ib : Fin (n + 1) := ⟨b, by omega⟩
  change gridWeight (Fin.append pre post) ia (Fin.castAdd (r + 1) ib) =
    gridWeight pre ia ib
  rw [gridWeight_apply, gridWeight_apply, Fin.append_left]

private theorem interiorHeight_post_append {m n r : ℕ} (pre : Fin (n + 1) → Fin (m + 1) → ℕ)
    (post : Fin (r + 1) → Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    interiorHeight (fun u v => gridWeight (Fin.append pre post) (i.val + u) (n + 1 + v)) (m - i.val) r =
      interiorHeight (gridWeight (suffixBulk i post)) (m - i.val) r := by
  apply interiorHeight_congr_on
  intro a ha b hb
  let ia : Fin (m - i.val + 1) := ⟨a, by omega⟩
  let ib : Fin (r + 1) := ⟨b, by omega⟩
  change gridWeight (Fin.append pre post) (columnSuffix i ia) (Fin.natAdd (n + 1) ib) =
    gridWeight (suffixBulk i post) ia ib
  rw [gridWeight_apply, gridWeight_apply, Fin.append_right]
  rfl

theorem appendRows_rectangular_continuation {m n r : ℕ} (pre : Fin (n + 1) → Fin (m + 1) → ℕ)
    (post : Fin (r + 1) → Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    interiorHeight (gridWeight pre) i n +
      interiorHeight (gridWeight (suffixBulk i post)) (m - i.val) r ≤
        interiorHeight (gridWeight (Fin.append pre post)) m (n + 1 + r) := by
  have h := interiorHeight_add_extension_le (gridWeight (Fin.append pre post)) i.val n
    (m - i.val) r
  rw [interiorHeight_pre_append, interiorHeight_post_append, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
  exact h

theorem map_appendRows_geometricBulk (m n r : ℕ) {d : ℝ≥0∞} (hd : d < 1) :
    ((geometricBulkLaw m n d).prod (geometricBulkLaw m r d)).map
      (fun z : (Fin n → Fin m → ℕ) × (Fin r → Fin m → ℕ) => Fin.append z.1 z.2) =
    geometricBulkLaw m (n + r) d := by
  rw [← (measurePreserving_geometricBulk_splitRows m n r hd).map_eq,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have h : ((fun z : (Fin n → Fin m → ℕ) × (Fin r → Fin m → ℕ) => Fin.append z.1 z.2) ∘
      (fun w : Fin (n + r) → Fin m → ℕ =>
        ((fun j : Fin n => w (Fin.castAdd r j)), fun j : Fin r => w (Fin.natAdd n j)))) = id := by
    funext w
    exact Fin.append_castAdd_natAdd
  rw [h, Measure.map_id]

/-- Bound a centered block maximum by the upper tail at a common terminal point.
The lower-tail requirement concerns only ordinary near-diagonal rectangular
last passage, in fresh rows and with dimensions depending on the starting column. -/
theorem geometricBulk_block_upper_of_continuation (m n r : ℕ) {d : ℝ≥0∞} (hd : d < 1)
    (B : Set (Fin (m + 1))) (μ₀ : ℝ) (hμ₀ : 0 ≤ μ₀) {z C : ℝ} {p : ℝ≥0∞}
    (hCont : ∀ i ∈ B, p ≤ geometricBulkLaw (m - i.val + 1) (r + 1) d
      {w | -C ≤ (interiorHeight (gridWeight w) (m - i.val) r : ℝ) -
        ((m - i.val + 1 : ℕ) + (r + 1 : ℕ) : ℝ) * μ₀}) :
    p * geometricBulkLaw (m + 1) (n + 1) d
      {w | ∃ i ∈ B, z ≤ (interiorHeight (gridWeight w) i n : ℝ) -
        ((i.val + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * μ₀} ≤
    geometricBulkLaw (m + 1) ((n + 1) + (r + 1)) d
      {w | z - C ≤ (interiorHeight (gridWeight w) m (n + 1 + r) : ℝ) -
        ((m + 1 : ℕ) + (n + 1 : ℕ) + (r + 1 : ℕ) : ℝ) * μ₀} := by
  let α := Fin (n + 1) → Fin (m + 1) → ℕ
  let β := Fin (r + 1) → Fin (m + 1) → ℕ
  let μ := geometricBulkLaw (m + 1) (n + 1) d
  let ν := geometricBulkLaw (m + 1) (r + 1) d
  let f (i : B) (w : α) :=
    (interiorHeight (gridWeight w) i.val n : ℝ) - ((i.val.val + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * μ₀
  let g (i : B) (w : β) :=
    (interiorHeight (gridWeight (suffixBulk i.val w)) (m - i.val.val) r : ℝ) -
      ((m - i.val.val + 1 : ℕ) + (r + 1 : ℕ) : ℝ) * μ₀
  let H (w : Fin ((n + 1) + (r + 1)) → Fin (m + 1) → ℕ) :=
    (interiorHeight (gridWeight w) m (n + 1 + r) : ℝ) -
      ((m + 1 : ℕ) + (n + 1 : ℕ) + (r + 1 : ℕ) : ℝ) * μ₀
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_geometricBulkLaw (m + 1) (r + 1) hd
  have hDom (i : B) (x : α) (y : β) : f i x + g i y ≤ H (Fin.append x y) := by
    have h := appendRows_rectangular_continuation x y i.val
    have h' : (interiorHeight (gridWeight x) i.val n : ℝ) +
      (interiorHeight (gridWeight (suffixBulk i.val y)) (m - i.val.val) r : ℝ) ≤
      (interiorHeight (gridWeight (Fin.append x y)) m (n + 1 + r) : ℝ) := by exact_mod_cast h
    have hi := Nat.sub_add_cancel (Nat.le_of_lt_succ i.val.isLt)
    have he : ((m - i.val.val : ℕ) : ℝ) + (i.val.val : ℝ) = m := by exact_mod_cast hi
    dsimp only [f, g, H]
    push_cast
    nlinarith only [h', mul_nonneg hμ₀ (show 0 ≤ (1 : ℝ) by norm_num), congr_arg (· * μ₀) he]
  have hFresh (i : B) : p ≤ ν {y | -C ≤ g i y} := by
    have hr := measurePreserving_restrictGeometricBulk (columnSuffix i.val) (Function.Embedding.refl (Fin (r + 1))) hd
    let A := {w : Fin (r + 1) → Fin (m - i.val.val + 1) → ℕ | -C ≤
        (interiorHeight (gridWeight w) (m - i.val.val) r : ℝ) -
        ((m - i.val.val + 1 : ℕ) + (r + 1 : ℕ) : ℝ) * μ₀}
    have hA : MeasurableSet A := (Set.to_countable A).measurableSet
    change p ≤ geometricBulkLaw (m + 1) (r + 1) d
      ((restrictGeometricBulk (columnSuffix i.val) (Function.Embedding.refl (Fin (r + 1)))) ⁻¹' A)
    rw [← Measure.map_apply hr.measurable hA, hr.map_eq]
    exact hCont i.val i.property
  have hBlock := measure_block_upper_mul_le_of_extension μ ν (f := f) (g := g) (z := z)
    (H := fun w => H (Fin.append w.1 w.2)) ((Set.to_countable _).measurableSet)
    (measurable_of_countable _) hDom hFresh
  have hEvent : {x : α | ∃ i : B, z ≤ f i x} =
      {x | ∃ i ∈ B, z ≤ (interiorHeight (gridWeight x) i n : ℝ) -
        ((i.val + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * μ₀} := by
    ext x
    change (∃ i : B, z ≤ f i x) ↔ (∃ i : Fin (m+1), i ∈ B ∧
      z ≤ (interiorHeight (gridWeight x) i n : ℝ) -
        ((i.val + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * μ₀)
    simp only [Subtype.exists, f, exists_prop]
  rw [hEvent] at hBlock
  let D := {w | z - C ≤ H w}
  have hD : MeasurableSet D := (Set.to_countable D).measurableSet
  rw [← map_appendRows_geometricBulk (m + 1) (n + 1) (r + 1) hd,
    Measure.map_apply (measurable_of_countable _) hD]
  exact hBlock

end

end SixVertexJams.GeometricLPP
