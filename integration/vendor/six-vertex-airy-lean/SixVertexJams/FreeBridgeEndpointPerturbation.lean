import SixVertexJams.RescaledOrderedBridgeCoupling
import SixVertexJams.FreeBridgeExtremalTails

/-!
# Lattice endpoint perturbations for free bridges

Translating each rank by a time-independent displacement preserves its
step constraints. Antitone displacements strengthen the ordering and
staggered contact constraints.
-/

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory Probe Brownian LineEnsemble
open scoped Topology

noncomputable section

def translatedSite {B : ℕ} (x : Fin B) (c : ℤ)
    (h₀ : 0 ≤ (x.val : ℤ) + c) (hB : (x.val : ℤ) + c < B) : Fin B :=
  ⟨((x.val : ℤ) + c).toNat, by
    have hh := Int.toNat_of_nonneg h₀
    exact_mod_cast show (((x.val : ℤ) + c).toNat : ℤ) < B from hh ▸ hB⟩

@[simp] theorem translatedSite_cast {B : ℕ} (x : Fin B) (c : ℤ)
    (h₀ : 0 ≤ (x.val : ℤ) + c) (hB : (x.val : ℤ) + c < B) :
    ((translatedSite x c h₀ hB).val : ℤ) = (x.val : ℤ) + c :=
  Int.toNat_of_nonneg h₀

theorem monotone_allowed_row {m n B : ℕ} {o : ℤ} {D : Data m n B}
    {z : Array m n B} (hz : Allowed o D z) (j : Fin (m + 1)) : Monotone (fun t => z (j, t)) :=
  Fin.monotone_iff_le_succ.mpr fun t => hz (.step j t)

theorem start_le_finish_of_partition_pos {m n B : ℕ} {W : Weights} {o : ℤ} {D : Data m n B}
    (hD : 0 < partition W o D) (j : Fin (m + 1)) : D.start j ≤ D.finish j := by
  obtain ⟨z, hz⟩ := partition_pos_iff_feasible.mp hD
  have h : z (j, 0) ≤ z (j, Fin.last n) := (monotone_allowed_row hz j) (Fin.zero_le (Fin.last n))
  rwa [show z (j, 0) = D.start j from hz (.start j),
    show z (j, Fin.last n) = D.finish j from hz (.finish j)] at h

structure EndpointTranslation {m n B : ℕ} (D : Data m n B) (c : Fin (m + 1) → ℤ) : Prop where
  start_nonneg : ∀ j, 0 ≤ ((D.start j).val : ℤ) + c j
  start_lt : ∀ j, ((D.start j).val : ℤ) + c j < B
  finish_nonneg : ∀ j, 0 ≤ ((D.finish j).val : ℤ) + c j
  finish_lt : ∀ j, ((D.finish j).val : ℤ) + c j < B

def translateFreeEndpoints {m n B : ℕ} (D : Data m n B) (c : Fin (m + 1) → ℤ)
    (h : EndpointTranslation D c) : Data m n B :=
  ⟨fun j => translatedSite (D.start j) (c j) (h.start_nonneg j) (h.start_lt j),
    fun j => translatedSite (D.finish j) (c j) (h.finish_nonneg j) (h.finish_lt j),
    Wall.absent n, Wall.absent n⟩

theorem column_translateFreeEndpoints_start {m n B : ℕ} (o : ℤ) (D : Data m n B)
    (c : Fin (m + 1) → ℤ) (h : EndpointTranslation D c) (j : Fin (m + 1)) :
    column o ((translateFreeEndpoints D c h).start j) = column o (D.start j) + c j := by
  simp [translateFreeEndpoints, column, add_assoc]

theorem column_translateFreeEndpoints_finish {m n B : ℕ} (o : ℤ) (D : Data m n B)
    (c : Fin (m + 1) → ℤ) (h : EndpointTranslation D c) (j : Fin (m + 1)) :
    column o ((translateFreeEndpoints D c h).finish j) = column o (D.finish j) + c j := by
  simp [translateFreeEndpoints, column, add_assoc]

private theorem lower_and_upper_absent_ordered {m n B : ℕ} {D F : Data m n B}
    (hD : D.lower = Wall.absent n) (hF : F.upper = Wall.absent n)
    (hs : ∀ j, D.start j ≤ F.start j) (hf : ∀ j, D.finish j ≤ F.finish j) :
    D.Ordered F := by
  refine ⟨hs, hf, ?_, ?_, ?_, ?_⟩
  · intro t w h
    simpa [hD, Wall.orderAt, Wall.absent] using h
  · intro t w h
    simpa [hF, Wall.orderAt, Wall.absent] using h
  · intro t w h
    simpa [hD, Wall.lowerContactAt, Wall.absent] using h
  · intro t w h
    simpa [hF, Wall.upperContactAt, Wall.absent] using h

theorem translateFreeEndpoints_orderedBelow {m n B : ℕ} (D : Data m n B)
    (c : Fin (m + 1) → ℤ) (h : EndpointTranslation D c) (hc : ∀ j, c j ≤ 0)
    (hD : D.upper = Wall.absent n) : (translateFreeEndpoints D c h).Ordered D := by
  apply lower_and_upper_absent_ordered rfl hD <;> intro j
  · change ((translatedSite (D.start j) (c j) (h.start_nonneg j) (h.start_lt j)).val : ℕ) ≤ (D.start j).val
    exact_mod_cast (show ((translatedSite (D.start j) (c j) (h.start_nonneg j) (h.start_lt j)).val : ℤ) ≤ (D.start j).val by
      rw [translatedSite_cast]; linarith only [hc j])
  · change ((translatedSite (D.finish j) (c j) (h.finish_nonneg j) (h.finish_lt j)).val : ℕ) ≤ (D.finish j).val
    exact_mod_cast (show ((translatedSite (D.finish j) (c j) (h.finish_nonneg j) (h.finish_lt j)).val : ℤ) ≤ (D.finish j).val by
      rw [translatedSite_cast]; linarith only [hc j])

theorem translateFreeEndpoints_orderedAbove {m n B : ℕ} (D : Data m n B)
    (c : Fin (m + 1) → ℤ) (h : EndpointTranslation D c) (hc : ∀ j, 0 ≤ c j)
    (hD : D.lower = Wall.absent n) : D.Ordered (translateFreeEndpoints D c h) := by
  apply lower_and_upper_absent_ordered hD rfl <;> intro j
  · change (D.start j).val ≤ (translatedSite (D.start j) (c j) (h.start_nonneg j) (h.start_lt j)).val
    exact_mod_cast (show ((D.start j).val : ℤ) ≤ (translatedSite (D.start j) (c j) (h.start_nonneg j) (h.start_lt j)).val by
      rw [translatedSite_cast]; linarith only [hc j])
  · change (D.finish j).val ≤ (translatedSite (D.finish j) (c j) (h.finish_nonneg j) (h.finish_lt j)).val
    exact_mod_cast (show ((D.finish j).val : ℤ) ≤ (translatedSite (D.finish j) (c j) (h.finish_nonneg j) (h.finish_lt j)).val by
      rw [translatedSite_cast]; linarith only [hc j])

set_option maxHeartbeats 800000 in
theorem partition_translateFreeEndpoints_pos {m n B : ℕ} (W : Weights) (o : ℤ)
    {D : Data m n B} (hD : 0 < partition W o D)
    (c : Fin (m + 1) → ℤ) (h : EndpointTranslation D c) (hc : Antitone c) :
    0 < partition W o (translateFreeEndpoints D c h) := by
  obtain ⟨z, hz⟩ := partition_pos_iff_feasible.mp hD
  have hs (j : Fin (m + 1)) : z (j, 0) = D.start j := hz (.start j)
  have hf (j : Fin (m + 1)) : z (j, Fin.last n) = D.finish j := hz (.finish j)
  have hG (j : Fin (m + 1)) (t : Fin (n + 1)) :
      0 ≤ ((z (j, t)).val : ℤ) + c j ∧ ((z (j, t)).val : ℤ) + c j < B := by
    have h₁ : z (j, 0) ≤ z (j, t) := (monotone_allowed_row hz j) (Fin.zero_le t)
    have h₂ : z (j, t) ≤ z (j, Fin.last n) := (monotone_allowed_row hz j) (Fin.le_last t)
    rw [hs] at h₁
    rw [hf] at h₂
    have h₁' : ((D.start j).val : ℤ) ≤ (z (j, t)).val :=
      by exact_mod_cast (show (D.start j).val ≤ (z (j, t)).val from h₁)
    have h₂' : ((z (j, t)).val : ℤ) ≤ (D.finish j).val :=
      by exact_mod_cast (show (z (j, t)).val ≤ (D.finish j).val from h₂)
    exact ⟨(h.start_nonneg j).trans (add_le_add_left h₁' _),
      (add_le_add_left h₂' _).trans_lt (h.finish_lt j)⟩
  let z' : Array m n B := fun p => translatedSite (z p) (c p.1) (hG p.1 p.2).1 (hG p.1 p.2).2
  have hZ (j : Fin (m + 1)) (t : Fin (n + 1)) :
      ((z' (j, t)).val : ℤ) = ((z (j, t)).val : ℤ) + c j := translatedSite_cast _ _ _ _
  apply partition_pos_iff_feasible.mpr
  refine ⟨z', fun f => ?_⟩
  cases f with
  | start j =>
    change z' (j, 0) = (translateFreeEndpoints D c h).start j
    unfold z' translateFreeEndpoints
    simp [hs]
  | finish j =>
    change z' (j, Fin.last n) = (translateFreeEndpoints D c h).finish j
    unfold z' translateFreeEndpoints
    simp [hf]
  | step j t =>
    have hh : (z (j, t.castSucc)).val ≤ (z (j, t.succ)).val := hz (.step j t)
    change (z' (j, t.castSucc)).val ≤ (z' (j, t.succ)).val
    exact_mod_cast (show ((z' (j, t.castSucc)).val : ℤ) ≤ (z' (j, t.succ)).val by
      rw [hZ, hZ]; exact add_le_add_left (by exact_mod_cast hh) _)
  | order j t =>
    have hh : (z (j.succ, t)).val < (z (j.castSucc, t)).val := hz (.order j t)
    change (z' (j.succ, t)).val < (z' (j.castSucc, t)).val
    exact_mod_cast (show ((z' (j.succ, t)).val : ℤ) < (z' (j.castSucc, t)).val by
      rw [hZ, hZ]
      exact add_lt_add_of_lt_of_le (by exact_mod_cast hh) (hc (Fin.castSucc_lt_succ (i := j)).le))
  | contact j t =>
    have hh : (z (j.succ, t.succ)).val ≤ (z (j.castSucc, t.castSucc)).val := hz (.contact j t)
    change (z' (j.succ, t.succ)).val ≤ (z' (j.castSucc, t.castSucc)).val
    exact_mod_cast (show ((z' (j.succ, t.succ)).val : ℤ) ≤ (z' (j.castSucc, t.castSucc)).val by
      rw [hZ, hZ]
      exact add_le_add (by exact_mod_cast hh) (hc (Fin.castSucc_lt_succ (i := j)).le))
  | lowerOrder t => intro _ h'; cases h'
  | upperOrder t => intro _ h'; cases h'
  | lowerContact t => intro _ h'; cases h'
  | upperContact t => intro _ h'; cases h'

/-- Nondecreasing rank displacements and strictly ordered endpoints suffice
for feasibility once each rank can be advanced in its own row. -/
theorem partition_free_pos_of_endpoints {m n B : ℕ} (W : Weights) (o : ℤ) {D : Data m n B}
    (hn : m + 1 ≤ n) (hs : StrictAnti D.start) (hf : StrictAnti D.finish)
    (hEnd : ∀ j, D.start j ≤ D.finish j)
    (hLo : D.lower = Wall.absent n) (hHi : D.upper = Wall.absent n) :
    0 < partition W o D := by
  let z : Array m n B := fun p => if p.1.val < p.2.val then D.finish p.1 else D.start p.1
  apply partition_pos_iff_feasible.mpr
  refine ⟨z, fun f => ?_⟩
  cases f with
  | start j =>
    change z (j, 0) = D.start j
    simp [z]
  | finish j =>
    change z (j, Fin.last n) = D.finish j
    have hj : j.val < n := j.isLt.trans_le hn
    simp [z, hj]
  | step j t =>
    change z (j, t.castSucc) ≤ z (j, t.succ)
    dsimp only [z, Fin.coe_castSucc, Fin.val_succ]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · omega
    · exact hEnd j
    · exact le_rfl
  | order j t =>
    change z (j.succ, t) < z (j.castSucc, t)
    dsimp only [z, Fin.coe_castSucc, Fin.val_succ]
    split_ifs with h₁ h₂ h₂
    · exact hf (Fin.castSucc_lt_succ (i := j))
    · omega
    · exact (hs (Fin.castSucc_lt_succ (i := j))).trans_le (hEnd j.castSucc)
    · exact hs (Fin.castSucc_lt_succ (i := j))
  | contact j t =>
    change z (j.succ, t.succ) ≤ z (j.castSucc, t.castSucc)
    dsimp only [z, Fin.coe_castSucc, Fin.val_succ]
    split_ifs with h₁ h₂ h₂
    · exact (hf (Fin.castSucc_lt_succ (i := j))).le
    · omega
    · exact (hs (Fin.castSucc_lt_succ (i := j))).le.trans (hEnd j.castSucc)
    · exact (hs (Fin.castSucc_lt_succ (i := j))).le
  | lowerOrder t => rw [factorAllows, hLo]; intro _ h; cases h
  | upperOrder t => rw [factorAllows, hHi]; intro _ h; cases h
  | lowerContact t => rw [factorAllows, hLo]; intro _ h; cases h
  | upperContact t => rw [factorAllows, hHi]; intro _ h; cases h

end

end SixVertexJams.RowBridge
