import SixVertexJams.RankWindowLowerTail

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe
open scoped Topology

noncomputable section

def arcticGridTime (P : Parameters) (n : ℕ) (u : ℝ) (r : ℕ) : ℝ :=
  probeGridTime (probeTimeScale P n u) (probeRowCenter P n u) r

theorem arcticRowTime_grid (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) (r : ℕ) :
    arcticRowTime P n u (arcticGridTime P n u r) = r := by
  have h := (probeTimeScale_pos P n hu).ne'
  unfold arcticRowTime arcticGridTime probeGridTime
  field_simp
  ring

theorem strictMono_arcticGridTime (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    StrictMono (arcticGridTime P n u) := by
  intro l r hl
  unfold arcticGridTime probeGridTime
  apply (div_lt_div_iff_of_pos_right (probeTimeScale_pos P n hu)).mpr
  exact sub_lt_sub_right (by exact_mod_cast hl) _

def arcticClockRows (P : Parameters) (n : ℕ) (u a b : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 2)).filter fun r => arcticGridTime P n u r ∈ Icc a b

theorem mem_arcticClockRows (P : Parameters) (n : ℕ) (u a b : ℝ) (r : ℕ) :
    r ∈ arcticClockRows P n u a b ↔ r ≤ n + 1 ∧ arcticGridTime P n u r ∈ Icc a b := by
  unfold arcticClockRows
  rw [Finset.mem_filter, Finset.mem_range]
  exact and_congr_left' Nat.lt_succ_iff

/-- The clock windows used by the inward scans in the compact height argument. -/
structure ArcticRankWindowGeometry (P : Parameters) (n : ℕ) (u : ℝ) (j : ℕ)
    (T A B : ℝ) where
  windows : RankWitnessWindows (n + 1) j ⌊probeRowCenter P n u⌋₊
  left_eq : windows.left = arcticClockRows P n u (-B) (-A)
  right_eq : windows.right = arcticClockRows P n u A B
  length_le : ∀ l ∈ windows.left, ∀ r ∈ windows.right, (r - l : ℕ) ≤ 2 * B * probeTimeScale P n u
  span : ∀ l ∈ windows.left, ∀ r ∈ windows.right, Finset.Icc l r ⊆ arcticClockRows P n u (-B) B
  center : ∀ l ∈ windows.left, ∀ r ∈ windows.right,
    arcticClockRows P n u (-(T + 1)) (T + 1) ⊆ Finset.Icc l r
  bracket : ∀ t : ℝ, |t| ≤ T →
    0 ≤ arcticRowTime P n u t ∧ arcticRowTime P n u t < n + 1 ∧
    ⌊arcticRowTime P n u t⌋₊ ∈ arcticClockRows P n u (-(T + 1)) (T + 1) ∧
    ⌊arcticRowTime P n u t⌋₊ + 1 ∈ arcticClockRows P n u (-(T + 1)) (T + 1)

set_option maxHeartbeats 700000 in
def arcticRankWindowGeometry (P : Parameters) (n : ℕ) {u T A B : ℝ} (j : ℕ)
    (hu : 0 < u) (hT : 0 ≤ T) (hA : T + 1 < A) (hB : A ≤ B)
    (hScale : 1 ≤ probeTimeScale P n u)
    (hRows : ∀ t : ℝ, |t| ≤ B → 0 ≤ arcticRowTime P n u t ∧
      j + 1 < ⌊arcticRowTime P n u t⌋₊ ∧ arcticRowTime P n u t < n + 1) :
    ArcticRankWindowGeometry P n u j T A B := by
  let H := probeTimeScale P n u
  let C := probeRowCenter P n u
  let left := arcticClockRows P n u (-B) (-A)
  let right := arcticClockRows P n u A B
  let G := arcticGridTime P n u
  have hClock := strictMono_arcticGridTime P n hu
  have hH := probeTimeScale_pos P n hu
  have hA1 : 1 < A := by linarith only [hT, hA]
  have hAP : 0 < A := zero_lt_one.trans hA1
  have hGrid (r : ℕ) : (r : ℝ) = C + H * G r := (arcticRowTime_grid P n hu r).symm
  have hCenter0 : 0 ≤ C := by
    simpa only [arcticRowTime, mul_zero, add_zero] using (hRows 0 (by rw [abs_zero]; linarith only [hAP, hB])).1
  have hL (r : ℕ) (hr : r ∈ left) : j < r ∧ r < ⌊C⌋₊ := by
    have h := (mem_arcticClockRows P n u (-B) (-A) r).mp hr
    have hAbs : |G r| ≤ B := abs_le.mpr ⟨h.2.1, h.2.2.trans (by linarith only [hAP, hB])⟩
    have hf := (hRows (G r) hAbs).2.1
    rw [arcticRowTime_grid P n hu r, Nat.floor_natCast] at hf
    refine ⟨by omega, ?_⟩
    have haux : H * G r ≤ -A := by
      calc
        _ ≤ H * (-A) := mul_le_mul_of_nonneg_left h.2.2 hH.le
        _ ≤ -A := by
          have := mul_le_mul_of_nonneg_right hScale hAP.le
          linarith only [this]
    have hr' : (r : ℝ) < (⌊C⌋₊ : ℝ) := by
      linarith only [hGrid r, haux, hA1, Nat.lt_floor_add_one C]
    exact_mod_cast hr'
  have hR (r : ℕ) (hr : r ∈ right) : ⌊C⌋₊ < r ∧ r ≤ n + 1 := by
    have h := (mem_arcticClockRows P n u A B r).mp hr
    refine ⟨?_, h.1⟩
    have h' : C < (r : ℝ) := by
      rw [hGrid r]
      exact lt_add_of_pos_right C (mul_pos hH (hAP.trans_le h.2.1))
    exact_mod_cast (Nat.floor_le hCenter0).trans_lt h'
  let W : RankWitnessWindows (n + 1) j ⌊C⌋₊ := ⟨left, right, hL, hR⟩
  refine ⟨W, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro l hl r hr
    have hlr : l ≤ r := ((hL l hl).2.trans (hR r hr).1).le
    rw [Nat.cast_sub hlr]
    have hTl := ((mem_arcticClockRows P n u (-B) (-A) l).mp hl).2.1
    have hTr := ((mem_arcticClockRows P n u A B r).mp hr).2.2
    have h := mul_le_mul_of_nonneg_left (sub_le_sub hTr hTl) hH.le
    rw [hGrid l, hGrid r]
    linarith only [h]
  · intro l hl r hr x hx
    obtain ⟨hlx, hxr⟩ := Finset.mem_Icc.mp hx
    have hTl := (mem_arcticClockRows P n u (-B) (-A) l).mp hl
    have hTr := (mem_arcticClockRows P n u A B r).mp hr
    exact (mem_arcticClockRows P n u (-B) B x).mpr
      ⟨hxr.trans hTr.1, hTl.2.1.trans (hClock.monotone hlx), (hClock.monotone hxr).trans hTr.2.2⟩
  · intro l hl r hr x hx
    have ht := (mem_arcticClockRows P n u (-(T + 1)) (T + 1) x).mp hx
    have hTl := ((mem_arcticClockRows P n u (-B) (-A) l).mp hl).2.2
    have hTr := ((mem_arcticClockRows P n u A B r).mp hr).2.1
    exact Finset.mem_Icc.mpr ⟨(hClock.lt_iff_lt.mp (hTl.trans_lt ((neg_lt_neg hA).trans_le ht.2.1))).le,
      (hClock.lt_iff_lt.mp (ht.2.2.trans_lt (hA.trans_le hTr))).le⟩
  · intro t ht
    let row := arcticRowTime P n u t
    let q := ⌊row⌋₊
    have hx := hRows t (ht.trans (by linarith only [hA, hB]))
    have hq : q < n + 1 := by exact_mod_cast ((Nat.floor_le hx.1).trans_lt hx.2.2)
    have h0 := Nat.floor_le hx.1
    have h1 := Nat.lt_floor_add_one row
    have hLo : H * (t - 1) ≤ H * G q := by
      have h2 := Nat.lt_floor_add_one row
      change C + H * t < (q : ℝ) + 1 at h2
      rw [hGrid q] at h2
      nlinarith only [h2, hScale]
    have hHi : H * G (q + 1) ≤ H * (t + 1) := by
      have h2 : (q : ℝ) ≤ C + H * t := h0
      have h3 := hGrid (q + 1)
      push_cast at h3
      nlinarith only [h2, h3, hScale]
    have hStart : -(T + 1) ≤ G q := by
      have := le_of_mul_le_mul_left hLo hH
      linarith only [(abs_le.mp ht).1, this]
    have hEnd : G (q + 1) ≤ T + 1 := by
      have := le_of_mul_le_mul_left hHi hH
      linarith only [(abs_le.mp ht).2, this]
    have hm := hClock.monotone (Nat.le_succ q)
    refine ⟨hx.1, hx.2.2, (mem_arcticClockRows P n u (-(T + 1)) (T + 1) q).mpr
      ⟨hq.le, hStart, hm.trans hEnd⟩,
      (mem_arcticClockRows P n u (-(T + 1)) (T + 1) (q + 1)).mpr
        ⟨Nat.succ_le_of_lt hq, hStart.trans hm, hEnd⟩⟩

end

end SixVertexJams.WindowLowerTail
