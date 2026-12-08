import SixVertexJams.AscendingBridgeComparison
import SixVertexJams.BridgeInteriorTightness
import SixVertexJams.PathModulusTightness

/-!
# Joining endpoint and interior path controls on the unit interval
-/

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory Brownian LineEnsemble
open scoped Topology ENNReal

noncomputable section

theorem dist_unitTimeZero_eq (t : UnitTime) : dist t unitTimeZero = (t : ℝ) := by
  change dist (t : ℝ) (0 : ℝ) = _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.prop.1]

theorem dist_unitTimeOne_eq (t : UnitTime) : dist t unitTimeOne = 1 - (t : ℝ) := by
  change dist (t : ℝ) (1 : ℝ) = _
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.prop.2), neg_sub]

theorem exists_close_rationalBridgeEnds {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : ℕ, rationalBridgeTime 0 l < rationalBridgeTime l 0 ∧
      (rationalBridgeTime 0 l : ℝ) < δ / 2 ∧
      1 - (rationalBridgeTime l 0 : ℝ) < δ / 2 := by
  obtain ⟨l, hl⟩ := exists_nat_gt (max (2 / δ) 1)
  have h₀ : 1 / ((l : ℝ) + 2) < δ / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (l : ℝ) + 2)).mpr
    have h := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hl)
    nlinarith only [h, hδ]
  refine ⟨l, ?_, ?_, ?_⟩
  · change ((0 + 1 : ℕ) : ℝ) / ((0 + l + 2 : ℕ) : ℝ) <
      ((l + 1 : ℕ) : ℝ) / ((l + 0 + 2 : ℕ) : ℝ)
    simp only [Nat.zero_add, Nat.add_zero, Nat.cast_add, Nat.cast_one]
    exact div_lt_div_of_pos_right (by linarith only [(le_max_right _ _).trans_lt hl]) (by positivity)
  · change ((0 + 1 : ℕ) : ℝ) / ((0 + l + 2 : ℕ) : ℝ) < δ / 2
    simpa only [Nat.zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h₀
  · change 1 - ((l + 1 : ℕ) : ℝ) / ((l + 0 + 2 : ℕ) : ℝ) < δ / 2
    simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show 1 - ((l : ℝ) + 1) / ((l : ℝ) + 2) = 1 / ((l : ℝ) + 2) by
      field_simp [show (l : ℝ) + 2 ≠ 0 by positivity]
      ring]
    exact h₀

private def bridgeCutInverse {a b : UnitTime} (hab : a < b) (t : UnitTime)
    (hat : a ≤ t) (htb : t ≤ b) : UnitTime :=
  ⟨((t : ℝ) - a) / ((b : ℝ) - a),
    div_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (t : ℝ) from hat))
      (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab.le)),
    (div_le_one (sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab))).mpr
      (sub_le_sub_right (show (t : ℝ) ≤ (b : ℝ) from htb) _)⟩

private theorem bridgeCutTime_inverse {a b : UnitTime} (hab : a < b) (t : UnitTime)
    (hat : a ≤ t) (htb : t ≤ b) :
    bridgeCutTime a b hab.le (bridgeCutInverse hab t hat htb) = t := by
  apply Subtype.ext
  rw [bridgeCutTime_coe]
  change (a : ℝ) + ((b : ℝ) - a) * (((t : ℝ) - a) / ((b : ℝ) - a)) = (t : ℝ)
  rw [mul_div_cancel₀ _ (sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab)).ne']
  ring

private theorem bridgeCutInverse_dist {a b : UnitTime} (hab : a < b) (s t : UnitTime)
    (has : a ≤ s) (hsb : s ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    dist (bridgeCutInverse hab s has hsb) (bridgeCutInverse hab t hat htb) =
      dist s t / ((b : ℝ) - a) := by
  change dist (((s : ℝ) - a) / ((b : ℝ) - a)) (((t : ℝ) - a) / ((b : ℝ) - a)) =
    dist (s : ℝ) (t : ℝ) / ((b : ℝ) - a)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos (sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab))]

/-- Bounds on the endpoints and a compact middle cut combine into a
bounded, equicontinuous full-path constraint at any chosen modulus scale. -/
theorem bridgeWholePath_bounds {m : ℕ} {a b : UnitTime} (hab : a < b)
    (Z : Block m) (x y : Fin (m + 1) → ℝ)
    {δ d ρ R : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (ha : (a : ℝ) < δ / 2) (hb : 1 - (b : ℝ) < δ / 2)
    (hL : Z ∉ endpointOscillationBad unitTimeZero x δ (ρ / 3))
    (hU : Z ∉ endpointOscillationBad unitTimeOne y δ (ρ / 3))
    (hMid : ∀ j,
      ‖bridgeFamilyInterior a b hab.le Z j‖ ≤ R ∧
      bridgeFamilyInterior a b hab.le Z j ∉ modulusBad d ρ) :
    ∀ j, ‖Z j‖ ≤ max R (max ‖x‖ ‖y‖ + ρ / 3) ∧
      Z j ∉ modulusBad (min (δ / 2) (d * ((b : ℝ) - a))) ρ := by
  have hβ : 0 < (b : ℝ) - a := sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab)
  have hLeft (j : Fin (m + 1)) (t : UnitTime) (ht : (t : ℝ) < δ) :
      dist (Z j t) (x j) ≤ ρ / 3 := by
    rw [Real.dist_eq]
    exact le_of_not_gt (fun h => hL ⟨j, t, (dist_unitTimeZero_eq t).trans_lt ht, h⟩)
  have hRight (j : Fin (m + 1)) (t : UnitTime) (ht : 1 - (t : ℝ) < δ) :
      dist (Z j t) (y j) ≤ ρ / 3 := by
    rw [Real.dist_eq]
    exact le_of_not_gt (fun h => hU ⟨j, t, (dist_unitTimeOne_eq t).trans_lt ht, h⟩)
  have hInside (t : UnitTime) (hat : a ≤ t) (htb : t ≤ b) (j : Fin (m + 1)) :
      (bridgeFamilyInterior a b hab.le Z j) (bridgeCutInverse hab t hat htb) = Z j t := by
    change Z j (bridgeCutTime a b hab.le (bridgeCutInverse hab t hat htb)) = Z j t
    rw [bridgeCutTime_inverse]
  intro j
  constructor
  · apply (ContinuousMap.norm_le _ (hR.trans (le_max_left _ _))).mpr
    intro t
    by_cases hlt : t < a
    · have ht : (t : ℝ) < δ := by linarith only [(show (t : ℝ) < a from hlt), ha, hδ]
      have h := norm_le_pi_norm x j
      rw [Real.norm_eq_abs] at h ⊢
      have hx := abs_sub_le (Z j t) (x j) 0
      rw [sub_zero, sub_zero, ← Real.dist_eq] at hx
      calc
        |Z j t| ≤ dist (Z j t) (x j) + |x j| := hx
        _ ≤ max ‖x‖ ‖y‖ + ρ / 3 := by linarith only [hLeft j t ht, h, le_max_left ‖x‖ ‖y‖]
        _ ≤ _ := le_max_right _ _
    · by_cases hrt : b < t
      · have ht : 1 - (t : ℝ) < δ := by linarith only [(show (b : ℝ) < t from hrt), hb, hδ]
        have h := norm_le_pi_norm y j
        rw [Real.norm_eq_abs] at h ⊢
        have hy := abs_sub_le (Z j t) (y j) 0
        rw [sub_zero, sub_zero, ← Real.dist_eq] at hy
        calc
          |Z j t| ≤ dist (Z j t) (y j) + |y j| := hy
          _ ≤ max ‖x‖ ‖y‖ + ρ / 3 := by linarith only [hRight j t ht, h, le_max_right ‖x‖ ‖y‖]
          _ ≤ _ := le_max_right _ _
      · rw [← hInside t (le_of_not_gt hlt) (le_of_not_gt hrt) j]
        exact ((ContinuousMap.norm_le _ hR).mp (hMid j).1 _).trans (le_max_left _ _)
  · rintro ⟨s, t, hDist, hBad⟩
    have hD : dist s t < δ / 2 := hDist.trans_le (min_le_left _ _)
    have hD' : |(s : ℝ) - (t : ℝ)| < δ / 2 := by
      change dist (s : ℝ) (t : ℝ) < δ / 2 at hD
      rwa [Real.dist_eq] at hD
    have hNearLeft (s t : UnitTime) (hs : (s : ℝ) < δ) (ht : (t : ℝ) < δ) :
        dist (Z j s) (Z j t) ≤ ρ := by
      have h := dist_triangle (Z j s) (x j) (Z j t)
      rw [dist_comm (x j) (Z j t)] at h
      linarith only [h, hLeft j s hs, hLeft j t ht, hρ]
    have hNearRight (s t : UnitTime) (hs : 1 - (s : ℝ) < δ) (ht : 1 - (t : ℝ) < δ) :
        dist (Z j s) (Z j t) ≤ ρ := by
      have h := dist_triangle (Z j s) (y j) (Z j t)
      rw [dist_comm (y j) (Z j t)] at h
      linarith only [h, hRight j s hs, hRight j t ht, hρ]
    apply (not_lt_of_ge ?_) hBad
    by_cases hsl : s < a
    · have h : (s : ℝ) < a := hsl
      exact hNearLeft s t (by linarith only [h, ha, hδ])
        (by linarith only [h, ha, (abs_lt.mp hD').1])
    by_cases htl : t < a
    · have h : (t : ℝ) < a := htl
      exact hNearLeft s t (by linarith only [h, ha, (abs_lt.mp hD').2])
        (by linarith only [h, ha, hδ])
    by_cases hsr : b < s
    · have h : (b : ℝ) < s := hsr
      exact hNearRight s t (by linarith only [h, hb, hδ])
        (by linarith only [h, hb, (abs_lt.mp hD').2])
    by_cases htr : b < t
    · have h : (b : ℝ) < t := htr
      exact hNearRight s t (by linarith only [h, hb, (abs_lt.mp hD').1])
        (by linarith only [h, hb, hδ])
    let s' := bridgeCutInverse hab s (le_of_not_gt hsl) (le_of_not_gt hsr)
    let t' := bridgeCutInverse hab t (le_of_not_gt htl) (le_of_not_gt htr)
    have hClose : dist s' t' < d := by
      rw [bridgeCutInverse_dist, div_lt_iff₀ hβ]
      exact hDist.trans_le (min_le_right _ _)
    rw [← hInside s (le_of_not_gt hsl) (le_of_not_gt hsr) j,
      ← hInside t (le_of_not_gt htl) (le_of_not_gt htr) j]
    exact le_of_not_gt (fun h => (hMid j).2 ⟨s', t', hClose, h⟩)

end

end SixVertexJams.Dyson
