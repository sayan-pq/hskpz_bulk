import SixVertexJams.BridgeInteriorMarginal

/-! # Rational observation times and their suffix coordinates -/

namespace SixVertexJams.Dyson

/-- The rational value underlying an interior mesh observation. -/
def rationalBridgeFraction (a b : ℕ) : ℚ :=
  ((a + 1 : ℕ) : ℚ) / ((a + b + 2 : ℕ) : ℚ)

@[simp] theorem coe_rationalBridgeFraction (a b : ℕ) :
    (rationalBridgeFraction a b : ℝ) = (rationalBridgeTime a b : ℝ) := by
  simp [rationalBridgeFraction, rationalBridgeTime, heatMeshTime]

/-- Every rational in the open unit interval is an interior mesh observation. -/
theorem exists_rationalBridgeTime_eq_rat (q : ℚ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ a b : ℕ, (rationalBridgeTime a b : ℝ) = (q : ℝ) := by
  have hn : 0 < q.num := Rat.num_pos.mpr h0
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have h1' : (q : ℝ) < 1 := by exact_mod_cast h1
  have hn' : q.num < (q.den : ℤ) := by
    rw [hq] at h1'
    exact_mod_cast (div_lt_one hd).mp h1'
  let a := q.num.toNat - 1
  let b := q.den - q.num.toNat - 1
  have hnNat : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hn.le
  have hA : a + 1 = q.num.toNat := by omega
  have hB : a + b + 2 = q.den := by omega
  refine ⟨a, b, ?_⟩
  change ((a + 1 : ℕ) : ℝ) / ((a + b + 2 : ℕ) : ℝ) = (q : ℝ)
  rw [hA, hB, hq]
  exact congrArg (fun v : ℝ => v / q.den) (by exact_mod_cast hnNat)

/-- The relative location of one rational observation in another's suffix
is itself an interior mesh observation. -/
theorem exists_rationalBridgeTime_suffix_eq_rat (s t : ℚ) (hst : s < t) (ht : t < 1) :
    ∃ a b : ℕ, (t : ℝ) = (s : ℝ) + (1 - (s : ℝ)) * (rationalBridgeTime a b : ℝ) := by
  have hs : 0 < 1 - s := sub_pos.mpr (hst.trans ht)
  have hp : 0 < (t - s) / (1 - s) := div_pos (sub_pos.mpr hst) hs
  have hl : (t - s) / (1 - s) < 1 := (div_lt_one hs).mpr (sub_lt_sub_right ht s)
  obtain ⟨a, b, h⟩ := exists_rationalBridgeTime_eq_rat _ hp hl
  refine ⟨a, b, ?_⟩
  have hs' : 0 < 1 - (s : ℝ) := by exact_mod_cast hs
  push_cast at h
  rw [h]
  field_simp
  ring

/-- Suffix coordinates for two observations already expressed as mesh times. -/
theorem exists_rationalBridgeTime_suffix (a b c d : ℕ)
    (h : rationalBridgeTime a b < rationalBridgeTime c d) :
    ∃ i j : ℕ, (rationalBridgeTime c d : ℝ) = (rationalBridgeTime a b : ℝ) +
      (1 - (rationalBridgeTime a b : ℝ)) * (rationalBridgeTime i j : ℝ) := by
  have hreal : (rationalBridgeTime a b : ℝ) < (rationalBridgeTime c d : ℝ) := h
  have hs : rationalBridgeFraction a b < rationalBridgeFraction c d := by
    exact_mod_cast (show (rationalBridgeFraction a b : ℝ) < (rationalBridgeFraction c d : ℝ) by
      simpa only [coe_rationalBridgeFraction] using hreal)
  have ht : rationalBridgeFraction c d < 1 := by
    exact_mod_cast (show (rationalBridgeFraction c d : ℝ) < (1 : ℝ) by
      simpa only [coe_rationalBridgeFraction] using rationalBridgeTime_lt_one c d)
  simpa only [coe_rationalBridgeFraction] using
    exists_rationalBridgeTime_suffix_eq_rat _ _ hs ht

/-- The same suffix location expressed as a ratio of real time distances. -/
theorem exists_rationalBridgeTime_suffix_div (a b c d : ℕ)
    (h : rationalBridgeTime a b < rationalBridgeTime c d) :
    ∃ i j : ℕ, (rationalBridgeTime i j : ℝ) =
      ((rationalBridgeTime c d : ℝ) - rationalBridgeTime a b) /
        (1 - (rationalBridgeTime a b : ℝ)) := by
  obtain ⟨i, j, hij⟩ := exists_rationalBridgeTime_suffix a b c d h
  refine ⟨i, j, (eq_div_iff (sub_pos.mpr (rationalBridgeTime_lt_one a b)).ne').mpr ?_⟩
  linarith only [hij]

/-- Suffix coordinates based at zero agree with the original coordinates. -/
theorem exists_rationalBridgeTime_suffix_zero (c d : ℕ) :
    ∃ i j : ℕ, (rationalBridgeTime i j : ℝ) = ((rationalBridgeTime c d : ℝ) - 0) / (1 - 0) :=
  ⟨c, d, by simp⟩

end SixVertexJams.Dyson
