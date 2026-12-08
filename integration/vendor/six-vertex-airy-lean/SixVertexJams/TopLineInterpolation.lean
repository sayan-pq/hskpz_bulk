import SixVertexJams.ArcticHeightTails

namespace SixVertexJams.WindowLowerTail

open Set Spectral

noncomputable section

/-- Piecewise-linear interpolation of the one-based outer path. -/
def outerInterpolation {N : ℕ} (σ : Configuration N) (r : ℝ) : ℝ :=
  let s := ⌊r⌋₊
  let θ := r - (s : ℝ)
  (1 - θ) * (outerPosition σ s : ℝ) + θ * (outerPosition σ (s + 1) : ℝ)

theorem bracket_weight {r : ℝ} (hr : 0 ≤ r) : r - (⌊r⌋₊ : ℝ) ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hr), by linarith [Nat.lt_floor_add_one r]⟩

theorem outerInterpolation_abs_le {N : ℕ} (σ : Configuration N) {r x u : ℝ} (hr : 0 ≤ r)
    (hL : |(outerPosition σ ⌊r⌋₊ : ℝ) - x| ≤ u)
    (hR : |(outerPosition σ (⌊r⌋₊ + 1) : ℝ) - x| ≤ u) :
    |outerInterpolation σ r - x| ≤ u := by
  let θ := r - (⌊r⌋₊ : ℝ)
  have hθ : θ ∈ Icc 0 1 := bracket_weight hr
  unfold outerInterpolation
  change |(1 - θ) * (outerPosition σ ⌊r⌋₊ : ℝ) + θ * (outerPosition σ (⌊r⌋₊ + 1) : ℝ) - x| ≤ u
  rw [show (1 - θ) * (outerPosition σ ⌊r⌋₊ : ℝ) + θ * (outerPosition σ (⌊r⌋₊ + 1) : ℝ) - x =
    (1 - θ) * ((outerPosition σ ⌊r⌋₊ : ℝ) - x) +
      θ * ((outerPosition σ (⌊r⌋₊ + 1) : ℝ) - x) by ring]
  calc
    _ ≤ |(1 - θ) * ((outerPosition σ ⌊r⌋₊ : ℝ) - x)| +
        |θ * ((outerPosition σ (⌊r⌋₊ + 1) : ℝ) - x)| := abs_add_le _ _
    _ ≤ (1 - θ) * u + θ * u := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
      exact add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hθ.2))
        (mul_le_mul_of_nonneg_left hR hθ.1)
    _ = _ := by ring

theorem arcticGraph_abs_sub_le (P : Parameters) {a b L x y : ℝ}
    (hI : Icc a b ⊆ arcticHeightRange P)
    (hL : ∀ y ∈ Icc a b, |deriv (arcticGraph P) y| ≤ L)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |arcticGraph P x - arcticGraph P y| ≤ L * |x - y| := by
  have hD (w : ℝ) (hw : w ∈ Icc a b) : HasDerivWithinAt (arcticGraph P) (deriv (arcticGraph P) w)
      (Icc a b) w := (hasDerivAt_arcticGraph P (hI hw)).differentiableAt.hasDerivAt.hasDerivWithinAt
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD
      (fun w hw => by simpa only [Real.norm_eq_abs] using hL w hw) (convex_Icc a b) hy hx

theorem exists_arcticGraph_lipschitz_bound (P : Parameters) {a b : ℝ}
    (hab : a ≤ b) (hI : Icc a b ⊆ arcticHeightRange P) :
    ∃ L > 0, ∀ y ∈ Icc a b, |deriv (arcticGraph P) y| ≤ L := by
  have hC : ContinuousOn (fun y => |deriv (arcticGraph P) y|) (Icc a b) :=
    continuous_abs.comp_continuousOn
      (fun y hy => (analyticAt_arcticGraph P (hI hy)).deriv.continuousAt.continuousWithinAt)
  obtain ⟨x, hx, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hC
  exact ⟨|deriv (arcticGraph P) x| + 1, by positivity, fun _ h =>
    (hMax h).trans (le_add_of_nonneg_right zero_le_one)⟩

/-- The heights of both integer bracketing rows stay in a slightly larger
interior interval. -/
theorem bracketRowsAtHeight {n : ℕ} {a b y δ : ℝ}
    (ha : 0 < a) (hb : b < 1) (hδ : 0 ≤ δ) (hy : y ∈ Icc (a + δ) (b - δ))
    (hStep : 1 / (n + 1 : ℝ) ≤ δ) :
    let r := (n + 1 : ℝ) * y
    let s := ⌊r⌋₊
    (1 ≤ s ∧ s + 1 ≤ n + 1) ∧
      (s : ℝ) / (n + 1 : ℝ) ∈ Icc a b ∧
      ((s + 1 : ℕ) : ℝ) / (n + 1 : ℝ) ∈ Icc a b := by
  intro r s
  let N : ℝ := n + 1
  have hN : 0 < N := by positivity
  have hyr : 0 ≤ y := by linarith only [ha, hy.1, hδ]
  have hr : 0 ≤ r := mul_nonneg hN.le hyr
  have hL : (s : ℝ) ≤ N * y := Nat.floor_le hr
  have hR : N * y ≤ (s : ℝ) + 1 := (Nat.lt_floor_add_one r).le
  have hL' : y - 1 / N ≤ (s : ℝ) / N := by
    apply (le_div_iff₀ hN).mpr
    have hh : (y - 1 / N) * N = N * y - 1 := by field_simp
    rw [hh]
    linarith only [hR]
  have hLY : (s : ℝ) / N ≤ y := (div_le_iff₀ hN).mpr (by linarith only [hL])
  have hRY : y ≤ ((s + 1 : ℕ) : ℝ) / N := by
    apply (le_div_iff₀ hN).mpr
    push_cast
    linarith only [hR]
  have hR' : ((s + 1 : ℕ) : ℝ) / N ≤ y + 1 / N := by
    apply (div_le_iff₀ hN).mpr
    push_cast
    have hh : (y + 1 / N) * N = N * y + 1 := by field_simp
    rw [hh]
    linarith only [hL]
  have hSY : (s : ℝ) / N ∈ Icc a b :=
    ⟨by linarith only [hL', hy.1, hStep], by linarith only [hLY, hy.2, hδ]⟩
  have hTY : ((s + 1 : ℕ) : ℝ) / N ∈ Icc a b :=
    ⟨by linarith only [hRY, hy.1, hδ], by linarith only [hR', hy.2, hStep]⟩
  have hS : 0 < s := by
    have hh := (div_pos_iff_of_pos_right hN).mp (ha.trans_le hSY.1)
    exact_mod_cast hh
  have hT : s + 1 ≤ n + 1 := by
    have hh := (div_lt_one hN).mp (hTY.2.trans_lt hb)
    have hCast : ((s + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using hh.le
    exact_mod_cast hCast
  exact ⟨⟨hS, hT⟩, hSY, hTY⟩

/-- The two bracketing rows control the interpolation at their continuum
height. The deterministic error is one lattice step times the graph slope. -/
theorem interpolated_row_tail_le (P : Parameters) {a b L C c : ℝ}
    (hI : Icc a b ⊆ arcticHeightRange P) (hL : 0 ≤ L)
    (hV : ∀ y ∈ Icc a b, |deriv (arcticGraph P) y| ≤ L)
    (hTail : ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
      y ∈ Icc a b → 0 ≤ M →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        M * Q ≤ |(outerPosition σ (j.val + 1) : ℝ) - (n + 1 : ℝ) * arcticGraph P y|) ≤
        C * Real.exp (-c * (M * Real.sqrt M)))
    (n : ℕ) {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hRows : 1 ≤ ⌊r⌋₊ ∧ ⌊r⌋₊ + 1 ≤ n + 1)
    (hYL : (⌊r⌋₊ : ℝ) / (n + 1 : ℝ) ∈ Icc a b)
    (hYR : ((⌊r⌋₊ + 1 : ℕ) : ℝ) / (n + 1 : ℝ) ∈ Icc a b) :
    probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
      L + M * (n + 1 : ℝ) ^ (1 / 3 : ℝ) <
        |outerInterpolation σ r - (n + 1 : ℝ) * arcticGraph P (r / (n + 1 : ℝ))|) ≤
      2 * C * Real.exp (-c * (M * Real.sqrt M)) := by
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  let s := ⌊r⌋₊
  let y := r / N
  have hN : 0 < N := by positivity
  have hLr : (s : ℝ) ≤ r := Nat.floor_le hr
  have hRr : r ≤ (s : ℝ) + 1 := (Nat.lt_floor_add_one r).le
  have hy : y ∈ Icc a b := by
    refine ⟨hYL.1.trans ?_, le_trans ?_ hYR.2⟩
    · exact div_le_div_of_nonneg_right hLr hN.le
    · simpa only [s, Nat.cast_add, Nat.cast_one] using div_le_div_of_nonneg_right hRr hN.le
  have hClose (k : ℕ) (hk : k = s ∨ k = s + 1) :
      |N * arcticGraph P ((k : ℝ) / N) - N * arcticGraph P y| ≤ L := by
    have hkI : (k : ℝ) / N ∈ Icc a b := by rcases hk with rfl | rfl <;> assumption
    have hDiff : |(k : ℝ) - r| ≤ 1 := by
      rcases hk with rfl | rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    have hh := arcticGraph_abs_sub_le P hI hV hkI hy
    change |arcticGraph P ((k : ℝ) / N) - arcticGraph P (r / N)| ≤ _ at hh
    rw [← sub_div, abs_div, abs_of_pos hN] at hh
    rw [← mul_sub, abs_mul, abs_of_pos hN]
    apply (mul_le_mul_of_nonneg_left hh hN.le).trans
    calc
      _ = L * |(k : ℝ) - r| := by field_simp
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hDiff hL
  let EL (σ : Configuration (n + 1)) :=
    M * Q ≤ |(outerPosition σ s : ℝ) - N * arcticGraph P ((s : ℝ) / N)|
  let ER (σ : Configuration (n + 1)) :=
    M * Q ≤ |(outerPosition σ (s + 1) : ℝ) - N * arcticGraph P (((s + 1 : ℕ) : ℝ) / N)|
  have hEvents (σ : Configuration (n + 1)) :
      L + M * Q < |outerInterpolation σ r - N * arcticGraph P y| → EL σ ∨ ER σ := by
    intro hFail
    by_contra! h
    have hc (k : ℕ) (hk : k = s ∨ k = s + 1)
        (hNoise : |(outerPosition σ k : ℝ) - N * arcticGraph P ((k : ℝ) / N)| ≤ M * Q) :
        |(outerPosition σ k : ℝ) - N * arcticGraph P y| ≤ L + M * Q := by
      calc
        _ ≤ |(outerPosition σ k : ℝ) - N * arcticGraph P ((k : ℝ) / N)| +
            |N * arcticGraph P ((k : ℝ) / N) - N * arcticGraph P y| := abs_sub_le _ _ _
        _ ≤ _ := by linarith only [hNoise, hClose k hk]
    have h0 : |(outerPosition σ s : ℝ) - N * arcticGraph P ((s : ℝ) / N)| ≤ M * Q := (not_le.mp h.1).le
    have h1 : |(outerPosition σ (s + 1) : ℝ) - N * arcticGraph P (((s + 1 : ℕ) : ℝ) / N)| ≤ M * Q :=
      (not_le.mp h.2).le
    exact (not_lt_of_ge (outerInterpolation_abs_le σ hr (hc s (Or.inl rfl) h0)
      (hc (s + 1) (Or.inr rfl) h1))) hFail
  have hEL : probabilityOnConfigurations P.weights EL ≤ C * Real.exp (-c * (M * Real.sqrt M)) := by
    let j : Fin (n + 1) := ⟨s - 1, by have := hRows.2; omega⟩
    have hj : j.val + 1 = s := Nat.sub_add_cancel hRows.1
    simpa only [hj] using hTail n j M (by simpa only [hj] using hYL) hM
  have hER : probabilityOnConfigurations P.weights ER ≤ C * Real.exp (-c * (M * Real.sqrt M)) :=
    hTail n ⟨s, hRows.2⟩ M hYR hM
  refine (probabilityOnConfigurations_mono P.weights hEvents).trans
    ((probabilityOnConfigurations_or_le P.weights EL ER).trans ?_)
  linarith only [hEL, hER]

end

end SixVertexJams.WindowLowerTail
