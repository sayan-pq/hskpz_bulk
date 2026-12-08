import SixVertexJams.FreeChordWitness
import SixVertexJams.ArcticBlockGeometry

namespace SixVertexJams.WindowLowerTail

open Set Spectral Probe RowBridge

noncomputable section

/-- A finite bridge chord expressed in the arctic vertical frame. -/
def arcticBlockChord {n m d : ℕ} (P : Parameters) (B : Resampling.Block (n + 1) m d)
    (u : ℝ) (D : Data m d (n + 1)) (j : Fin (m + 1)) (t : Fin (d + 1)) : ℝ :=
  (chordColumn 0 D j t - arcticBlockIntercept P n u B.firstRow - stepMean P.weights u * t.val) /
    probeVerticalScale P n u

theorem arcticBlockChord_eq_config_endpoint_chord {n m d : ℕ}
    (P : Parameters) (B : Resampling.Block (n + 1) m d) (σ : Configuration (n + 1))
    {u : ℝ} (hu : 0 < u) (hd : 0 < d) (j : Fin (m + 1)) (t : Fin (d + 1))
    (hEnd : (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)).start j ≤
      (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)).finish j) :
    let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
    let θ := (t.val : ℝ) / d
    arcticBlockChord P B u D j t =
      (1 - θ) * arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u B.firstRow) +
      θ * arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u B.endRow) := by
  let θ := (t.val : ℝ) / d
  let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
  let A := arcticBlockIntercept P n u B.firstRow
  let Q := probeVerticalScale P n u
  let v := stepMean P.weights u
  have hBeg := arcticBlock_extract_grid B P σ hu j (0 : Fin (d + 1))
  have hFin := arcticBlock_extract_grid B P σ hu j (Fin.last d)
  have hBeg' : arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u B.firstRow) =
      ((column 0 (D.start j) : ℝ) - A) / Q := by
    simpa only [Resampling.Block.absRow, Fin.val_zero, Nat.add_zero, rescaleColumn, Nat.cast_zero, mul_zero, sub_zero]
      using hBeg
  have hFin' : arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u B.endRow) =
      ((column 0 (D.finish j) : ℝ) - A - v * d) / Q := by
    simpa only [Resampling.Block.absRow, Resampling.Block.endRow, Fin.val_last, rescaleColumn]
      using hFin
  change (chordColumn 0 D j t - A - v * t.val) / Q = _
  rw [chordColumn_eq_interpolation 0 D j t hd hEnd, hBeg', hFin']
  change ((1 - θ) * (column 0 (D.start j) : ℝ) + θ * (column 0 (D.finish j) : ℝ) - A - v * t.val) / Q = _
  have hθ : θ * d = t.val := div_mul_cancel₀ _ (by exact_mod_cast hd.ne')
  have hv : θ * (v * d) = v * t.val := by
    rw [mul_left_comm, hθ]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  change _ = (1 - θ) * ((column 0 (D.start j) : ℝ) - A) +
    θ * ((column 0 (D.finish j) : ℝ) - A - v * d)
  linear_combination hv

/-- Rounding a midpoint to the central third preserves a quadratic
parabola deficit with a universal constant. -/
theorem parabola_chord_central_third (a b x y θ K : ℝ)
    (hθ : θ ∈ Icc (1 / 3) (2 / 3))
    (hx : x ≤ -a ^ 2 + K) (hy : y ≤ -b ^ 2 + K) :
    (1 - θ) * x + θ * y ≤ -((1 - θ) * a + θ * b) ^ 2 + K - (2 / 9) * (b - a) ^ 2 := by
  have h0 : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1 / 3).trans hθ.1
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr (hθ.2.trans (by norm_num))
  have hc : (2 / 9 : ℝ) ≤ θ * (1 - θ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hθ.1) (sub_nonneg.mpr hθ.2)]
  have hSquare : (1 - θ) * a ^ 2 + θ * b ^ 2 =
      ((1 - θ) * a + θ * b) ^ 2 + θ * (1 - θ) * (b - a) ^ 2 := by ring
  linarith only [mul_le_mul_of_nonneg_left hx h1, mul_le_mul_of_nonneg_left hy h0, hSquare,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (b - a))]
 
set_option maxHeartbeats 1900000 in
/-- The first step's finite chord witness estimate in the paper's arctic
height and time coordinates. -/
theorem exists_probability_arctic_low_wall_le_top_failure (P : Parameters) (m : ℕ)
    {α β : ℝ} (hα : 0 < α) :
    ∃ k ≥ 1, ∃ C > 0, ∃ c > 0, ∀ {n d : ℕ} (_hd : 0 < d)
      (B : Resampling.Block (n + 1) m d) (_hTop : B.firstRank = 0)
      {u : ℝ} (_hu : 0 < u) (good : Data m d (n + 1) → Prop)
      (t₀ : Fin (d + 1)) (z K gap y p : ℝ)
      (_hgap : 0 ≤ gap) (_hv : stepMean P.weights u ≤ gap) (_hy : 0 ≤ y) (_hp : p < 1 / 2)
      (_hTail : C * Real.exp (-c * min (y ^ 2 / d) y) ≤ p)
      (q : ℕ) (_hQ : 2 * k * Real.sqrt d + β < q)
      (_hGood : ∀ σ : Configuration (n + 1), let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
        good D →
        chordSlope D 0 ∈ Icc α β ∧ chordSlope D (Fin.last m) ∈ Icc α β ∧
        (D.finish 0).val + m * q < n + 1 ∧ m * q ≤ (D.start (Fin.last m)).val ∧
        (∀ t : Fin (d + 1), rescaleColumn (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u)
          (probeVerticalScale P n u) t (D.lower.height t) ≤ -K) ∧
        arcticBlockChord P B u D 0 t₀ + (((m * q : ℕ) : ℝ) + y) / probeVerticalScale P n u ≤ z ∧
        (∀ t : Fin (d + 1), -K + (gap + ((m * q : ℕ) : ℝ) + y) / probeVerticalScale P n u <
          arcticBlockChord P B u D (Fin.last m) t)),
      probabilityOnConfigurations P.weights
        (fun σ => good (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ))) ≤
      probabilityOnConfigurations P.weights
        (fun σ : Configuration (n + 1) => arcticEnsemble P σ u 0 (arcticGridTime P n u (B.absRow t₀)) ≤ z) /
          (1 - p / (1 - p)) := by
  classical
  obtain ⟨k, hk, C, hC, c, hc, hRaw⟩ := exists_probability_low_wall_le_of_chord_margins P.weights
    P.weights_admissible m (β := β) hα
  refine ⟨k, hk, C, hC, c, hc, ?_⟩
  intro n d hd B hTop u hu good t₀ z K gap y p hgap hv hy hp hTail q hQ hGood
  let A := arcticBlockIntercept P n u B.firstRow
  let v := stepMean P.weights u
  let R := probeVerticalScale P n u
  let rawK := A - K * R
  let rawZ := A + v * t₀.val + z * R
  have hR : 0 < R := probeVerticalScale_pos P n hu
  have hTop₀ : B.absRank (0 : Fin (m + 1)) = 0 := by simp [Resampling.Block.absRank, hTop]
  have hEv (σ : Configuration (n + 1)) :
      ((column 0 (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ) (0, t₀)) : ℝ) ≤ rawZ) ↔
        arcticEnsemble P σ u 0 (arcticGridTime P n u (B.absRow t₀)) ≤ z := by
    have h := arcticBlock_extract_grid B P σ hu 0 t₀
    rw [hTop₀] at h
    rw [h, rescaleColumn, div_le_iff₀ hR]
    dsimp only [rawZ, A, v, R]
    constructor <;> intro h' <;> linarith only [h']
  have hProb := hRaw hd B hTop good t₀ rawZ (a := rawK) (v := v) (gap := gap) (y := y) (p := p)
    hgap hv hy hp hTail q hQ ?_
  · have hEq : (fun σ : Configuration (n + 1) =>
        (column 0 (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ) (0, t₀)) : ℝ) ≤ rawZ) =
        (fun σ => arcticEnsemble P σ u 0 (arcticGridTime P n u (B.absRow t₀)) ≤ z) :=
      funext fun σ => propext (hEv σ)
    rwa [hEq] at hProb
  · intro σ
    dsimp only
    intro hG
    let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
    obtain ⟨hS, hF, hsP, hfP, hW, hZ, hL⟩ := hGood σ hG
    refine ⟨hS, hF, hsP, hfP, ?_, ?_, ?_⟩
    · intro t
      have ht := hW t
      change ((D.lower.height t : ℝ) - A - v * t.val) / R ≤ -K at ht
      have hs := (div_le_iff₀ hR).mp ht
      dsimp only [rawK]
      linarith only [hs]
    · change (chordColumn 0 D 0 t₀ - A - v * t₀.val) / R + (((m * q : ℕ) : ℝ) + y) / R ≤ z at hZ
      rw [← add_div] at hZ
      have hs := (div_le_iff₀ hR).mp hZ
      dsimp only [rawZ]
      linarith only [hs]
    · intro t
      have ht := hL t
      change -K + (gap + ((m * q : ℕ) : ℝ) + y) / R <
        (chordColumn 0 D (Fin.last m) t - A - v * t.val) / R at ht
      have he : -K + (gap + ((m * q : ℕ) : ℝ) + y) / R =
          (-K * R + gap + ((m * q : ℕ) : ℝ) + y) / R := by
        field_simp [hR.ne']
        ring
      rw [he, div_lt_div_iff_of_pos_right hR] at ht
      dsimp only [rawK]
      linarith only [ht]

end

end SixVertexJams.WindowLowerTail
