import SixVertexJams.ArcticWitnessArithmetic

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe RowBridge
open scoped Topology

noncomputable section

set_option maxHeartbeats 2400000 in
/-- A lower curve cannot remain below a fixed height over an interval of
sufficiently large fixed length, uniformly over compact positive tilts. -/
theorem exists_arctic_lowerRank_high_in_interval (P : Parameters)
    {u₀ u₁ ε : ℝ} (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hε : 0 < ε) (m : ℕ)
    (hPrev : ArcticRankHeightTight P u₀ u₁ m) :
    ∃ ℓ > 0, ∀ a b : ℝ, b - a = ℓ → ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        ∀ r ∈ arcticClockRows P n u a b, arcticEnsemble P σ u (m + 1) (arcticGridTime P n u r) < -K) < ε := by
  classical
  let η := ε / 8
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨K, hK, hPoint⟩ := exists_arcticEnsemble_top_point_error P hu₀ hU hη
  obtain ⟨α, hα, β, hβ, hSpeed⟩ := exists_stepMean_compact_margin P hu₀ hU
  obtain ⟨s, hs, C, hC, c, hc, hFree⟩ :=
    exists_probability_arctic_low_wall_le_top_failure P m (β := β) hα
  obtain ⟨R, hR, hScale⟩ := exists_sqrt_lattice_duration_le_arctic P hu₀ hU
  have hExp : Tendsto (fun G : ℝ => C * Real.exp (-c * G)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    simpa only [Real.rpow_zero, one_mul, mul_zero] using tendsto_const_nhds.mul h
  let p : ℝ := 1 / 8
  have hp : 0 < p := by norm_num [p]
  obtain ⟨G, hG, hExpG⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hExp.eventually_lt_const hp)).exists
  let L := 2 * s + β + 2
  let J := ((m : ℝ) * L + G) * R
  have hL : 0 ≤ L := by dsimp [L]; linarith only [hs, hβ]
  have hJ : 0 ≤ J := mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) (zero_le_one.trans hG)) hR.le
  let ℓ := 18 * (2 * K + J + 2)
  have hℓ₁ : 1 ≤ ℓ := by dsimp [ℓ]; linarith only [hK, hJ]
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hSquare : Real.sqrt ℓ ≤ ℓ := by
    calc
      _ ≤ Real.sqrt (ℓ ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hℓ₁ (by decide : (2 : ℕ) ≠ 0))
      _ = _ := Real.sqrt_sq hℓ.le
  have hGap : 2 * K + 1 + J * Real.sqrt ℓ ≤ (2 / 9 : ℝ) * (ℓ / 2) ^ 2 := by
    have hJMul := mul_le_mul_of_nonneg_left hSquare hJ
    have hKMul := le_mul_of_one_le_right (show 0 ≤ 2 * K + 1 by positivity) hℓ₁
    have hEq : (2 / 9 : ℝ) * (ℓ / 2) ^ 2 = (2 * K + J + 2) * ℓ := by
      dsimp only [ℓ]
      ring
    rw [hEq]
    linarith only [hJMul, hKMul, hℓ]
  refine ⟨ℓ, hℓ, ?_⟩
  intro a b hDist
  have hab : a < b := by linarith only [hDist, hℓ]
  let T := max |a| |b|
  have hT : 0 ≤ T := (abs_nonneg a).trans (le_max_left _ _)
  have hTime (t : ℝ) (ht : t ∈ Icc a b) : |t| ≤ T :=
    abs_le.mpr ⟨(neg_le.mp ((neg_le_abs a).trans (le_max_left _ _))).trans ht.1,
      ht.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  obtain ⟨M₀, hM₀, hBound₀⟩ := arcticEnsemble_top_compact_height_tight P hu₀ hU hT hη
  obtain ⟨M₁, hM₁, hBound₁⟩ := hPrev T hT η hη
  let M := max M₀ M₁
  have hM : 0 < M := hM₀.trans_le (le_max_left _ _)
  let Kwall := M + β + J * Real.sqrt ℓ + 1
  have hWall : 0 < Kwall := by dsimp [Kwall]; positivity
  refine ⟨Kwall, hWall, ?_⟩
  filter_upwards [eventually_exists_arctic_witness_block P hu₀ hU hab m, hPoint T hT, hBound₀, hBound₁,
    eventually_arcticBlock_capacity P hu₀ hU hα hSpeed (half_pos hℓ) hT hM.le hL m,
    eventually_arctic_small_scales P hu₀ hU zero_lt_one]
    with n hBlock hPts hBoundTop hBoundBottom hCapacity hScales
  intro u hu
  have huPos := hu₀.trans_le hu.1
  obtain ⟨d, hd₃, B, t₀, hTop, hLower, hRows, hSpan, hθ⟩ := hBlock u hu
  have hd : 0 < d := by omega
  let x := arcticGridTime P n u B.firstRow
  let y := arcticGridTime P n u B.endRow
  let t := arcticGridTime P n u (B.absRow t₀)
  let θ := (t₀.val : ℝ) / d
  have hx : x ∈ Icc a b := by simpa only [Resampling.Block.absRow, Fin.val_zero, Nat.add_zero] using hRows 0
  have hy : y ∈ Icc a b := by simpa only [Resampling.Block.absRow, Resampling.Block.endRow, Fin.val_last] using hRows (Fin.last d)
  have ht : t ∈ Icc a b := hRows t₀
  have hClockSpan : y - x ≤ ℓ := by linarith only [hx.1, hy.2, hDist]
  have hDur : y - x = (d : ℝ) / probeTimeScale P n u := arcticBlockGridTime_duration P B u
  rw [hDist] at hSpan
  let q := ⌈2 * s * Real.sqrt d + β⌉₊ + 1
  let g := G * Real.sqrt d
  obtain ⟨hq₀, hq₁, hg, hMin, hRawShift⟩ := arcticBridge_displacements m d hd hs hβ hG
  change (q : ℝ) ≤ L * Real.sqrt d at hq₁
  change 2 * s * Real.sqrt d + β < q at hq₀
  change 0 ≤ g at hg
  change G ≤ min (g ^ 2 / d) g at hMin
  change ((m * q : ℕ) : ℝ) + g ≤ ((m : ℝ) * L + G) * Real.sqrt d at hRawShift
  have hTail : C * Real.exp (-c * min (g ^ 2 / d) g) ≤ p := by
    apply le_trans _ hExpG.le
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
    exact mul_le_mul_of_nonpos_left hMin (neg_nonpos.mpr hc.le)
  let Q := probeVerticalScale P n u
  have hQ := probeVerticalScale_pos P n huPos
  have hShift : (((m * q : ℕ) : ℝ) + g) / Q ≤ J * Real.sqrt ℓ := by
    calc
      _ ≤ (((m : ℝ) * L + G) * Real.sqrt d) / Q := div_le_div_of_nonneg_right hRawShift hQ.le
      _ ≤ J * Real.sqrt ((d : ℝ) / probeTimeScale P n u) := by
        rw [mul_div_assoc, show J = ((m : ℝ) * L + G) * R from rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hScale n d u hu) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hDur.symm.trans_le hClockSpan)) hJ
  have hβQ : β / Q ≤ β := (div_le_iff₀ hQ).2 (le_mul_of_one_le_right hβ.le (hScales u hu).2.2.2.1)
  have hTopRank : B.absRank (0 : Fin (m + 1)) = 0 := B.absRank_zero.trans hTop
  have hBottomRank : B.absRank (Fin.last m) = m := by simp [Resampling.Block.absRank, hTop]
  have hLowerRank : B.lowerRank = m + 1 := by simp [Resampling.Block.lowerRank, Resampling.Block.lastRank, hTop]
  let z := -t ^ 2 - K - 1
  let A := arcticBlockIntercept P n u B.firstRow
  let v := stepMean P.weights u
  let leftValue (D : Data m d (n + 1)) (j : Fin (m + 1)) :=
    rescaleColumn A v Q (0 : Fin (d + 1)) (column 0 (D.start j))
  let rightValue (D : Data m d (n + 1)) (j : Fin (m + 1)) :=
    rescaleColumn A v Q (Fin.last d) (column 0 (D.finish j))
  let good (D : Data m d (n + 1)) :=
    (∀ j : Fin (m + 1), (j = 0 ∨ j = Fin.last m) → |leftValue D j| ≤ M ∧ |rightValue D j| ≤ M) ∧
    leftValue D 0 ≤ -x ^ 2 + K ∧ rightValue D 0 ≤ -y ^ 2 + K ∧
    (∀ i : Fin (d + 1), rescaleColumn A v Q i (D.lower.height i) ≤ -Kwall)
  have hLeft (σ : Configuration (n + 1)) (j : Fin (m + 1)) :
      leftValue (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)) j = arcticEnsemble P σ u (B.absRank j) x := by
    simpa only [Resampling.Block.absRow, Fin.val_zero, Nat.add_zero] using (arcticBlock_extract_grid B P σ huPos j 0).symm
  have hRight (σ : Configuration (n + 1)) (j : Fin (m + 1)) :
      rightValue (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)) j = arcticEnsemble P σ u (B.absRank j) y := by
    simpa only [Resampling.Block.absRow, Resampling.Block.endRow, Fin.val_last] using
      (arcticBlock_extract_grid B P σ huPos j (Fin.last d)).symm
  have hProb := hFree hd B hTop huPos good t₀ z Kwall β g p hβ.le
    (by have h := (hSpeed u hu).2; linarith only [h, hα]) hg (by norm_num [p]) hTail q hq₀ ?_
  · let E (σ : Configuration (n + 1)) := ∀ r ∈ arcticClockRows P n u a b,
      arcticEnsemble P σ u (m + 1) (arcticGridTime P n u r) < -Kwall
    let bad₀ (σ : Configuration (n + 1)) := ∃ t' : ℝ, |t'| ≤ T ∧ M₀ < |arcticEnsemble P σ u 0 t'|
    let bad₁ (σ : Configuration (n + 1)) := ∃ t' : ℝ, |t'| ≤ T ∧ M₁ < |arcticEnsemble P σ u m t'|
    let err (t' : ℝ) (σ : Configuration (n + 1)) := K < |arcticEnsemble P σ u 0 t' + t' ^ 2|
    let Gd (σ : Configuration (n + 1)) := good (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ))
    have hCover (σ : Configuration (n + 1)) (hσ : E σ) :
        Gd σ ∨ (bad₀ σ ∨ (bad₁ σ ∨ (err x σ ∨ err y σ))) := by
      by_cases hBad₀ : bad₀ σ
      · exact Or.inr (Or.inl hBad₀)
      by_cases hBad₁ : bad₁ σ
      · exact Or.inr (Or.inr (Or.inl hBad₁))
      by_cases hErrX : err x σ
      · exact Or.inr (Or.inr (Or.inr (Or.inl hErrX)))
      by_cases hErrY : err y σ
      · exact Or.inr (Or.inr (Or.inr (Or.inr hErrY)))
      left
      change good _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hLeft, hRight]
        rcases hj with rfl | rfl
        · rw [hTopRank]
          exact ⟨(le_of_not_gt (fun h => hBad₀ ⟨x, hTime x hx, h⟩)).trans (le_max_left _ _),
            (le_of_not_gt (fun h => hBad₀ ⟨y, hTime y hy, h⟩)).trans (le_max_left _ _)⟩
        · rw [hBottomRank]
          exact ⟨(le_of_not_gt (fun h => hBad₁ ⟨x, hTime x hx, h⟩)).trans (le_max_right _ _),
            (le_of_not_gt (fun h => hBad₁ ⟨y, hTime y hy, h⟩)).trans (le_max_right _ _)⟩
      · rw [hLeft, hTopRank]
        linarith only [(le_abs_self (arcticEnsemble P σ u 0 x + x ^ 2)).trans (le_of_not_gt hErrX)]
      · rw [hRight, hTopRank]
        linarith only [(le_abs_self (arcticEnsemble P σ u 0 y + y ^ 2)).trans (le_of_not_gt hErrY)]
      · intro i
        have h := arcticBlock_lower_grid B P σ huPos i
          (hLower.trans_le (by unfold Resampling.Block.absRow; omega))
        rw [hLowerRank] at h
        have hi : B.absRow i ∈ arcticClockRows P n u a b :=
          (mem_arcticClockRows P n u a b _).2 ⟨B.absRow_le i, hRows i⟩
        exact (h ▸ hσ (B.absRow i) hi).le
    have hTopSmall := hPts u hu t (hTime t ht)
    have hTopBad : probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        arcticEnsemble P σ u 0 t ≤ z) ≤ probabilityOnConfigurations P.weights (err t) := by
      apply probabilityOnConfigurations_mono
      intro σ h'
      change arcticEnsemble P σ u 0 t ≤ -t ^ 2 - K - 1 at h'
      change K < |arcticEnsemble P σ u 0 t + t ^ 2|
      exact (show K < -(arcticEnsemble P σ u 0 t + t ^ 2) by linarith only [h']).trans_le (neg_le_abs _)
    have hGoodSmall : probabilityOnConfigurations P.weights Gd < 2 * η := by
      have h := hTopBad.trans_lt hTopSmall
      have hDen : (1 - p / (1 - p)) = (6 : ℝ) / 7 := by norm_num [p]
      change probabilityOnConfigurations P.weights Gd ≤ _ at hProb
      rw [hDen] at hProb
      linarith only [hProb, h, hη]
    have hP0 : probabilityOnConfigurations P.weights bad₀ < η := hBoundTop u hu
    have hP1 : probabilityOnConfigurations P.weights bad₁ < η := hBoundBottom u hu
    have hPx : probabilityOnConfigurations P.weights (err x) < η := hPts u hu x (hTime x hx)
    have hPy : probabilityOnConfigurations P.weights (err y) < η := hPts u hu y (hTime y hy)
    have hP := (probabilityOnConfigurations_mono P.weights hCover).trans
      (probabilityOnConfigurations_or_le P.weights Gd (fun σ => bad₀ σ ∨ bad₁ σ ∨ err x σ ∨ err y σ))
    have hP' := probabilityOnConfigurations_or_le P.weights bad₀ (fun σ => bad₁ σ ∨ err x σ ∨ err y σ)
    have hP'' := probabilityOnConfigurations_or_le P.weights bad₁ (fun σ => err x σ ∨ err y σ)
    have hP''' := probabilityOnConfigurations_or_le P.weights (err x) (err y)
    change probabilityOnConfigurations P.weights E < ε
    dsimp only [η] at hGoodSmall hP0 hP1 hPx hPy
    linarith only [hP, hP', hP'', hP''', hGoodSmall, hP0, hP1, hPx, hPy, hε]
  · intro σ
    dsimp only
    intro hGood
    let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
    have hG (j : Fin (m + 1)) (hj : j = 0 ∨ j = Fin.last m) :
        |arcticEnsemble P σ u (B.absRank j) x| ≤ M ∧ |arcticEnsemble P σ u (B.absRank j) y| ≤ M := by
      have h := hGood.1 j hj
      rwa [hLeft, hRight] at h
    have hG0 := hG 0 (Or.inl rfl)
    have hGm := hG (Fin.last m) (Or.inr rfl)
    have hMargin (j : Fin (m + 1)) (hj : |arcticEnsemble P σ u (B.absRank j) x| ≤ M ∧
        |arcticEnsemble P σ u (B.absRank j) y| ≤ M) :=
      hCapacity u hu B (hSpan.trans_eq hDur) (hTime x hx) (hTime y hy) q hq₁ σ j hj.1 hj.2
    obtain ⟨hSl0, _, hC0⟩ := hMargin 0 hG0
    obtain ⟨hSlm, hCm, _⟩ := hMargin (Fin.last m) hGm
    refine ⟨hSl0, hSlm, hC0, hCm, hGood.2.2.2, ?_, ?_⟩
    · have hUpL := hGood.2.1
      have hUpR := hGood.2.2.1
      rw [hLeft] at hUpL
      rw [hRight] at hUpR
      have hPar := parabola_chord_central_third x y _ _ θ K hθ hUpL hUpR
      rw [← show t = (1 - θ) * x + θ * y from arcticBlockGridTime_convex P B huPos hd t₀] at hPar
      have hS := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (half_pos hℓ).le hSpan 2) (show (0 : ℝ) ≤ 2 / 9 by norm_num)
      rw [arcticBlockChord_eq_config_endpoint_chord P B σ huPos hd 0 t₀ (arcticBlock_start_le_finish B σ 0)]
      change (1 - θ) * arcticEnsemble P σ u (B.absRank 0) x + θ * arcticEnsemble P σ u (B.absRank 0) y +
        (((m * q : ℕ) : ℝ) + g) / Q ≤ z
      dsimp only [z]
      linarith only [hPar, hS, hShift, hGap]
    · intro i
      let w := (i.val : ℝ) / d
      have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
      have hw₀ : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) hd'.le
      have hw₁ : 0 ≤ 1 - w := sub_nonneg.mpr ((div_le_iff₀ hd').2
        (by simpa only [one_mul, Nat.cast_le] using (show i.val ≤ d by have := i.isLt; omega)))
      have hCh := arcticBlockChord_eq_config_endpoint_chord P B σ huPos hd (Fin.last m) i
        (arcticBlock_start_le_finish B σ (Fin.last m))
      have hBot : -M ≤ arcticBlockChord P B u D (Fin.last m) i := by
        rw [hCh]
        change -M ≤ (1 - w) * arcticEnsemble P σ u (B.absRank (Fin.last m)) x +
          w * arcticEnsemble P σ u (B.absRank (Fin.last m)) y
        linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hGm.1).1 hw₁,
          mul_le_mul_of_nonneg_left (abs_le.mp hGm.2).1 hw₀]
      have hsum : (β + ((m * q : ℕ) : ℝ) + g) / Q ≤ β + J * Real.sqrt ℓ := by
        rw [add_assoc, add_div]
        exact add_le_add hβQ hShift
      change -Kwall + (β + ((m * q : ℕ) : ℝ) + g) / Q < arcticBlockChord P B u D (Fin.last m) i
      dsimp only [Kwall]
      linarith only [hBot, hsum]

end

end SixVertexJams.WindowLowerTail
