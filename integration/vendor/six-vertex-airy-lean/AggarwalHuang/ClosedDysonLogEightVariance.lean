import AggarwalHuang.DysonGeneralSourceCovarianceBound
import AggarwalHuang.DysonCountVarianceHalfGridCovariance
import AggarwalHuang.ClosedDysonGeneralCountMean
import AggarwalHuang.DysonSaddleObservationBound
import AggarwalHuang.DysonBandSaddleSensitivity

/-! # Unconditional `O(D^8 (log N)^8)` Dyson count variance for general polynomial sources

Wires `dyson_source_covariance_bound_unconditional` into
`closedDysonCountVariance_le_of_narrow_midquantile_covariances_commonCap` and passes to
repeated (closed-chamber) sources via `closedDysonCountVariance_le_of_strictApprox`.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Unconditional common-cap variance bound for strict-chamber Dyson sources. -/
theorem strictDysonCountVariance_le_commonCap_unconditional {m : ℕ}
    {t A P₀ : ℝ} (ht : 0 < t) (x : strictChamber (m + 1))
    (hA : 0 ≤ A) (hX : ∀ i, |x.val i| ≤ A) (hP₀ : 1 ≤ P₀)
    (hN : criticalCount m ≤ P₀) (hT : t ≤ P₀) (hInvT : t⁻¹ ≤ P₀) (hAP : A ≤ P₀)
    (s : ℝ) :
    closedDysonCountVariance t ⟨x.val, x.property.monotone⟩ s ≤
      (3 * 10 ^ 42 : ℝ) * (Real.log (max 8000000 (6 * P₀))) ^ 8 := by
  let P : ℝ := max 8000000 (6 * P₀)
  have hP8 : 8000000 ≤ P := le_max_left _ _
  have hP6 : 6 * P₀ ≤ P := le_max_right _ _
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP₀Le : P₀ ≤ P := by linarith only [hP₀, hP6]
  have hNP : criticalCount m ≤ P := hN.trans hP₀Le
  have hTP : t ≤ P := hT.trans hP₀Le
  have hInvP : t⁻¹ ≤ P := hInvT.trans hP₀Le
  have hAP' : A ≤ P := hAP.trans hP₀Le
  have hLog : 1 ≤ Real.log P :=
    (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP8, Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hLog8 : 1 ≤ (Real.log P) ^ 8 := one_le_pow₀ hLog
  let C : ℝ := (2 * 10 ^ 41 : ℝ) * (Real.log P) ^ 8
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hMain := closedDysonCountVariance_le_of_narrow_midquantile_covariances_commonCap
    ht ⟨x.val, x.property.monotone⟩ hA hX hP1 hNP hTP hInvP hAP' hC0
  have hCov : ∀ i : Fin (m + 1),
      let μ : Measure ℝ := dysonEmpiricalLaw x.val
      let hμ := dysonEmpiricalLaw_ne_zero x.val
      let hτ := mul_pos ht (criticalCount_pos m)
      let ν := semicircleFreeConvolutionMeasure μ hμ hτ
      let η := (20000 * P ^ 10)⁻¹
      let q := upperTailQuantile (fun r => ν.real (Ici r)) (((i.val : ℝ) + 1 / 2) / criticalCount m)
      |covariance (fun y => (gueCountAbove (q + η) y : ℝ))
        (fun y => (gueCountAbove (q - η) y : ℝ))
        (dysonMotionMeasure t ⟨x.val, x.property.monotone⟩)| ≤ C := by
    intro i μ hμ hτ ν η q
    let w := stieltjesSubordination μ hμ hτ (q : ℂ)
    obtain ⟨hw, hMass, hEdge, hHalf⟩ := dyson_midquantile_saddle_data x.val ht i
    change 0 < w.im at hw
    change dysonHeightMass x.val w.re w.im = t⁻¹ at hMass
    change dysonGraphEdge t x.val w.re w.im = q at hEdge
    have hHalf' : (finiteDysonPhase t (dysonGraphEdge t x.val w.re w.im) x.val
        (stieltjesSpectralPoint w.re w.im)).im = Real.pi * ((i.val : ℝ) + 1 / 2) := hHalf
    have hQ5 : |q| ≤ 5 * P₀ := by
      rw [← hEdge]
      exact abs_dysonGraphEdge_le_five_commonCap x.val ht hw hMass hA hX (by linarith only [hP₀]) hN hT hAP
    have hηPos : 0 < η := by dsimp only [η]; positivity
    have hηWin : η ≤ 1 / (24 * P ^ 4) := by
      dsimp only [η]
      rw [one_div]
      exact inv_anti₀ (by positivity) (by
        have hP6' : 1 ≤ P ^ 6 := one_le_pow₀ hP1
        have hEq : 20000 * P ^ 10 = (20000 * P ^ 6) * P ^ 4 := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_right (by linarith only [hP6']) (by positivity))
    have hη1 : η ≤ 1 := by
      dsimp only [η]
      exact inv_le_one_of_one_le₀ (by have h10 : 1 ≤ P ^ 10 := one_le_pow₀ hP1; nlinarith only [h10])
    have hRef : dysonCriticalImaginaryPhase x.val ht q = Real.pi * ((i.val : ℝ) + 1 / 2) := by
      unfold dysonCriticalImaginaryPhase
      rw [← hEdge, stieltjesSubordination_at_dysonSaddle x.val ht hw hMass]
      exact hHalf'
    have hBandA : |dysonCriticalImaginaryPhase x.val ht (q + η) - Real.pi * ((i.val : ℝ) + 1 / 2)| ≤ 1 / 4 := by
      rw [← hRef]
      apply dysonCriticalImaginaryPhase_small_shift x.val ht hP1 hNP hInvP
      simpa only [add_sub_cancel_left, abs_of_pos hηPos] using hηWin
    have hBandB : |dysonCriticalImaginaryPhase x.val ht (q - η) - Real.pi * ((i.val : ℝ) + 1 / 2)| ≤ 1 / 4 := by
      rw [← hRef]
      apply dysonCriticalImaginaryPhase_small_shift x.val ht hP1 hNP hInvP
      simpa only [sub_sub_cancel_left, abs_neg, abs_of_pos hηPos] using hηWin
    let wa := stieltjesSubordination μ hμ hτ ((q + η : ℝ) : ℂ)
    let wb := stieltjesSubordination μ hμ hτ ((q - η : ℝ) : ℂ)
    have hwa : 0 < wa.im := dysonSubordination_im_pos_of_phase_half_band x.val ht i.val (q + η) hBandA
    have hwb : 0 < wb.im := dysonSubordination_im_pos_of_phase_half_band x.val ht i.val (q - η) hBandB
    obtain ⟨hMassa, hEdgea⟩ := dysonSaddle_of_subordination_im_pos x.val ht (q + η) hwa
    obtain ⟨hMassb, hEdgeb⟩ := dysonSaddle_of_subordination_im_pos x.val ht (q - η) hwb
    have hBound := dyson_source_covariance_bound_unconditional x.val x.property ht hw hMass i.val hHalf'
      hwa hwb hMassa hMassb hP8 hNP hTP hInvP
      (by rw [hEdgea, hEdgeb]; linarith only [hηPos])
      (by rw [hEdgea, hEdge]; simpa only [add_sub_cancel_left, abs_of_pos hηPos] using hηWin)
      (by rw [hEdgeb, hEdge]; simpa only [sub_sub_cancel_left, abs_neg, abs_of_pos hηPos] using hηWin)
      (by
        rw [hEdgea, hEdgeb, show (q + η) - (q - η) = 2 * η by ring, abs_of_pos (by positivity)]
        dsimp only [η]; field_simp [hP0.ne']; ring)
      hA hAP'
      (by
        rw [hEdgea]
        have h1 := abs_add_le q η
        rw [abs_of_pos hηPos] at h1
        linarith only [h1, hQ5, hη1, hP₀, hP6])
      (by
        rw [hEdgeb]
        have h1 := abs_sub q η
        rw [abs_of_pos hηPos] at h1
        linarith only [h1, hQ5, hη1, hP₀, hP6])
      hX
    rwa [hEdgea, hEdgeb] at hBound
  have hStep := hMain hCov s
  -- Absorb the lower-order `(Real.log P)^2` term into `(3 * 10^42) * (Real.log P)^8`
  have hLog768 : Real.log 768 ≤ 768 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 768); linarith only [h]
  have hLog10 : Real.log 10 ≤ 10 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10); linarith only [h]
  have hLog10P : Real.log (10 * P) ≤ 11 * Real.log P := by
    rw [Real.log_mul (by norm_num) hP0.ne']; linarith only [hLog10, hLog]
  have hLin : 24 * (Real.log 768 + 6 * Real.log (10 * P)) + 313 ≤ 30000 * Real.log P := by
    nlinarith only [hLog768, hLog10P, hLog]
  have hLin0 : 0 ≤ 24 * (Real.log 768 + 6 * Real.log (10 * P)) + 313 := by
    have h1 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (10 * P) := Real.log_nonneg (by linarith only [hP1])
    positivity
  have hSq : (24 * (Real.log 768 + 6 * Real.log (10 * P)) + 313) ^ 2 ≤ (30000 * Real.log P) ^ 2 :=
    pow_le_pow_left₀ hLin0 hLin 2
  have hPow28 : (Real.log P) ^ 2 ≤ (Real.log P) ^ 8 := pow_le_pow_right₀ hLog (by norm_num)
  dsimp only [C, P] at hStep hPow28 hLog8 hSq ⊢
  nlinarith only [hStep, hSq, hPow28, hLog8]

/-- Unconditional common-cap variance bound for closed-chamber (repeated) Dyson sources. -/
theorem closedDysonCountVariance_le_commonCap_unconditional {m : ℕ}
    {t A P₀ : ℝ} (ht : 0 < t) (x : closedChamber (m + 1)) (hM : 2 ≤ criticalCount m)
    (hA : 0 ≤ A) (hX : ∀ i, |x.val i| ≤ A) (hP₀ : 1 ≤ P₀)
    (hN : criticalCount m ≤ P₀) (hT : t ≤ P₀) (hInvT : t⁻¹ ≤ P₀) (hAP : A ≤ P₀)
    (s : ℝ) :
    closedDysonCountVariance t x s ≤
      (3 * 10 ^ 42 : ℝ) * (Real.log (max 8000000 (12 * P₀))) ^ 8 := by
  have hm2 : 2 ≤ m + 1 := by
    have hReal : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by simpa [criticalCount] using hM
    exact_mod_cast hReal
  apply closedDysonCountVariance_le_of_strictApprox hm2 ht x s
    ((3 * 10 ^ 42 : ℝ) * (Real.log (max 8000000 (12 * P₀))) ^ 8)
  filter_upwards [eventually_source_bound_strictBridgeEndpointApprox x hX] with j hj
  have hB := strictDysonCountVariance_le_commonCap_unconditional (P₀ := 2 * P₀) ht
    (strictBridgeEndpointApprox x j) (by linarith only [hA]) hj (by linarith only [hP₀])
    (hN.trans (by linarith only [hP₀])) (hT.trans (by linarith only [hP₀]))
    (hInvT.trans (by linarith only [hP₀])) (by linarith only [hAP, hP₀]) s
  rw [closedDysonCountVariance_strict hm2 ht] at hB
  simpa only [show (6 : ℝ) * (2 * P₀) = 12 * P₀ by ring] using hB

/-- Unconditional `O(D^8 (log N)^8)` variance bound for general polynomial Dyson sources. -/
theorem closedDysonCountVariance_le_polynomial_sources {m : ℕ}
    {t D : ℝ} (ht : 0 < t) (x : closedChamber (m + 1))
    (hN : 2 ≤ criticalCount m) (hD : 1 ≤ D)
    (hX : ∀ i, |x.val i| ≤ (criticalCount m) ^ D)
    (hT : t ≤ (criticalCount m) ^ D) (hInvT : t⁻¹ ≤ (criticalCount m) ^ D)
    (s : ℝ) :
    closedDysonCountVariance t x s ≤
      (2 * 10 ^ 54 : ℝ) * D ^ 8 * (Real.log (criticalCount m)) ^ 8 := by
  have hOne : 1 ≤ criticalCount m := by linarith only [hN]
  have hN0 : 0 < criticalCount m := criticalCount_pos m
  have hPow : criticalCount m ≤ (criticalCount m) ^ D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne hD
  have hBase := closedDysonCountVariance_le_commonCap_unconditional (P₀ := (criticalCount m) ^ D)
    ht x hN (Real.rpow_nonneg hN0.le D) hX (hOne.trans hPow) hPow hT hInvT le_rfl s
  have hND1 : 1 ≤ (criticalCount m) ^ D := hOne.trans hPow
  have hMaxLe : max (8000000 : ℝ) (12 * (criticalCount m) ^ D) ≤ 96000000 * (criticalCount m) ^ D :=
    max_le (by nlinarith only [hND1]) (by nlinarith only [hND1])
  have hMaxPos : 0 < max (8000000 : ℝ) (12 * (criticalCount m) ^ D) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hLogLe : Real.log (max (8000000 : ℝ) (12 * (criticalCount m) ^ D)) ≤
      28 * D * Real.log (criticalCount m) := by
    have h1 := Real.log_le_log hMaxPos hMaxLe
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN0] at h1
    have hLog2 : Real.log 2 ≤ Real.log (criticalCount m) := Real.log_le_log (by norm_num) hN
    have hLog96 : Real.log 96000000 ≤ 27 * Real.log 2 := by
      have hPow27 : (96000000 : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
      have h := Real.log_le_log (by norm_num) hPow27
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hLog2Pos : 0 ≤ Real.log (criticalCount m) := Real.log_nonneg hOne
    have hDLog : Real.log (criticalCount m) ≤ D * Real.log (criticalCount m) :=
      le_mul_of_one_le_left hLog2Pos hD
    nlinarith only [h1, hLog96, hLog2, hDLog]
  have hLogMaxNN : 0 ≤ Real.log (max (8000000 : ℝ) (12 * (criticalCount m) ^ D)) :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hPow8 : (Real.log (max (8000000 : ℝ) (12 * (criticalCount m) ^ D))) ^ 8 ≤
      (28 * D * Real.log (criticalCount m)) ^ 8 :=
    pow_le_pow_left₀ hLogMaxNN hLogLe 8
  have hAlg : (28 * D * Real.log (criticalCount m)) ^ 8 =
      (28 : ℝ) ^ 8 * D ^ 8 * (Real.log (criticalCount m)) ^ 8 := by ring
  rw [hAlg] at hPow8
  have hNN : 0 ≤ D ^ 8 * (Real.log (criticalCount m)) ^ 8 := by
    have : 0 ≤ Real.log (criticalCount m) := Real.log_nonneg hOne
    positivity
  calc
    closedDysonCountVariance t x s ≤
        (3 * 10 ^ 42 : ℝ) * (Real.log (max 8000000 (12 * (criticalCount m) ^ D))) ^ 8 := hBase
    _ ≤ (3 * 10 ^ 42 : ℝ) * ((28 : ℝ) ^ 8 * D ^ 8 * (Real.log (criticalCount m)) ^ 8) :=
        mul_le_mul_of_nonneg_left hPow8 (by positivity)
    _ ≤ (2 * 10 ^ 54 : ℝ) * D ^ 8 * (Real.log (criticalCount m)) ^ 8 := by
        have hC : (3 * 10 ^ 42 : ℝ) * (28 : ℝ) ^ 8 ≤ (2 * 10 ^ 54 : ℝ) := by norm_num
        nlinarith only [hC, hNN]

end
end AggarwalHuang
