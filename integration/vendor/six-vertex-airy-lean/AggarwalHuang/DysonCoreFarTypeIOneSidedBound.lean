import AggarwalHuang.DysonSourceLocalTinyFarExponentialIntegral
import AggarwalHuang.DysonExponentialCoreFarGraphTransfer
import AggarwalHuang.DysonExponentialCoreFarPhaseIntegral
import AggarwalHuang.DysonNativeExponentialFarGraphDiscrepancy
import AggarwalHuang.DysonNativeExponentialFiniteCutDiscrepancy
import AggarwalHuang.DysonBareGaussianPairWholeDescent
import AggarwalHuang.DysonSourceExponentialAnnulusFrame
import AggarwalHuang.DysonMorseUnsquaredPoleBoxIntegral
import AggarwalHuang.DysonMorseLocalDescentFarAscentGaussianMass
import AggarwalHuang.DysonMorseTinyAscentFarGaussianPoleMass
import AggarwalHuang.ThreePoleFarSectionIntegral
import AggarwalHuang.DysonNativeCoreCutDiscrepancyBinding

/-! # Type-I core-far one-sided bounds for arbitrary bounded masks

On the well-separated core-far region `|s_core| ≤ r_a`, `|q_far| ≥ 10 * r_b`, every kernel
whose far variable sits in the Gaussian denominator (`Ea`, `Eb`, `Rb`, `Ra`) is absolutely
integrable with any measurable mask `‖τ‖ ≤ 1`, bounded by `C * (Real.log P)^4`.
-/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6500000

/-- Outer-core separation from any descent sheet point of a nearby (or identical) saddle. -/
theorem DysonDescentGraphPhaseData.outer_core_descent_sheet_separation
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (S : ℝ → ℂ) (hUpper : ∀ s, 0 < (S s).im)
    (hPhase : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s^2 / 2 : ℝ) : ℂ))
    {p : ℝ} (hpLo : dysonResidueRadialCutoff x u₁ v₁ P / 60 ≤ |p|)
    (hpHi : |p| ≤ dysonResidueRadialCutoff x u₁ v₁ P)
    (l : Bool) (q : Ioi (0 : ℝ)) (e g : Bool) :
    dysonResidueRadialCutoff x u₁ v₁ P / 250000 ≤
      ‖dysonConjugateIf e (D₂.sheet l q) - dysonConjugateIf g (S p)‖ := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
  let κ₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let κ₂ := ‖dysonSaddleHessian x u₂ v₂‖
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  obtain ⟨hr₁, hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂, hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change κ₁ * r₁^2 / 2 = (P^2)⁻¹ at hScale₁
  change κ₂ * r₂^2 / 2 = (P^2)⁻¹ at hScale₂
  have hκ₁ : 0 < κ₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hκ₂ : 0 < κ₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hNear₁, hNear₂, hRatio₁, hRatio₂, hSmall₁, hSmall₂⟩ :=
    dyson_mixed_intrinsic_cutoff_radii_comparable x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hInv hShift hCenters
  change ‖s₂ - s₁‖ ≤ r₁ / 100 at hNear₁
  change ‖s₂ - s₁‖ ≤ r₂ / 100 at hNear₂
  change r₁ ≤ (4/3 : ℝ) * r₂ at hRatio₁
  change r₂ ≤ (4/3 : ℝ) * r₁ at hRatio₂
  change r₁ ≤ v₁ / 10000 at hSmall₁
  change r₂ ≤ v₂ / 10000 at hSmall₂
  have hpSmall : κ₁ * p^2 / 2 ≤ (P^2)⁻¹ := by
    have hSq : p^2 ≤ r₁^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p) hpHi 2
    rw [← hScale₁]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ₁.le) (by norm_num)
  have hCoreDist : ‖S p - s₁‖ ≤ 2 * |p| :=
    norm_dyson_small_radial_ascent_sub_saddle_le_twice_abs x ht hv₁ hMass₁ k₁ hBand₁ hP
      S hUpper hPhase hpSmall
  have hSep : r₁ / 250000 ≤ ‖D₂.sheet l q - S p‖ := by
    have hq0 : 0 < q.val := q.prop
    by_cases hFar : 100 * (P^2)⁻¹ ≤ q.val
    · have hWFar : 100 * (P^2)⁻¹ ≤ ‖finiteDysonPhase t b x (D₂.sheet l q) - finiteDysonPhase t b x s₂‖ := by
        rw [D₂.sheet_phase l q]
        rw [show finiteDysonPhase t b x s₂ - (q.val : ℂ) - finiteDysonPhase t b x s₂ = -(q.val : ℂ) by ring]
        simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hFar
      have hOuter : 4 * r₂ ≤ ‖D₂.sheet l q - s₂‖ :=
        dyson_far_phase_distance_from_saddle x ht hv₂ hMass₂ hr₂ (by linarith only [hSmall₂, hv₂]) hScale₂ hWFar
      have hNear' : ‖s₁ - s₂‖ ≤ r₂ / 100 := by simpa only [norm_sub_rev] using hNear₂
      have hSp₂ : ‖S p - s₂‖ ≤ ‖S p - s₁‖ + ‖s₁ - s₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub (S p) s₁ s₂
      have hTri : ‖D₂.sheet l q - s₂‖ ≤ ‖D₂.sheet l q - S p‖ + ‖S p - s₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub (D₂.sheet l q) (S p) s₂
      linarith only [hOuter, hTri, hSp₂, hCoreDist, hpHi, hNear', hRatio₁, hr₁, hr₂]
    · push_neg at hFar
      obtain ⟨G₂, hG₂, hSrc₂, hTarget₂, -, -⟩ := exists_dysonSaddleMorse_inverse x ht hv₂ hMass₂
      obtain ⟨d₂, -, hd₂, -, hDir₂, -, -, -, -⟩ := exists_unit_positive_steep_directions
        (dysonSaddleHessian x u₂ v₂) (dysonSaddleHessian_re_pos x u₂ hv₂)
      have hDesc₂ : dysonSaddleHessian x u₂ v₂ * d₂^2 = (((-1 : ℝ) * κ₂ : ℝ) : ℂ) := by
        simpa only [neg_one_mul, Complex.ofReal_neg] using hDir₂
      have h10r₂ : 10 * r₂ ≤ v₂ / 6400 := by
        have hNormHalf : ‖dysonSaddleHessian x u₂ v₂ * d₂^2 / 2‖ = κ₂ / 2 := by
          simp only [norm_div, norm_mul, norm_pow, hd₂, one_pow, mul_one, Complex.norm_ofNat, κ₂]
        have hInv10 : ((P / 10)^2)⁻¹ = 100 * (P^2)⁻¹ := by field_simp [hP0.ne']; ring
        have hScale10 : ‖dysonSaddleHessian x u₂ v₂ * d₂^2 / 2‖ * (10 * r₂)^2 = ((P / 10)^2)⁻¹ := by
          rw [hNormHalf, hInv10]; nlinarith only [hScale₂]
        have hS10 := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₂ k₂
          (show 100000 ≤ P / 10 by linarith only [hP]) (by rw [hd₂]; norm_num)
          (hBand₂.trans (by norm_num : (1/4 : ℝ) ≤ 1/2)) hScale10
        linarith only [hS10, hv₂]
      have hRQ₂ : κ₂ * (10 * r₂)^2 / 2 = 100 * (P^2)⁻¹ := by nlinarith only [hScale₂]
      obtain ⟨εW, hεW, hRayW⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂
        (hBand₂.trans_lt (by norm_num : (1/4 : ℝ) < 1/2)) (Or.inr rfl) hG₂ hSrc₂ hTarget₂ hκ₂ hDesc₂
        (by rw [hd₂]; norm_num) (by positivity) h10r₂ (by positivity) hRQ₂.ge (D₂.sheet l) (D₂.sheet_upper l)
        (fun r => by simpa only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, sub_eq_add_neg] using D₂.sheet_phase l r)
      let pw := Real.sqrt (2 * q.val / κ₂)
      have hpwPos : 0 < pw := Real.sqrt_pos.mpr (by positivity)
      have hpwSq : pw^2 = 2 * q.val / κ₂ := Real.sq_sqrt (by positivity)
      have hpwPhase : κ₂ * pw^2 / 2 = q.val := by rw [hpwSq]; field_simp [hκ₂.ne']
      have hpwLe : pw ≤ 10 * r₂ := by
        apply (sq_le_sq₀ hpwPos.le (by positivity)).mp
        apply (mul_le_mul_iff_right₀ hκ₂).mp
        nlinarith only [hpwPhase, hFar, hRQ₂]
      have hwEq : D₂.sheet l q = dysonMorseRay G₂ d₂ (εW * pw) := by
        have h := hRayW pw hpwPos (hpwPhase.le.trans hFar.le)
        convert h using 2
        exact Subtype.ext hpwPhase.symm
      have hεWabs : |εW| = 1 := by rcases hεW with rfl | rfl <;> norm_num
      have hAbsPw : |εW * pw| ≤ 10 * r₂ := by rw [abs_mul, hεWabs, one_mul, abs_of_pos hpwPos]; exact hpwLe
      have hwData := dysonMorseRay_point_data x hv₂ G₂ hG₂ hSrc₂ hTarget₂ (by rw [hd₂]; norm_num) h10r₂ hAbsPw
      have hwBall : D₂.sheet l q ∈ ball s₂ (v₂ / 400) := by rw [hwEq]; exact hwData.2.1
      have hwCoord : ‖dysonSaddleMorseCoordinate x t u₂ v₂ (D₂.sheet l q)‖ ≤ 10 * r₂ := by
        rw [hwEq, hwData.2.2, norm_mul, Complex.norm_real, Real.norm_eq_abs, hd₂, mul_one]
        exact hAbsPw
      have hSp₂Dist : ‖S p - s₂‖ ≤ 3 * r₂ := by
        have hNear' : ‖s₁ - s₂‖ ≤ r₂ / 100 := by simpa only [norm_sub_rev] using hNear₂
        have hTri := norm_sub_le_norm_sub_add_norm_sub (S p) s₁ s₂
        linarith only [hTri, hCoreDist, hpHi, hNear', hRatio₁, hr₂]
      have hSpBall : S p ∈ ball s₂ (v₂ / 400) := by
        rw [mem_ball, dist_eq_norm]
        linarith only [hSp₂Dist, hSmall₂, hv₂]
      have hs₂Ball : s₂ ∈ ball s₂ (v₂ / 400) := mem_ball_self (by positivity)
      have hCZero : dysonSaddleMorseCoordinate x t u₂ v₂ s₂ = 0 :=
        (dysonSaddleMorseCoordinate_properties x ht hv₂ hMass₂).2.1
      have hSpCoord : ‖dysonSaddleMorseCoordinate x t u₂ v₂ (S p)‖ ≤ 4 * r₂ := by
        have h := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₂ hMass₂ hs₂Ball hSpBall).1
        rw [hCZero, sub_zero] at h
        linarith only [h, hSp₂Dist, hr₂]
      have hDiffCoord : ‖dysonSaddleMorseCoordinate x t u₂ v₂ (S p) -
          dysonSaddleMorseCoordinate x t u₂ v₂ (D₂.sheet l q)‖ ≤ (9/8 : ℝ) * ‖S p - D₂.sheet l q‖ := by
        have h := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₂ hMass₂ hwBall hSpBall).1
        simpa only [norm_sub_rev] using h
      have hwBallBig : D₂.sheet l q ∈ ball s₂ (v₂ / 100) := by
        rw [mem_ball] at hwBall ⊢; linarith only [hwBall, hv₂]
      have hSpBallBig : S p ∈ ball s₂ (v₂ / 100) := by
        rw [mem_ball] at hSpBall ⊢; linarith only [hSpBall, hv₂]
      have hPhiW := (dysonSaddleMorseCoordinate_properties x ht hv₂ hMass₂).2.2.1 (D₂.sheet l q) hwBallBig
      have hPhiSp := (dysonSaddleMorseCoordinate_properties x ht hv₂ hMass₂).2.2.1 (S p) hSpBallBig
      have hPhiFactor : finiteDysonPhase t b x (S p) - finiteDysonPhase t b x (D₂.sheet l q) =
          dysonSaddleHessian x u₂ v₂ *
            ((dysonSaddleMorseCoordinate x t u₂ v₂ (S p) + dysonSaddleMorseCoordinate x t u₂ v₂ (D₂.sheet l q)) *
             (dysonSaddleMorseCoordinate x t u₂ v₂ (S p) - dysonSaddleMorseCoordinate x t u₂ v₂ (D₂.sheet l q))) / 2 := by
        linear_combination hPhiSp - hPhiW
      have hPhiUpper : ‖finiteDysonPhase t b x (S p) - finiteDysonPhase t b x (D₂.sheet l q)‖ ≤
          8 * κ₂ * r₂ * ‖D₂.sheet l q - S p‖ := by
        rw [hPhiFactor, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
        have hSum : ‖dysonSaddleMorseCoordinate x t u₂ v₂ (S p) +
            dysonSaddleMorseCoordinate x t u₂ v₂ (D₂.sheet l q)‖ ≤ 14 * r₂ :=
          (norm_add_le _ _).trans (by linarith only [hSpCoord, hwCoord])
        have hProd := mul_le_mul hSum hDiffCoord (norm_nonneg _) (by positivity)
        have hMul := mul_le_mul_of_nonneg_left hProd hκ₂.le
        rw [norm_sub_rev (S p)] at hMul
        change κ₂ * (‖_ + _‖ * ‖_ - _‖) / 2 ≤ _
        linarith only [hMul, mul_nonneg (mul_nonneg hκ₂.le hr₂.le) (norm_nonneg (D₂.sheet l q - S p))]
      -- Lower bound on ‖Φ_b(S p) - Φ_b(w)‖ via phase gap
      let B := dysonMixedSourceRadius x ht a b A
      have hB := dysonMixedSourceRadius_bounds x ht (a := a) (b := b) hA
      have hB0 : 0 ≤ B := zero_le_one.trans hB.1
      have hRadius : B ≤ 256 * P^3 := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂
        hMass₁ hMass₂ rfl rfl hP1 hN hT hInv hA hAP hX ha hb
      have hShiftOne : |a - b| ≤ 1 := hShift.trans (inv_le_one_of_one_le₀ (by
        have h10 : 1 ≤ P^10 := one_le_pow₀ hP1; nlinarith only [h10]))
      have hSpNorm : ‖S p‖ ≤ B + (P^2)⁻¹ := by
        have hPhase' : finiteDysonPhase t a x (S p) = dysonCriticalPhase x ht a + (((1 : ℝ) * (κ₁ * p^2 / 2) : ℝ) : ℂ) := by
          rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl, one_mul]; exact hPhase p
        have hN₀ := norm_steep_point_le_source_radius (σ := 1) x ht hA hX (by positivity)
          (by norm_num) hPhase'
        have hBa : dysonPhasePairRadiusBase (m + 1) t a A (dysonCriticalPhase x ht a) ≤ B := le_max_left _ _
        linarith only [hN₀, hBa, hpSmall]
      have hObsErr := dyson_mixed_observation_phase_error_le x ht hP1 hN hInv hShiftOne hB.2.1 hB.2.2 hSpNorm
      have hErrSmall : |a - b| * P * (3 + 2 * B + (P^2)⁻¹) ≤ (P^2)⁻¹ / 10000 := by
        have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
        have h3B : 3 + 2 * B + (P^2)⁻¹ ≤ 516 * P^3 := by
          have hP3 : 1 ≤ P^3 := one_le_pow₀ hP1
          linarith only [hRadius, hε1, hP3]
        have hProd := mul_le_mul (mul_le_mul_of_nonneg_right hShift hP0.le) h3B
          (by positivity) (by positivity)
        have hBound : (10000 * P^10)⁻¹ * P * (516 * P^3) ≤ (P^2)⁻¹ / 10000 := by
          have hP4 : (1000000 : ℝ)^4 ≤ P^4 := pow_le_pow_left₀ (by norm_num) hP 4
          have hEq1 : (10000 * P^10)⁻¹ * P * (516 * P^3) = 516 / (10000 * P^6) := by
            field_simp [hP0.ne']
          have hEq2 : (P^2)⁻¹ / 10000 = 1 / (10000 * P^2) := by
            field_simp [hP0.ne']
          rw [hEq1, hEq2, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hP4, sq_nonneg P]
        exact hProd.trans hBound
      have hPhiId : finiteDysonPhase t b x (S p) - finiteDysonPhase t b x (D₂.sheet l q) =
          (((κ₁ * p^2 / 2 + q.val : ℝ) : ℂ)) +
            (dysonCriticalPhase x ht a - dysonCriticalPhase x ht b) -
            (finiteDysonPhase t a x (S p) - finiteDysonPhase t b x (S p)) := by
        have hW := D₂.sheet_phase l q
        have hS := hPhase p
        rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl,
            dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
        change _ = (((κ₁ * p^2 / 2 + q.val : ℝ) : ℂ)) +
          (finiteDysonPhase t a x s₁ - finiteDysonPhase t b x s₂) -
          (finiteDysonPhase t a x (S p) - finiteDysonPhase t b x (S p))
        rw [hW, hS]; push_cast; ring
      have hMainPos : (P^2)⁻¹ / 3600 ≤ κ₁ * p^2 / 2 + q.val := by
        have hSq : (r₁ / 60)^2 ≤ p^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hpLo 2
        have hMul := mul_le_mul_of_nonneg_left hSq hκ₁.le
        have hq0 : 0 < q.val := q.prop
        nlinarith only [hMul, hScale₁, hq0]
      have hPhiLower : (P^2)⁻¹ / 10000 ≤ ‖finiteDysonPhase t b x (S p) - finiteDysonPhase t b x (D₂.sheet l q)‖ := by
        have hTri := norm_sub_le ((((κ₁ * p^2 / 2 + q.val : ℝ) : ℂ)))
          ((finiteDysonPhase t a x (S p) - finiteDysonPhase t b x (S p)) -
           (dysonCriticalPhase x ht a - dysonCriticalPhase x ht b))
        have hEq2 : (((κ₁ * p^2 / 2 + q.val : ℝ) : ℂ)) -
            ((finiteDysonPhase t a x (S p) - finiteDysonPhase t b x (S p)) -
             (dysonCriticalPhase x ht a - dysonCriticalPhase x ht b)) =
            finiteDysonPhase t b x (S p) - finiteDysonPhase t b x (D₂.sheet l q) := by
          rw [hPhiId]; ring
        have hErrNorm : ‖(finiteDysonPhase t a x (S p) - finiteDysonPhase t b x (S p)) -
            (dysonCriticalPhase x ht a - dysonCriticalPhase x ht b)‖ ≤ (P^2)⁻¹ / 10000 :=
          ((norm_sub_le _ _).trans (by rw [add_comm]; exact hObsErr)).trans hErrSmall
        have hReNorm : ‖(((κ₁ * p^2 / 2 + q.val : ℝ) : ℂ))‖ = κ₁ * p^2 / 2 + q.val := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hMainPos, hε])]
        have hSub : ‖(((κ₁ * p^2 / 2 + q.val : ℝ) : ℂ))‖ -
            ‖(finiteDysonPhase t a x (S p) - finiteDysonPhase t b x (S p)) -
             (dysonCriticalPhase x ht a - dysonCriticalPhase x ht b)‖ ≤
            ‖finiteDysonPhase t b x (S p) - finiteDysonPhase t b x (D₂.sheet l q)‖ := by
          rw [← hEq2]; exact norm_sub_norm_le _ _
        linarith only [hSub, hReNorm, hMainPos, hErrNorm, hε]
      have hChain : (P^2)⁻¹ / 10000 ≤ 8 * κ₂ * r₂ * ‖D₂.sheet l q - S p‖ := hPhiLower.trans hPhiUpper
      have hMulR₂ := mul_le_mul_of_nonneg_left hChain hr₂.le
      have hCancel : r₂ * (8 * κ₂ * r₂ * ‖D₂.sheet l q - S p‖) = 16 * (P^2)⁻¹ * ‖D₂.sheet l q - S p‖ := by
        rw [show r₂ * (8 * κ₂ * r₂ * ‖D₂.sheet l q - S p‖) = 16 * (κ₂ * r₂^2 / 2) * ‖D₂.sheet l q - S p‖ by ring, hScale₂]
      rw [hCancel] at hMulR₂
      have hR₂Bound : r₂ / 160000 ≤ ‖D₂.sheet l q - S p‖ := by
        have hDiv : (P^2)⁻¹ * (r₂ / 160000) ≤ (P^2)⁻¹ * ‖D₂.sheet l q - S p‖ := by
          nlinarith only [hMulR₂]
        exact (mul_le_mul_iff_right₀ hε).mp hDiv
      linarith only [hR₂Bound, hRatio₁, hr₁]
  exact hSep.trans (norm_sub_le_norm_conjugateIf_sub (D₂.sheet_upper l q).le (hUpper p).le e g)

/-- Full-core separation from any far ascent point (`q > 100 * (P^2)⁻¹`) of a nearby saddle. -/
theorem dyson_full_core_far_ascent_separation
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (S : ℝ → ℂ) (hUpper : ∀ s, 0 < (S s).im)
    (hPhase : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s^2 / 2 : ℝ) : ℂ))
    {p : ℝ} (hp : |p| ≤ dysonResidueRadialCutoff x u₁ v₁ P)
    {z : ℂ} (hz : 0 ≤ z.im)
    (hZFar : 100 * (P^2)⁻¹ ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z -
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖)
    (f g : Bool) :
    dysonResidueRadialCutoff x u₁ v₁ P / 2 ≤ ‖dysonConjugateIf f z - dysonConjugateIf g (S p)‖ := by
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁, hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂, hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  obtain ⟨-, hNear₂, hRatio₁, -, -, hSmall₂⟩ :=
    dyson_mixed_intrinsic_cutoff_radii_comparable x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hInv hShift hCenters
  change ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤ r₂ / 100 at hNear₂
  change r₁ ≤ (4/3 : ℝ) * r₂ at hRatio₁
  change r₂ ≤ v₂ / 10000 at hSmall₂
  have hκ₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hpSmall : ‖dysonSaddleHessian x u₁ v₁‖ * p^2 / 2 ≤ (P^2)⁻¹ := by
    have hSq : p^2 ≤ r₁^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p) hp 2
    rw [← hScale₁]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ₁.le) (by norm_num)
  have hCore := norm_dyson_small_radial_ascent_sub_saddle_le_twice_abs x ht hv₁ hMass₁ k₁ hBand₁ hP
    S hUpper hPhase hpSmall
  have hZ := dyson_far_phase_distance_from_saddle x ht hv₂ hMass₂ hr₂
    (by linarith only [hSmall₂, hv₂] : 4 * r₂ ≤ v₂ / 400) hScale₂ hZFar
  have hNear' : ‖stieltjesSpectralPoint u₁ v₁ - stieltjesSpectralPoint u₂ v₂‖ ≤ r₂ / 100 := by
    simpa only [norm_sub_rev] using hNear₂
  have hCore₂ := norm_sub_le_norm_sub_add_norm_sub (S p) (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂)
  have hTri := norm_sub_le_norm_sub_add_norm_sub z (S p) (stieltjesSpectralPoint u₂ v₂)
  have hSep : r₁ / 2 ≤ ‖z - S p‖ := by linarith only [hTri, hCore₂, hCore, hp, hNear', hZ, hRatio₁, hr₂]
  exact hSep.trans (norm_sub_le_norm_conjugateIf_sub hz (hUpper p).le f g)

/-- Helper: integrating a product majorant `(C / r) * ‖G p.2‖` over `I ×ˢ U` where `I ⊆ Icc (-r) r`. -/
private theorem bounded_core_pair_majorant_integrable_integral_norm_le
    {I : Set ℝ} {U : Set (ℝ × ℝ)} {r C B : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (_hIM : MeasurableSet I) (hSub : I ⊆ Icc (-r) r)
    (G : ℝ × ℝ → ℂ) (hGI : IntegrableOn G U (volume.prod volume))
    (hGB : (∫ p in U, ‖G p‖ ∂volume.prod volume) ≤ B)
    (F : ℝ × (ℝ × ℝ) → ℂ)
    (hFM : AEStronglyMeasurable F (volume.prod (volume.prod volume) |>.restrict (I ×ˢ U)))
    (hDom : ∀ᵐ p ∂(volume.prod (volume.prod volume) |>.restrict (I ×ˢ U)),
      ‖F p‖ ≤ (C / r) * ‖G p.2‖) :
    IntegrableOn F (I ×ˢ U) (volume.prod (volume.prod volume)) ∧
      (∫ p in I ×ˢ U, ‖F p‖ ∂volume.prod (volume.prod volume)) ≤ 2 * C * B := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := ((volume : Measure ℝ).prod volume).restrict U
  have hProd : (volume.prod (volume.prod volume)).restrict (I ×ˢ U) = μ.prod ν := by
    dsimp only [μ, ν]; rw [Measure.prod_restrict]
  have hB0 : 0 ≤ B := (integral_nonneg fun _ => norm_nonneg _).trans hGB
  have hFin : μ univ ≤ ENNReal.ofReal (2 * r) := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    calc
      volume I ≤ volume (Icc (-r) r) := measure_mono hSub
      _ = ENNReal.ofReal (r - (-r)) := Real.volume_Icc
      _ = ENNReal.ofReal (2 * r) := by ring_nf
  have hFinite : IsFiniteMeasure μ := ⟨hFin.trans_lt ENNReal.ofReal_lt_top⟩
  have hReal : μ.real univ ≤ 2 * r := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hFin
  let H : ℝ × (ℝ × ℝ) → ℝ := fun p => (C / r) * ‖G p.2‖
  have hGInt : Integrable (fun q => (C / r) * ‖G q‖) ν := hGI.norm.const_mul (C / r)
  have hHI : Integrable H (μ.prod ν) := by
    have hConst : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
    simpa only [H, one_mul] using hConst.mul_prod hGInt
  have hFM' : AEStronglyMeasurable F (μ.prod ν) := by rwa [← hProd]
  have hDom' : ∀ᵐ p ∂μ.prod ν, ‖F p‖ ≤ H p := by rwa [← hProd]
  have hFI : Integrable F (μ.prod ν) := hHI.mono' hFM' hDom'
  refine ⟨by rwa [IntegrableOn, hProd], ?_⟩
  rw [hProd]
  have hMono := integral_mono_ae hFI.norm hHI hDom'
  have hHVal : (∫ p, H p ∂μ.prod ν) = μ.real univ * ((C / r) * (∫ q, ‖G q‖ ∂ν)) := by
    have hProdInt := integral_prod_mul (μ := μ) (ν := ν) (f := fun _ : ℝ => (1 : ℝ))
      (g := fun q => (C / r) * ‖G q‖)
    simp only [one_mul, integral_const, smul_eq_mul, mul_one, integral_const_mul] at hProdInt
    rw [← integral_const_mul] at hProdInt
    simpa only [H] using hProdInt
  rw [hHVal] at hMono
  have hG0 : 0 ≤ (C / r) * (∫ q, ‖G q‖ ∂ν) :=
    mul_nonneg (div_nonneg hC hr.le) (integral_nonneg fun _ => norm_nonneg _)
  calc
    (∫ p, ‖F p‖ ∂μ.prod ν) ≤ μ.real univ * ((C / r) * (∫ q, ‖G q‖ ∂ν)) := hMono
    _ ≤ (2 * r) * ((C / r) * B) :=
      mul_le_mul hReal (mul_le_mul_of_nonneg_left hGB (div_nonneg hC hr.le)) hG0 (by positivity)
    _ = 2 * C * B := by field_simp [hr.ne']

/-- Exponential Type-I bound for ANY bounded measurable mask `‖τ‖ ≤ 1`, in phase far coordinate. -/
theorem DysonDescentGraphPhaseData.exponential_arbitrary_mask_far_phase_graph_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ s, 0 < (S s).im)
    (hPhase : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s^2 / 2 : ℝ) : ℂ))
    (Z : C(Ioi (0 : ℝ), ℂ)) (hZUpper : ∀ q, 0 < (Z q).im)
    (hZPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (q.val : ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (τ : ℝ → ℂ) (hτM : Measurable τ) (hτB : ∀ s, ‖τ s‖ ≤ 1) (f g : Bool) :
    let r := dysonResidueRadialCutoff x u₁ v₁ P
    let Q := 100 * (P^2)⁻¹
    let F := dysonExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) S Z (stieltjesSpectralPoint u₂ v₂) τ f g
    IntegrableOn F (Icc (-r) r ×ˢ Ioi Q) (volume.prod volume) ∧
      (∫ p in Icc (-r) r ×ˢ Ioi Q, ‖F p‖ ∂volume.prod volume) ≤
        (10^33 : ℝ) * (Real.log P)^4 := by
  intro r Q F
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let I_tiny := Icc (-(r / 60)) (r / 60)
  let I_out := Icc (-r) r \ I_tiny
  let α := (volume : Measure ℝ).restrict (Icc (-r) r)
  let β := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let γ := (volume : Measure ℝ).restrict (Ioi Q)
  let K := fun (l e : Bool) (p : ℝ × (ℝ × ℝ)) => τ p.1 *
    dysonExponentialCoreFarPhaseKernel x t a b S (D.sheet l) Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g p
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hPow34 : (Real.log P)^3 ≤ (Real.log P)^4 := by
    have hh := mul_le_mul_of_nonneg_left hLog (pow_nonneg hLog0 3)
    simpa only [mul_one, ← pow_succ] using hh
  obtain ⟨hr, hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < r at hr
  change κ * r^2 / 2 = (P^2)⁻¹ at hScale
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hKM (l e : Bool) : Measurable (K l e) :=
    (hτM.comp measurable_fst).mul (measurable_dysonExponentialCoreFarPhaseKernel x t a b S hDiff.continuous
      (D.sheet l) Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g)
  -- Setup Morse frame for the local-descent tiny-core piece
  obtain ⟨G, hG, hSrc, hTarget, -, -⟩ := exists_dysonSaddleMorse_inverse x ht hv₁ hMass₁
  obtain ⟨d, -, hd, -, hDirection, -, -, -, -⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u₁ v₁) (dysonSaddleHessian_re_pos x u₁ hv₁)
  have hSmall : 10 * r ≤ v₁ / 6400 := by
    have hNormHalf : ‖dysonSaddleHessian x u₁ v₁ * d^2 / 2‖ = κ / 2 := by
      simp only [norm_div, norm_mul, norm_pow, hd, one_pow, mul_one, Complex.norm_ofNat, κ]
    have hInv10 : ((P / 10)^2)⁻¹ = 100 * (P^2)⁻¹ := by field_simp [hP0.ne']; ring
    have hScale10 : ‖dysonSaddleHessian x u₁ v₁ * d^2 / 2‖ * (10 * r)^2 = ((P / 10)^2)⁻¹ := by
      rw [hNormHalf, hInv10]; nlinarith only [hScale]
    have hS10 := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₁ k₁
      (show 100000 ≤ P / 10 by linarith only [hP]) (by rw [hd]; norm_num)
      (hBand₁.trans (by norm_num : (1/4 : ℝ) ≤ 1/2)) hScale10
    linarith only [hS10, hv₁]
  -- Tiny-core bound on I_tiny × (Ioi 0 × Ioi Q)
  have hTiny (l e : Bool) :
      IntegrableOn (K l e) (I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) (volume.prod (volume.prod volume)) ∧
      (∫ p in I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q), ‖K l e p‖ ∂volume.prod (volume.prod volume)) ≤
        (3 * 10^23 : ℝ) * (Real.log P)^4 := by
    let αT := (volume : Measure ℝ).restrict I_tiny
    let βL := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) Q)
    let βF := (volume : Measure ℝ).restrict (Ioi Q)
    have hSplit : αT.prod (β.prod γ) = αT.prod (βL.prod γ) + αT.prod (βF.prod γ) := by
      dsimp only [β, βL, βF]
      rw [positivePhaseMeasure_eq_local_add_far hQ.le, Measure.add_prod, Measure.prod_add]
    -- Local descent (0, Q)
    have hLoc : Integrable (K l e) (αT.prod (βL.prod γ)) ∧
        (∫ p, ‖K l e p‖ ∂αT.prod (βL.prod γ)) ≤ (2 * 10^23 : ℝ) * (Real.log P)^3 := by
      let τ₃ : ThreeParameterPoint → ℂ := fun p => τ p.2.1
      have hBase := dyson_local_phase_tiny_native_far_exponential_integrable_integral_le x ht hv₁ hv₂
        hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
        G hG hSrc hTarget d hd hr hκ hDirection hScale hSmall
        (D.sheet l) (D.sheet_upper l) (D.sheet_phase l) S hDiff hUpper hPhase
        Z hZUpper hZPhase τ₃ (hτM.comp measurable_snd.fst) (fun p => hτB p.2.1) e g f
      have hSubI : I_tiny ⊆ Icc (-(r / 30)) (r / 30) ∩ {s : ℝ | κ * s^2 / 2 ≤ (P^2)⁻¹ / 1000} := by
        intro s hs
        refine ⟨⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩, ?_⟩
        have hSq : s^2 ≤ (r / 60)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) 2
        have hMul : κ * s^2 / 2 ≤ κ * (r / 60)^2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ.le) (by norm_num)
        have h3600 : κ * (r / 60)^2 / 2 = (κ * r^2 / 2) / 3600 := by ring
        change κ * s^2 / 2 ≤ (P^2)⁻¹ / 1000
        linarith only [hMul, h3600, hScale, hε]
      let IC := Icc (-(r / 30)) (r / 30) ∩ {s : ℝ | κ * s^2 / 2 ≤ (P^2)⁻¹ / 1000}
      let FL := dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ (D.sheet l) S Z τ₃ e g f
      have hSub : Ioo (0 : ℝ) Q ×ˢ (I_tiny ×ˢ Ioi Q) ⊆ Ioo (0 : ℝ) Q ×ˢ (IC ×ˢ Ioi Q) :=
        Set.prod_mono Subset.rfl (Set.prod_mono hSubI Subset.rfl)
      have hBaseI : IntegrableOn FL (Ioo (0 : ℝ) Q ×ˢ (IC ×ˢ Ioi Q)) threeParameterVolume := by
        simpa only [FL, IC, Q, IntegrableOn, threeParameterVolume, dysonLocalPhaseTinyNativeFarQEMeasure,
          Measure.prod_restrict] using hBase.1
      have hBaseB : (∫ p in Ioo (0 : ℝ) Q ×ˢ (IC ×ˢ Ioi Q), ‖FL p‖ ∂threeParameterVolume) ≤
          (2 * 10^23 : ℝ) * (Real.log P)^3 := by
        have h' : (∫ p in Ioo (0 : ℝ) Q ×ˢ (IC ×ˢ Ioi Q), ‖FL p‖ ∂threeParameterVolume) ≤
            200000000000000000000000 * (Real.log P)^3 := by
          simpa only [FL, IC, Q, threeParameterVolume, dysonLocalPhaseTinyNativeFarQEMeasure,
            Measure.prod_restrict] using hBase.2
        convert h' using 1; norm_num
      have hSmallI : Integrable FL (βL.prod (αT.prod γ)) := by
        simpa only [βL, αT, γ, IntegrableOn, threeParameterVolume, Measure.prod_restrict] using
          hBaseI.mono_set hSub
      have hSmallB : (∫ p, ‖FL p‖ ∂βL.prod (αT.prod γ)) ≤ (2 * 10^23 : ℝ) * (Real.log P)^3 := by
        have hM := setIntegral_mono_set hBaseI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)
        simpa only [βL, αT, γ, threeParameterVolume, Measure.prod_restrict] using hM.trans hBaseB
      have hMP := measurePreserving_swapFirstTwoRealCoordinates αT βL γ
      have hCompI := hMP.integrable_comp_of_integrable hSmallI
      have hCompB : (∫ p, ‖FL (swapFirstTwoRealCoordinates p)‖ ∂αT.prod (βL.prod γ)) ≤
          (2 * 10^23 : ℝ) * (Real.log P)^3 :=
        (hMP.integral_comp' (fun p => ‖FL p‖)).le.trans hSmallB
      have hNormEq (p : ThreeParameterPoint) : ‖K l e p‖ = ‖FL (swapFirstTwoRealCoordinates p)‖ := by
        rcases p with ⟨s, q, r'⟩
        have hSwap : swapFirstTwoRealCoordinates (s, (q, r')) = (q, (s, r')) := rfl
        rw [hSwap]
        have hNeg (z : ℂ) : dysonConjugateIf e (-z) = -dysonConjugateIf e z := by
          cases e <;> simp [dysonConjugateIf]
        dsimp only [K, FL, τ₃, dysonExponentialCoreFarPhaseKernel, dysonLocalPhaseTinyNativeFarExponentialKernel, a, b]
        simp only [hNeg, norm_mul, norm_div, norm_neg]
        ring
      have hKI : Integrable (K l e) (αT.prod (βL.prod γ)) :=
        hCompI.norm.mono' (hKM l e).aestronglyMeasurable (ae_of_all _ fun p => (hNormEq p).le)
      exact ⟨hKI, (integral_mono hKI.norm hCompI.norm (fun p => (hNormEq p).le)).trans hCompB⟩
    -- Far descent (Q, ∞)
    have hFar : Integrable (K l e) (αT.prod (βF.prod γ)) ∧
        (∫ p, ‖K l e p‖ ∂αT.prod (βF.prod γ)) ≤ (36 * 10^18 : ℝ) * (Real.log P)^4 := by
      let U := dysonExponentialCoreFarPhaseKernel x t a b S (D.sheet l) Z
        (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g
      have h := D.exponential_core_far_phase_integrable_bound (hv₂ := hv₂) (hMass₂ := hMass₂)
        k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hCenters
        S hDiff hDeriv hUpper hPhase Z hZUpper hZPhase hZEndpoint l e f g
      have hSub : I_tiny ×ˢ (Ioi Q ×ˢ Ioi Q) ⊆ Icc (-(r / 30)) (r / 30) ×ˢ (Ioi Q ×ˢ Ioi Q) :=
        Set.prod_mono (fun s hs => ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩) Subset.rfl
      have hUI : Integrable U (αT.prod (βF.prod γ)) := by
        simpa only [U, a, b, αT, βF, γ, Q, IntegrableOn, Measure.prod_restrict] using h.1.mono_set hSub
      have hUB : (∫ p, ‖U p‖ ∂αT.prod (βF.prod γ)) ≤ (36 * 10^18 : ℝ) * (Real.log P)^4 := by
        have hM := setIntegral_mono_set h.1.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)
        simpa only [U, a, b, αT, βF, γ, Q, Measure.prod_restrict] using hM.trans h.2
      have hDom (p : ℝ × (ℝ × ℝ)) : ‖K l e p‖ ≤ ‖U p‖ := by
        change ‖τ p.1 * U p‖ ≤ ‖U p‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hτB p.1)
      have hKI : Integrable (K l e) (αT.prod (βF.prod γ)) :=
        hUI.norm.mono' (hKM l e).aestronglyMeasurable (ae_of_all _ hDom)
      exact ⟨hKI, (integral_mono hKI.norm hUI.norm hDom).trans hUB⟩
    have hProdEq : (volume.prod (volume.prod volume)).restrict (I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) =
        αT.prod (β.prod γ) := by
      dsimp only [αT, β, γ]; rw [Measure.prod_restrict, Measure.prod_restrict]
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, hProdEq, hSplit]
      exact integrable_add_measure.mpr ⟨hLoc.1, hFar.1⟩
    · rw [hProdEq, hSplit, integral_add_measure hLoc.1.norm hFar.1.norm]
      have hL4 : (∫ p, ‖K l e p‖ ∂αT.prod (βL.prod γ)) ≤ (2 * 10^23 : ℝ) * (Real.log P)^4 :=
        hLoc.2.trans (mul_le_mul_of_nonneg_left hPow34 (by norm_num))
      nlinarith only [hL4, hFar.2, pow_nonneg hLog0 4]
  -- Outer-core bound on I_out × (Ioi 0 × Ioi Q)
  have hOuter (l e : Bool) :
      IntegrableOn (K l e) (I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) (volume.prod (volume.prod volume)) ∧
      (∫ p in I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q), ‖K l e p‖ ∂volume.prod (volume.prod volume)) ≤
        (2 * 10^32 : ℝ) * (Real.log P)^4 := by
    let Gpair := dysonColoredGaussianPairPhaseKernel x t a b b (D.sheet l) Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f
    have hBare := dyson_colored_gaussian_pair_whole_descent_far_ascent_integrable_of_source x ht hv₁ hv₂
      hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
      (D.sheet l) Z (D.sheet_upper l) hZUpper (D.sheet_phase l) hZPhase (D.sheet_endpoint l) hZEndpoint
      b (Or.inr rfl) e f
    have hSubU : Ioi (0 : ℝ) ×ˢ Ioi Q ⊆ Ioi (0 : ℝ) ×ˢ Ioi ((P^2)⁻¹) :=
      Set.prod_mono Subset.rfl (fun _ hq => by change (P^2)⁻¹ < _; change 100 * (P^2)⁻¹ < _ at hq; linarith only [hq, hε])
    have hGI : IntegrableOn Gpair (Ioi (0 : ℝ) ×ˢ Ioi Q) (volume.prod volume) := hBare.1.mono_set hSubU
    have hGB : (∫ p in Ioi (0 : ℝ) ×ˢ Ioi Q, ‖Gpair p‖ ∂volume.prod volume) ≤ (2 * 10^25 : ℝ) * (Real.log P)^4 :=
      (setIntegral_mono_set hBare.1.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSubU hmem)).trans hBare.2
    have hOutMeas : MeasurableSet I_out := measurableSet_Icc.diff measurableSet_Icc
    have hDom : ∀ᵐ p ∂(volume.prod (volume.prod volume)).restrict (I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)),
        ‖K l e p‖ ≤ ((3000000 : ℝ) / r) * ‖Gpair p.2‖ := by
      filter_upwards [ae_restrict_mem (hOutMeas.prod (measurableSet_Ioi.prod measurableSet_Ioi))] with p hp
      have hpAbs : |p.1| ≤ r := abs_le.mpr hp.1.1
      have hpLo : r / 60 ≤ |p.1| := by
        by_contra hLt
        push_neg at hLt
        exact hp.1.2 (abs_le.mp hLt.le)
      have hqPos : 0 < p.2.1 := hp.2.1
      have hrPos : 0 < p.2.2 := hQ.trans hp.2.2
      let q : Ioi (0 : ℝ) := ⟨p.2.1, hqPos⟩
      let r' : Ioi (0 : ℝ) := ⟨p.2.2, hrPos⟩
      have hZeroShift : |a - a| ≤ (10000 * P^10)⁻¹ := by rw [sub_self, abs_zero]; positivity
      have hZeroCenters : ‖stieltjesSpectralPoint u₁ v₁ - stieltjesSpectralPoint u₁ v₁‖ ≤ 8 * P * |a - a| := by
        simp only [sub_self, norm_zero, abs_zero, mul_zero, le_refl]
      have hWGap : r / 250000 ≤ ‖dysonConjugateIf e (D.sheet l q) - dysonConjugateIf g (S p.1)‖ :=
        D.outer_core_descent_sheet_separation (hv₁ := hv₁) (hMass₁ := hMass₁) k₁ k₁ hBand₁ hBand₁
          hP hN hT hInv hA hAP hX ha ha hZeroShift hZeroCenters S hUpper hPhase hpLo hpAbs l q e g
      have hZFar : 100 * (P^2)⁻¹ ≤ ‖finiteDysonPhase t b x (Z r') -
          finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)‖ := by
        rw [hZPhase, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrPos]
        exact hp.2.2.le
      have hZGap : r / 250000 ≤ ‖dysonConjugateIf f (Z r') - dysonConjugateIf g (S p.1)‖ := by
        have h := dyson_full_core_far_ascent_separation x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
          hP hInv hShift hCenters S hUpper hPhase hpAbs (hZUpper r').le hZFar f g
        linarith only [h, hr]
      have hpPhase : κ * p.1^2 / 2 ≤ (P^2)⁻¹ := by
        have hSq : p.1^2 ≤ r^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.1) hpAbs 2
        rw [← hScale]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ.le) (by norm_num)
      have hDerivS : ‖deriv S p.1‖ ≤ 2 :=
        norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP S hDiff hDeriv hUpper hPhase hpPhase
      have hNearCore := (norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv₁ hMass₁ k₁ hBand₁
        hP S hUpper hPhase hpPhase).2
      have hBall : S p.1 ∈ ball (stieltjesSpectralPoint u₁ v₁) (v₁ / 400) := by
        rw [mem_ball, dist_eq_norm]; linarith only [hNearCore, hv₁]
      have hCoreNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ rfl
        k₁ (hBand₁.trans (by norm_num)) hP1 hN hT hInv ha hBall).1
      have hTilt : ‖Complex.exp ((((a - b) / t : ℝ) : ℂ) *
          (dysonConjugateIf g (S p.1) - dysonConjugateIf e (D.sheet l q)))‖ ≤ 3 :=
        norm_exp_dyson_observation_core_tilt_le_three ht hP1 hInv hShift
          (by rw [re_dysonConjugateIf]; exact (Complex.abs_re_le_norm _).trans hCoreNorm)
          (by rw [re_dysonConjugateIf]; exact D.sheet_real_source_bound k₁ hBand₁ hP1 hN hT hInv hA hAP hX ha l q)
      have hThree := norm_dyson_exponential_three_pole_le_gaussian_pair x ht a b
        (by positivity : 0 < r / 250000) hWGap hZGap hTilt
        (dw := dysonConjugateIf e ((deriv (finiteDysonPhase t a x) (D.sheet l q))⁻¹))
        (dz := dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (Z r'))⁻¹))
        (dc := dysonConjugateIf g (deriv S p.1))
      dsimp only [K, Gpair, dysonExponentialCoreFarPhaseKernel, dysonColoredGaussianPairPhaseKernel]
      rw [positiveCurveExtension_of_pos (D.sheet l) _ hqPos, positiveCurveExtension_of_pos Z _ hrPos, norm_mul]
      have hG0 : 0 ≤ ‖dysonConjugateIf e ((deriv (finiteDysonPhase t a x) (D.sheet l q))⁻¹) *
          dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (Z r'))⁻¹) *
          (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e (D.sheet l q)) /
            gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f (Z r'))) /
            (dysonConjugateIf e (D.sheet l q) - dysonConjugateIf f (Z r'))^2‖ := norm_nonneg _
      have hScale' : 6 / (r / 250000) * ‖dysonConjugateIf g (deriv S p.1)‖ ≤ 3000000 / r := by
        rw [norm_dysonConjugateIf]
        have h1 := mul_le_mul_of_nonneg_left hDerivS (by positivity : 0 ≤ 6 / (r / 250000))
        exact h1.trans_eq (by ring)
      exact (mul_le_of_le_one_left (norm_nonneg _) (hτB p.1)).trans
        (hThree.trans (mul_le_mul_of_nonneg_right hScale' hG0))
    obtain ⟨hOI, hOB⟩ := bounded_core_pair_majorant_integrable_integral_norm_le hr (by norm_num : (0 : ℝ) ≤ 3000000)
      hOutMeas diff_subset Gpair hGI hGB (K l e) (hKM l e).aestronglyMeasurable hDom
    exact ⟨hOI, hOB.trans (by nlinarith only [pow_nonneg hLog0 4])⟩
  -- Combine I_tiny and I_out on Icc (-r) r × (Ioi 0 × Ioi Q)
  have hFull (l e : Bool) : Integrable (K l e) (α.prod (β.prod γ)) ∧
      (∫ p, ‖K l e p‖ ∂α.prod (β.prod γ)) ≤ (22 * 10^31 : ℝ) * (Real.log P)^4 := by
    have hUnion : I_tiny ∪ I_out = Icc (-r) r := by
      ext s
      simp only [mem_union, I_out, mem_diff, I_tiny]
      constructor
      · rintro (hs | hs)
        · exact ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩
        · exact hs.1
      · intro hs
        by_cases hT' : s ∈ Icc (-(r / 60)) (r / 60)
        · exact Or.inl hT'
        · exact Or.inr ⟨hs, hT'⟩
    have hDisj : Disjoint (I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) (I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) :=
      Disjoint.set_prod_left disjoint_sdiff_self_right _ _
    have hProdUnion : (I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) ∪ (I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) =
        Icc (-r) r ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q) := by
      rw [← Set.union_prod, hUnion]
    have hProdEq : α.prod (β.prod γ) =
        (volume.prod (volume.prod volume)).restrict (Icc (-r) r ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) := by
      dsimp only [α, β, γ]; rw [Measure.prod_restrict, Measure.prod_restrict]
    rw [hProdEq]
    refine ⟨?_, ?_⟩
    · rw [← hProdUnion]
      exact (hTiny l e).1.union (hOuter l e).1
    · change (∫ p in Icc (-r) r ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q), ‖K l e p‖ ∂volume.prod (volume.prod volume)) ≤ _
      rw [← hProdUnion, setIntegral_union hDisj
        ((measurableSet_Icc.diff measurableSet_Icc).prod (measurableSet_Ioi.prod measurableSet_Ioi))
        (hTiny l e).1.norm (hOuter l e).1.norm]
      nlinarith only [(hTiny l e).2, (hOuter l e).2, pow_nonneg hLog0 4]
  -- Transfer to D.graph
  have hAvoid := D.ae_native_core_far_graph_avoidance (r := r) hQ hObs S hDiff.continuous hUpper hPhase
    Z (stieltjesSpectralPoint u₂ v₂) (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) hZUpper hZPhase g f
  have hTransfer := D.exponential_core_far_graph_transfer_of_ae_avoidance S Z
    (stieltjesSpectralPoint u₂ v₂) τ (Icc (-r) r) Q ((22 * 10^31 : ℝ) * (Real.log P)^4) f g
    hAvoid (fun l e => (hFull l e).1) (fun l e => (hFull l e).2)
  have hFI : IntegrableOn F (Icc (-r) r ×ˢ Ioi Q) (volume.prod volume) := by
    simpa only [α, γ, IntegrableOn, Measure.prod_restrict] using hTransfer.1
  have hFB : (∫ p in Icc (-r) r ×ˢ Ioi Q, ‖F p‖ ∂volume.prod volume) ≤ (10^33 : ℝ) * (Real.log P)^4 := by
    have hB : (∫ p in Icc (-r) r ×ˢ Ioi Q, ‖F p‖ ∂volume.prod volume) ≤
        4 * ((22 * 10^31 : ℝ) * (Real.log P)^4) := by
      simpa only [α, γ, Measure.prod_restrict] using hTransfer.2.1
    nlinarith only [hB, pow_nonneg hLog0 4]
  exact ⟨hFI, hFB⟩

/-- Exponential Type-I bound on the native far radial arm `radialFarArm (10 * rb) left` for ANY
bounded measurable mask `‖τ‖ ≤ 1`. -/
theorem DysonDescentGraphPhaseData.native_exponential_arbitrary_mask_far_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s^2 / 2 : ℝ) : ℂ))
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (hZeroB : Sb 0 = stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s, 0 < (Sb s).im)
    (hPhaseB : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * s^2 / 2 : ℝ) : ℂ))
    (τ : ℝ → ℂ) (hτM : Measurable τ) (hτB : ∀ s, ‖τ s‖ ≤ 1) (f g left : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb τ f g
    IntegrableOn K (Icc (-ra) ra ×ˢ radialFarArm (10 * rb) left) (volume.prod volume) ∧
      (∫ p in Icc (-ra) ra ×ˢ radialFarArm (10 * rb) left, ‖K p‖ ∂volume.prod volume) ≤
        (10^33 : ℝ) * (Real.log P)^4 := by
  intro ra rb K
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let sb := stieltjesSpectralPoint u₂ v₂
  let κ := ‖dysonSaddleHessian x u₂ v₂‖
  let R := 10 * rb
  let Q := 100 * (P^2)⁻¹
  let Z := radialFarArmPhaseBranch Sb hDiffB.continuous κ left
  let H := fun s z => τ s * dysonConjugateIf g (deriv Sa s) *
    dysonExponentialGraphCrossKernel x t a b D.graph (dysonConjugateIf g (Sa s)) z
  have hZ := dyson_radialFarArmPhaseBranch_source_properties x hv₂ Sb hDiffB.continuous hZeroB hUpperB hPhaseB left
  have hP0 : 0 < P := by linarith only [hP]
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hrb, hScaleB⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < rb at hrb
  change κ * rb^2 / 2 = (P^2)⁻¹ at hScaleB
  have hR : 0 < R := by dsimp only [R]; positivity
  have hScale : κ * R^2 / 2 = Q := by dsimp only [R, Q]; nlinarith only [hScaleB]
  have hSource := D.exponential_arbitrary_mask_far_phase_graph_bound (hv₂ := hv₂) (hMass₂ := hMass₂)
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA Z hZ.1 hZ.2.1 hZ.2.2 τ hτM hτB f g
  have hPI : IntegrableOn (radialFarParameterPhaseKernel x t b Z sb H f)
      (Icc (-ra) ra ×ˢ Ioi Q) (volume.prod volume) := by
    rw [← exponentialCoreFarGraphKernel_eq_radialParameterPhase]
    exact hSource.1
  have hPB : (∫ p in Icc (-ra) ra ×ˢ Ioi Q, ‖radialFarParameterPhaseKernel x t b Z sb H f p‖ ∂volume.prod volume) ≤
      (10^33 : ℝ) * (Real.log P)^4 := by
    rw [← exponentialCoreFarGraphKernel_eq_radialParameterPhase]
    exact hSource.2
  have hTransfer := radial_far_parameter_product_phase_transfer x ht hκ hR hScale b
    (finiteDysonPhase t b x sb) Sb hDiffB hUpperB hPhaseB Z sb left
    (radialFarArmPhaseBranch_agrees Sb hDiffB.continuous hκ hR left sb)
    (Icc (-ra) ra) measurableSet_Icc H f hPI
  have hKernel : K = radialFarParameterNativeKernel Sb H f :=
    nativeExponentialCoreFarGraphKernel_eq_radialParameterNative x D.graph t a b Sa Sb τ f g
  rw [hKernel]
  exact ⟨hTransfer.1, hTransfer.2.le.trans hPB⟩

/-! ### Part 2: Rational Type-I kernel (`Rb(z_core, z_far)` and `Ra(z_core, z_far)`) -/

def dysonRationalCoreFarPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t b : ℝ)
    (Sa : ℝ → ℂ) (W Z : C(Ioi (0 : ℝ), ℂ)) (s₂ : ℂ) (e f g : Bool) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  let w := dysonConjugateIf e (positiveCurveExtension W s₂ p.2.1)
  let z := dysonConjugateIf f (positiveCurveExtension Z s₂ p.2.2)
  let c := dysonConjugateIf g (Sa p.1)
  let dw := dysonConjugateIf e ((deriv (finiteDysonPhase t b x) (positiveCurveExtension W s₂ p.2.1))⁻¹)
  let dz := dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s₂ p.2.2))⁻¹)
  let dc := dysonConjugateIf g (deriv Sa p.1)
  dc * dw * dz * (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w /
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z) / ((w - c) * (w - z) * (c - z))

theorem measurable_dysonRationalCoreFarPhaseKernel {n : ℕ}
    (x : Fin n → ℝ) (t b : ℝ) (Sa : ℝ → ℂ) (hSa : Continuous Sa)
    (W Z : C(Ioi (0 : ℝ), ℂ)) (s₂ : ℂ) (e f g : Bool) :
    Measurable (dysonRationalCoreFarPhaseKernel x t b Sa W Z s₂ e f g) := by
  have hW := (measurable_positiveComplexCurveExtension W s₂).comp
    (measurable_fst.comp measurable_snd : Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.1))
  have hZ := (measurable_positiveComplexCurveExtension Z s₂).comp
    (measurable_snd.comp measurable_snd : Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.2))
  have hCore := hSa.measurable.comp (measurable_fst : Measurable (fun p : ℝ × (ℝ × ℝ) => p.1))
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hDC := (measurable_deriv Sa).comp (measurable_fst : Measurable (fun p : ℝ × (ℝ × ℝ) => p.1))
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  have hg := (continuous_dysonConjugateIf g).measurable
  have hFb : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b) :=
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
  unfold dysonRationalCoreFarPhaseKernel
  have hw := he.comp hW
  have hz := hf.comp hZ
  have hc := hg.comp hCore
  have hdw := he.comp (hDb.comp hW).inv
  have hdz := hf.comp (hDb.comp hZ).inv
  have hdc := hg.comp hDC
  exact (((hdc.mul hdw).mul hdz).mul ((hFb.comp hw).div (hFb.comp hz))).div
    (((hw.sub hc).mul (hw.sub hz)).mul (hc.sub hz))

def dysonRationalCoreFarGraphKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t b : ℝ) (Sa : ℝ → ℂ) (Z : C(Ioi (0 : ℝ), ℂ)) (s₂ : ℂ)
    (τ : ℝ → ℂ) (f g : Bool) (p : ℝ × ℝ) : ℂ :=
  let z := positiveCurveExtension Z s₂ p.2
  τ p.1 * dysonConjugateIf g (deriv Sa p.1) *
    dysonConjugateIf f ((deriv (finiteDysonPhase t b x) z)⁻¹) *
      dysonRationalGraphCrossKernel x t b GB (dysonConjugateIf g (Sa p.1)) (dysonConjugateIf f z)

def dysonNativeRationalCoreFarGraphKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t b : ℝ) (Sa Sb : ℝ → ℂ) (τ : ℝ → ℂ) (f g : Bool) (p : ℝ × ℝ) : ℂ :=
  τ p.1 * dysonConjugateIf g (deriv Sa p.1) * dysonConjugateIf f (deriv Sb p.2) *
    dysonRationalGraphCrossKernel x t b GB (dysonConjugateIf g (Sa p.1)) (dysonConjugateIf f (Sb p.2))

theorem rational_core_far_graph_phase_factor {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u₂ v₂ : ℝ) (Sa : ℝ → ℂ) (W Z : C(Ioi (0 : ℝ), ℂ))
    (τ : ℝ → ℂ) (e f g : Bool) (s q r : ℝ) :
    τ s * dysonRationalCoreFarPhaseKernel x t (dysonGraphEdge t x u₂ v₂) Sa W Z
      (stieltjesSpectralPoint u₂ v₂) e f g (s, (q, r)) =
    -(τ s * dysonConjugateIf g (deriv Sa s) *
      dysonConjugateIf f ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)
        (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r))⁻¹) *
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂)
        (dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r)))⁻¹ /
      (dysonConjugateIf g (Sa s) - dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r))) *
      dysonSignedDescentTwoPolePhaseIntegrand x t u₂ v₂ W (Sa s)
        (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r) e g f q := by
  rw [dysonSignedDescentTwoPolePhaseIntegrand_eq]
  have hNeg (z : ℂ) : dysonConjugateIf e (-z) = -dysonConjugateIf e z := by
    cases e <;> simp [dysonConjugateIf]
  simp only [hNeg, dysonRationalCoreFarPhaseKernel, div_eq_mul_inv, mul_inv_rev]
  ring

theorem DysonDescentGraphPhaseData.rational_core_far_graph_transfer_of_ae_avoidance
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₂ v₂ : ℝ}
    {ht : 0 < t} {hv₂ : 0 < v₂} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (Sa : ℝ → ℂ) (Z : C(Ioi (0 : ℝ), ℂ)) (τ : ℝ → ℂ)
    (J : Set ℝ) (Q B : ℝ) (f g : Bool)
    (hAvoid : ∀ᵐ p ∂((volume : Measure ℝ).restrict J).prod ((volume : Measure ℝ).restrict (Ioi Q)),
      (DB.graph.path (dysonConjugateIf g (Sa p.1)).im).re ≠ (dysonConjugateIf g (Sa p.1)).re ∧
      (DB.graph.path (dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2)).re ∧
      dysonConjugateIf g (Sa p.1) ≠ dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2))
    (hI : ∀ l e : Bool, Integrable
      (fun p : ℝ × (ℝ × ℝ) => τ p.1 * dysonRationalCoreFarPhaseKernel x t
        (dysonGraphEdge t x u₂ v₂) Sa (DB.sheet l) Z (stieltjesSpectralPoint u₂ v₂) e f g p)
      (((volume : Measure ℝ).restrict J).prod
        (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi Q)))))
    (hB : ∀ l e : Bool, (∫ p, ‖τ p.1 * dysonRationalCoreFarPhaseKernel x t
        (dysonGraphEdge t x u₂ v₂) Sa (DB.sheet l) Z (stieltjesSpectralPoint u₂ v₂) e f g p‖
      ∂(((volume : Measure ℝ).restrict J).prod
        (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi Q))))) ≤ B) :
    let ν := ((volume : Measure ℝ).restrict J).prod ((volume : Measure ℝ).restrict (Ioi Q))
    let F := dysonRationalCoreFarGraphKernel x DB.graph t (dysonGraphEdge t x u₂ v₂) Sa Z
      (stieltjesSpectralPoint u₂ v₂) τ f g
    Integrable F ν ∧ (∫ p, ‖F p‖ ∂ν) ≤ 4 * B := by
  intro ν F
  let α := (volume : Measure ℝ).restrict J
  let β := (volume : Measure ℝ).restrict (Ioi 0)
  let γ := (volume : Measure ℝ).restrict (Ioi Q)
  let b := dysonGraphEdge t x u₂ v₂
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let K := fun (i : Bool × Bool) (p : ℝ × (ℝ × ℝ)) => τ p.2.1 *
    dysonRationalCoreFarPhaseKernel x t b Sa (DB.sheet i.1) Z s₂ i.2 f g (p.2.1, (p.1, p.2.2))
  let c := fun i : Bool × Bool => -dysonDescentPhaseSheetCoefficient i
  let C := fun p : ℝ × ℝ => τ p.1 * dysonConjugateIf g (deriv Sa p.1) *
    dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s₂ p.2))⁻¹) *
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
      (dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)))⁻¹ /
    (dysonConjugateIf g (Sa p.1) - dysonConjugateIf f (positiveCurveExtension Z s₂ p.2))
  have hMP := measurePreserving_swapFirstTwoRealCoordinates β α γ
  have hKi (i : Bool × Bool) : Integrable (K i) (β.prod ν) := hMP.integrable_comp_of_integrable (hI i.1 i.2)
  have hKiB (i : Bool × Bool) : (∫ p, ‖K i p‖ ∂β.prod ν) ≤ B :=
    (hMP.integral_comp' (fun p : ℝ × (ℝ × ℝ) =>
      ‖τ p.1 * dysonRationalCoreFarPhaseKernel x t b Sa (DB.sheet i.1) Z s₂ i.2 f g p‖)).le.trans (hB i.1 i.2)
  have hc (i : Bool × Bool) : ‖c i‖ = 1 := (norm_neg _).trans (dysonDescentPhaseSheetCoefficient_norm i)
  have hFactor (i : Bool × Bool) (q : ℝ) (p : ℝ × ℝ) : K i (q, p) =
      -(C p) * dysonSignedDescentTwoPolePhaseIntegrand x t u₂ v₂ (DB.sheet i.1)
        (Sa p.1) (positiveCurveExtension Z s₂ p.2) i.2 g f q :=
    rational_core_far_graph_phase_factor x t u₂ v₂ Sa (DB.sheet i.1) Z τ i.2 f g p.1 q p.2
  have hEq : F =ᵐ[ν] (fun p => ∑ i : Bool × Bool, c i * (∫ q, K i (q, p) ∂β)) := by
    filter_upwards [hAvoid] with p hp
    have hExp := DB.twoPole_phase_expansion (Sa p.1) (positiveCurveExtension Z s₂ p.2) g f hp.1 hp.2.1 hp.2.2
    change gaussianTwoPoleGraphIntegral DB.graph (dysonStartingPolynomial x) t b
      (dysonConjugateIf g (Sa p.1)) (dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)) = _ at hExp
    have hOuter : F p = C p * gaussianTwoPoleGraphIntegral DB.graph (dysonStartingPolynomial x) t b
        (dysonConjugateIf g (Sa p.1)) (dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)) := by
      dsimp only [F, C, dysonRationalCoreFarGraphKernel, dysonRationalGraphCrossKernel]
      simp only [div_eq_mul_inv]
      ring
    rw [hOuter, hExp]
    dsimp only [dysonExpandedDescentTwoPolePhaseIntegral]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [hFactor]
    dsimp only [c, β, DysonDescentGraphPhaseData.sheet]
    rw [integral_const_mul, integral_const_mul]
    ring
  obtain ⟨hSumI, hSumB⟩ := finite_inner_phase_integrable_integral_norm_le β ν K c hc hKi
  refine ⟨hSumI.congr hEq.symm, ?_⟩
  calc
    _ = ∫ p, ‖∑ i : Bool × Bool, c i * (∫ q, K i (q, p) ∂β)‖ ∂ν :=
      integral_congr_ae (hEq.mono fun _ h => congrArg norm h)
    _ ≤ ∑ i : Bool × Bool, ∫ p, ‖K i p‖ ∂β.prod ν := hSumB
    _ ≤ ∑ _i : Bool × Bool, B := Finset.sum_le_sum (fun i _ => hKiB i)
    _ = 4 * B := by simp

/-- AE graph avoidance of `Sa` against the foreign descent graph `DB.graph`. -/
theorem DysonDescentGraphPhaseData.ae_radial_other_graph_avoidance
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hObs : dysonGraphEdge t x u₂ v₂ ≠ dysonGraphEdge t x u₁ v₁)
    (Sa : ℝ → ℂ) (_hDiffA : Differentiable ℝ Sa) (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s^2 / 2 : ℝ) : ℂ)) (g : Bool) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      (DB.graph.path (dysonConjugateIf g (Sa s)).im).re ≠ (dysonConjugateIf g (Sa s)).re := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  -- On either arm s > 0 or s < 0, Sa s = Z_arm (κ s^2 / 2) where Z_arm avoids DB.graph ae.
  -- Even simpler: check directly via `ae_mixed_positive_phase_graph_avoidance` + quadratic preimage!
  -- Actually, direct proof: if `DB.graph.path (Sa s).im = Sa s`, then `(Φ_b(Sa s)).im = (Φ_b(s₂)).im`
  -- while `(Φ_a(Sa s)).im = (Φ_a(s₁)).im`, so `((b-a)/t) * (Sa s).im = const`, hence `(Sa s).im` is fixed,
  -- hence `Sa s = DB.graph.path y₀` is a UNIQUE point! Since `Sa` is injective on `(0, ∞)` and `(-∞, 0)`,
  -- there are at most 3 colliding parameters `s`!
  let y₀ : ℝ := ((finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im -
      (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im) * t / (a - b)
  let z₀ : ℂ := DB.graph.path y₀
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hObs.symm
  have hSub : {s : ℝ | (DB.graph.path (dysonConjugateIf g (Sa s)).im).re = (dysonConjugateIf g (Sa s)).re} ⊆
      {s : ℝ | Sa s = z₀} := by
    intro s hs
    have hRe : (DB.graph.path (Sa s).im).re = (Sa s).re := by
      simpa only [DB.graph_re_conjugateIf, re_dysonConjugateIf, Set.mem_setOf_eq] using hs
    have hPt : DB.graph.path (Sa s).im = Sa s := Complex.ext hRe (DB.graph.im_path _)
    have hImB : (finiteDysonPhase t b x (Sa s)).im =
        (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im := by
      rw [← hPt]; exact (DB.phase (Sa s).im (hUpperA s)).1
    have hImA : (finiteDysonPhase t a x (Sa s)).im =
        (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im := by
      dsimp only [a]; rw [hPhaseA s]; simp only [Complex.add_im, Complex.ofReal_im, add_zero]
    have hDiffIm := congrArg Complex.im (finiteDysonPhase_observation_sub x ht b a (Sa s))
    simp only [Complex.sub_im, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.ofReal_sub, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      zero_div, zero_mul, sub_zero, add_zero] at hDiffIm
    have hEqIm : (Sa s).im = y₀ := by
      dsimp only [y₀]
      rw [hImB, hImA] at hDiffIm
      have hMul : ((a - b) / t) * (Sa s).im =
          (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im -
            (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im := by
        linarith only [hDiffIm]
      field_simp [hab, ht.ne'] at hMul ⊢
      linarith only [hMul]
    change Sa s = DB.graph.path y₀
    rw [← hEqIm, hPt]
  have hFiber : {s : ℝ | Sa s = z₀}.Countable := by
    have hSplit : {s : ℝ | Sa s = z₀} ⊆ ({0} : Set ℝ) ∪ ({s : ℝ | 0 < s ∧ Sa s = z₀} ∪ {s : ℝ | s < 0 ∧ Sa s = z₀}) := by
      intro s hs
      rcases lt_trichotomy s 0 with hNeg | rfl | hPos
      · exact Or.inr (Or.inr ⟨hNeg, hs⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hPos, hs⟩)
    refine Set.Countable.mono hSplit ((Set.countable_singleton 0).union (Set.Countable.union ?_ ?_))
    · apply Set.Subsingleton.countable
      intro s₁ hs₁ s₂ hs₂
      have hP := congrArg (fun z => (finiteDysonPhase t a x z).re) (hs₁.2.trans hs₂.2.symm)
      dsimp only [a] at hP
      rw [hPhaseA s₁, hPhaseA s₂] at hP
      simp only [Complex.add_re, Complex.ofReal_re] at hP
      have hSq : s₁^2 = s₂^2 := by
        have h1 : κ * s₁^2 = κ * s₂^2 := by linarith only [hP]
        exact mul_left_cancel₀ hκ.ne' h1
      nlinarith only [hSq, hs₁.1, hs₂.1]
    · apply Set.Subsingleton.countable
      intro s₁ hs₁ s₂ hs₂
      have hP := congrArg (fun z => (finiteDysonPhase t a x z).re) (hs₁.2.trans hs₂.2.symm)
      dsimp only [a] at hP
      rw [hPhaseA s₁, hPhaseA s₂] at hP
      simp only [Complex.add_re, Complex.ofReal_re] at hP
      have hSq : s₁^2 = s₂^2 := by
        have h1 : κ * s₁^2 = κ * s₂^2 := by linarith only [hP]
        exact mul_left_cancel₀ hκ.ne' h1
      nlinarith only [hSq, hs₁.1, hs₂.1]
  have hNull : volume {s : ℝ | (DB.graph.path (dysonConjugateIf g (Sa s)).im).re = (dysonConjugateIf g (Sa s)).re} = 0 :=
    measure_mono_null hSub (hFiber.measure_zero volume)
  exact ae_iff.mpr (by simpa only [not_ne_iff] using hNull)

/-- Two-chart local-descent × tiny-ascent × far-ascent rational three-pole integral bound
in Morse coordinates, mirroring `dyson_local_tiny_far_exponential_integrable_integral_le`. -/
private theorem dyson_local_tiny_far_rational_morse_bound
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P rb κ₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P^10)⁻¹)
    (G₂ G₁ : OpenPartialHomeomorph ℂ ℂ)
    (hG₂ : (G₂ : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u₂ v₂)
    (hG₁ : (G₁ : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc₂ : G₂.source = ball (stieltjesSpectralPoint u₂ v₂) (v₂ / 400))
    (hSrc₁ : G₁.source = ball (stieltjesSpectralPoint u₁ v₁) (v₁ / 400))
    (hTarget₂ : closedBall 0 (v₂ / 1600) ⊆ G₂.target)
    (hTarget₁ : closedBall 0 (v₁ / 1600) ⊆ G₁.target)
    (d e₁ : ℂ) (hd : ‖d‖ = 1) (hNear : ‖e₁ - d‖ ≤ (1/7 : ℝ)) (he₁ : ‖e₁‖ ≤ (8/7 : ℝ))
    (hrb : 0 < rb) (hκ₂ : 0 < κ₂)
    (hD₂ : dysonSaddleHessian x u₂ v₂ * d^2 = -(κ₂ : ℂ))
    (hD₁ : dysonSaddleHessian x u₁ v₁ * e₁^2 = -(κ₂ : ℂ))
    (hScale₂ : κ₂ * rb^2 / 2 = (P^2)⁻¹)
    (hSmall₂ : 10 * rb ≤ v₂ / 6400) (hSmall₁ : 10 * rb ≤ v₁ / 6400)
    (hCenters : ‖stieltjesSpectralPoint u₁ v₁ - stieltjesSpectralPoint u₂ v₂‖ ≤ rb / 100)
    (hR₁Cmp : dysonResidueRadialCutoff x u₁ v₁ P ≤ (4/3 : ℝ) * rb)
    (hR₂Cmp : rb ≤ (4/3 : ℝ) * dysonResidueRadialCutoff x u₁ v₁ P)
    (Z : C(Ioi (0 : ℝ), ℂ)) (hZU : ∀ q, 0 < (Z q).im)
    (hZP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (q.val : ℂ))
    (τ : ((ℝ × ℝ) × ℝ) → ℂ)
    (hτ : AEStronglyMeasurable τ
      ((((volume : Measure ℝ).restrict (Icc (-(10 * rb)) (10 * rb))).prod
        (volume.restrict (Icc (-(rb / 50)) (rb / 50)))).prod (volume.restrict (Ioi (100 * (P^2)⁻¹)))))
    (hτB : ∀ᵐ p ∂((((volume : Measure ℝ).restrict (Icc (-(10 * rb)) (10 * rb))).prod
        (volume.restrict (Icc (-(rb / 50)) (rb / 50)))).prod (volume.restrict (Ioi (100 * (P^2)⁻¹)))), ‖τ p‖ ≤ 1)
    (e f g : Bool) :
    let b := dysonGraphEdge t x u₂ v₂
    let W := dysonMorseRay G₂ d
    let C := dysonMorseRay G₁ (I * e₁)
    let Z₀ := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
    let V := fun q => (deriv (finiteDysonPhase t b x) (Z₀ q))⁻¹
    let F := fun p : (ℝ × ℝ) × ℝ =>
      let w := dysonConjugateIf e (W p.1.1)
      let c := dysonConjugateIf g (C p.1.2)
      let z := dysonConjugateIf f (Z₀ p.2)
      τ p * (dysonConjugateIf e (deriv W p.1.1) * dysonConjugateIf g (deriv C p.1.2) * dysonConjugateIf f (V p.2) *
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w /
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z) / ((w - c) * (w - z) * (c - z)))
    let μ := (((volume : Measure ℝ).restrict (Icc (-(10 * rb)) (10 * rb))).prod
      (volume.restrict (Icc (-(rb / 50)) (rb / 50)))).prod (volume.restrict (Ioi (100 * (P^2)⁻¹)))
    Integrable F μ ∧ (∫ p, ‖F p‖ ∂μ) ≤ (10^24 : ℝ) * (Real.log P)^3 := by
  intro b W C Z₀ V F μAll
  let J := Icc (-(10 * rb)) (10 * rb)
  let IC := Icc (-(rb / 50)) (rb / 50)
  let Q := 100 * (P^2)⁻¹
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict IC
  let ρ := (volume : Measure ℝ).restrict (Ioi Q)
  let EW := J.piecewise W (fun _ => (0 : ℂ))
  let EC := J.piecewise C (fun _ => (0 : ℂ))
  let K := fun p : ℝ × ℝ => 9 * curvedPoleBoxKernel EW EC p
  let FA := fun p : ℝ × ℝ => Real.exp (-p.2 / 2) * ‖V p.2‖ /
    ‖dysonConjugateIf e (EW p.1) - dysonConjugateIf f (Z₀ p.2)‖^2
  let FC := fun p : ℝ × ℝ => Real.exp (-p.2 / 2) * ‖V p.2‖ /
    ‖dysonConjugateIf g (EC p.1) - dysonConjugateIf f (Z₀ p.2)‖^2
  let M := (4 * 10^15 : ℝ) * (Real.log P)^3 / rb
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hdL : (6/7 : ℝ) ≤ ‖d‖ := by rw [hd]; norm_num
  have hdU : ‖d‖ ≤ (8/7 : ℝ) := by rw [hd]; norm_num
  have he₁L : (6/7 : ℝ) ≤ ‖e₁‖ := norm_direction_lower_of_near_unit hd hNear
  have hIe₁U : ‖I * e₁‖ ≤ (8/7 : ℝ) := by simpa only [norm_mul, norm_I, one_mul] using he₁
  have hTiny {s : ℝ} (hs : s ∈ IC) : s ∈ J :=
    ⟨by linarith only [hs.1, hrb], by linarith only [hs.2, hrb]⟩
  have hWC : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hdU hSmall₂
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hCC : ContinuousOn C J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hIe₁U hSmall₁
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hEWM : Measurable EW := hWC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hECM : Measurable EC := hCC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hZM : Measurable Z₀ := measurable_positiveComplexCurveExtension Z _
  have hVM : Measurable V := ((measurable_deriv _).comp hZM).inv
  have hKM : Measurable K := by unfold K curvedPoleBoxKernel; fun_prop
  have hAM : Measurable FA := by cases e <;> cases f <;> simp only [FA, dysonConjugateIf, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hCM : Measurable FC := by cases g <;> cases f <;> simp only [FC, dysonConjugateIf, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hZU₀ (q : ℝ) (hq : q ∈ Ioi Q) : 0 < (Z₀ q).im := by
    rw [show Z₀ q = Z ⟨q, hQ.trans hq⟩ from positiveCurveExtension_of_pos Z _ (hQ.trans hq)]
    exact hZU _
  have hZI : InjOn Z₀ (Ioi Q) := injOn_positiveCurveExtension_of_unit_phase
    (finiteDysonPhase t b x) Z (stieltjesSpectralPoint u₂ v₂)
    (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) hZP hQ.le
  -- 1. Two-chart local Cauchy pole box mass on J × IC
  obtain ⟨hBoxI, hBoxB⟩ := (dysonMorse_local_unsquared_poles_integrable_integral_le x ht hv₂ hv₁ hMass₂ hMass₁
    G₂ G₁ hG₂ hG₁ hSrc₂ hSrc₁ hTarget₂ hTarget₁ hd hNear he₁ (by positivity : 0 < 10 * rb)
    hSmall₂ hSmall₁ (by linarith only [hCenters, hrb])).1
  have hSubBox : J ×ˢ IC ⊆ J ×ˢ J := Set.prod_mono Subset.rfl (fun _ hs => hTiny hs)
  have hKEq : K =ᵐ[μ.prod ν] (fun p => 9 * curvedPoleBoxKernel W C p) := by
    rw [show μ.prod ν = (volume.prod volume).restrict (J ×ˢ IC) by dsimp only [μ, ν]; rw [Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    dsimp only [K, curvedPoleBoxKernel, EW, EC]
    rw [Set.piecewise_eq_of_mem J _ _ hp.1, Set.piecewise_eq_of_mem J _ _ (hTiny hp.2)]
  have hPoleFullI : IntegrableOn (curvedPoleBoxKernel W C) (J ×ˢ J) (volume.prod volume) := by
    simpa only [J, IntegrableOn, Measure.prod_restrict] using hBoxI
  have hLocalI : Integrable K (μ.prod ν) := by
    have h := (hPoleFullI.mono_set hSubBox).const_mul 9
    rw [← Measure.prod_restrict] at h
    exact h.congr hKEq.symm
  have hLocalB : (∫ p, K p ∂μ.prod ν) ≤ 75000 * rb := by
    rw [integral_congr_ae hKEq, show μ.prod ν = (volume.prod volume).restrict (J ×ˢ IC) by
      dsimp only [μ, ν]; rw [Measure.prod_restrict], integral_const_mul]
    have hM' := setIntegral_mono_set hPoleFullI (ae_of_all _ fun _ => by unfold curvedPoleBoxKernel; positivity)
      (ae_of_all _ fun _ hmem => hSubBox hmem)
    have hB' : (∫ p in J ×ˢ J, curvedPoleBoxKernel W C p ∂volume.prod volume) ≤ 750 * (10 * rb) := by
      simpa only [J, Measure.prod_restrict] using hBoxB
    linarith only [hM', hB', hrb]
  -- 2. Far Gaussian section mass for W (same saddle u₂, v₂)
  have hAI : ∀ᵐ p ∂μ, Integrable (fun q => FA (p, q)) ρ ∧ (∫ q, FA (p, q) ∂ρ) ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    have hpAbs : |p| ≤ 10 * rb := abs_le.mpr hp
    have hZeroShift : |b - b| ≤ (10000 * P^10)⁻¹ := by rw [sub_self, abs_zero]; positivity
    have hOrd := dysonMorse_local_descent_far_ascent_gaussian_mass x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂
      (hBand₂.trans (by norm_num)) hBand₂ (by linarith only [hP]) hN hT hInv hA hAP hX hb hb hZeroShift
      G₂ hG₂ hSrc₂ hTarget₂ d hdL hdU hrb hpAbs hSmall₂ hκ₂ hD₂ hScale₂ Z hZU hZP
    have hWU := im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ hdU hSmall₂ hpAbs
    have hRef := farGaussianPoleSection_reflected_integrable_integral_le (W p) Z₀ V hWU.le hZM hVM
      (fun q hq => (hZU₀ q hq).le) hZI hOrd.1 hOrd.2 e f
    dsimp only [FA]
    rw [show EW p = W p from Set.piecewise_eq_of_mem J _ _ hp]
    refine ⟨hRef.1, hRef.2.trans ?_⟩
    dsimp only [M]
    exact div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hLog 3]) hrb.le
  -- 3. Far Gaussian section mass for C = dysonMorseRay G₁ (I * e₁) (rescaled to unit direction d₁)
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  obtain ⟨hr₁, hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < r₁ at hr₁
  let κ₁ := ‖dysonSaddleHessian x u₁ v₁‖
  have hκ₁ : 0 < κ₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have he₁Pos : 0 < ‖e₁‖ := by linarith only [he₁L]
  let d₁ : ℂ := ((‖e₁‖ : ℝ) : ℂ)⁻¹ * (I * e₁)
  have hd₁ : ‖d₁‖ = 1 := by
    dsimp only [d₁]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he₁Pos, norm_mul, norm_I, one_mul,
      inv_mul_cancel₀ he₁Pos.ne']
  have hNormE₁Sq : κ₁ * ‖e₁‖^2 = κ₂ := by
    have h := congrArg norm hD₁
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ₂] at h
    exact h
  have hDir₁ : dysonSaddleHessian x u₁ v₁ * d₁^2 = (κ₁ : ℂ) := by
    have hAsc : dysonSaddleHessian x u₁ v₁ * (I * e₁)^2 = (κ₂ : ℂ) := by
      rw [mul_pow, I_sq]; linear_combination -hD₁
    dsimp only [d₁]
    rw [mul_pow, ← mul_assoc, mul_comm (dysonSaddleHessian x u₁ v₁), mul_assoc, hAsc, ← hNormE₁Sq]
    push_cast
    field_simp [he₁Pos.ne']
  have hSmall₁' : 10 * r₁ ≤ v₁ / 6400 := by
    have hNormHalf : ‖dysonSaddleHessian x u₁ v₁ * d₁^2 / 2‖ = κ₁ / 2 := by
      simp only [norm_div, norm_mul, norm_pow, hd₁, one_pow, mul_one, Complex.norm_ofNat, κ₁]
    have hInv10 : ((P / 10)^2)⁻¹ = 100 * (P^2)⁻¹ := by field_simp [hP0.ne']; ring
    have hScale10 : ‖dysonSaddleHessian x u₁ v₁ * d₁^2 / 2‖ * (10 * r₁)^2 = ((P / 10)^2)⁻¹ := by
      rw [hNormHalf, hInv10]; nlinarith only [hScale₁]
    have hS10 := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₁ k₁
      (show 100000 ≤ P / 10 by linarith only [hP]) (by rw [hd₁]; norm_num)
      (hBand₁.trans (by norm_num : (1/4 : ℝ) ≤ 1/2)) hScale10
    linarith only [hS10, hv₁]
  have hCI : ∀ᵐ s ∂ν, Integrable (fun q => FC (s, q)) ρ ∧ (∫ q, FC (s, q) ∂ρ) ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsAbs : |s| ≤ rb / 50 := abs_le.mpr hs
    let s' : ℝ := ‖e₁‖ * s
    have hs'Abs : |s'| ≤ r₁ / 30 := by
      rw [abs_mul, abs_of_pos he₁Pos]
      have h1 := mul_le_mul he₁ hsAbs (abs_nonneg s) (by positivity)
      linarith only [h1, hR₂Cmp, hrb, hr₁]
    have hs'Phase : κ₁ * s'^2 / 2 ≤ (P^2)⁻¹ / 1000 := by
      have hEq : κ₁ * s'^2 / 2 = κ₂ * s^2 / 2 := by dsimp only [s']; rw [mul_pow]; nlinarith only [hNormE₁Sq]
      rw [hEq]
      have hSq : s^2 ≤ (rb / 50)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hsAbs 2
      have hMul := mul_le_mul_of_nonneg_left hSq hκ₂.le
      have hε : 0 < (P^2)⁻¹ := by positivity
      nlinarith only [hMul, hScale₂, hε]
    have hCEq : C s = dysonMorseRay G₁ d₁ s' := by
      dsimp only [C, dysonMorseRay, d₁, s']
      congr 1
      push_cast
      field_simp [he₁Pos.ne']
    have hOrd := dysonMorse_tiny_ascent_far_ascent_gaussian_mass x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      (hBand₁.trans (by norm_num)) hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
      G₁ hG₁ hSrc₁ hTarget₁ d₁ hd₁ hr₁ hs'Abs hSmall₁' hκ₁ hDir₁ hScale₁ hs'Phase Z hZU hZP
    have hCU := im_dysonMorseRay_pos x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hIe₁U hSmall₁ (abs_le.mpr (hTiny hs))
    have hOrd1 : IntegrableOn (fun q => Real.exp (-q / 2) * ‖V q‖ / ‖C s - Z₀ q‖^2) (Ioi Q) volume := by
      have h := hOrd.1
      change IntegrableOn (fun q => Real.exp (-q / 2) * ‖V q‖ / ‖dysonMorseRay G₁ d₁ s' - Z₀ q‖^2) (Ioi Q) volume at h
      simpa only [← hCEq] using h
    have hOrd2 : (∫ q in Ioi Q, Real.exp (-q / 2) * ‖V q‖ / ‖C s - Z₀ q‖^2) ≤
        2000000000000000 * (Real.log P)^3 / r₁ := by
      have h := hOrd.2
      change (∫ q in Ioi Q, Real.exp (-q / 2) * ‖V q‖ / ‖dysonMorseRay G₁ d₁ s' - Z₀ q‖^2) ≤ _ at h
      simpa only [← hCEq] using h
    have hRef := farGaussianPoleSection_reflected_integrable_integral_le (C s) Z₀ V hCU.le hZM hVM
      (fun q hq => (hZU₀ q hq).le) hZI hOrd1 hOrd2 g f
    dsimp only [FC]
    rw [show EC s = C s from Set.piecewise_eq_of_mem J _ _ (hTiny hs)]
    refine ⟨hRef.1, hRef.2.trans ?_⟩
    dsimp only [M]
    have h1 : (2000000000000000 : ℝ) * (Real.log P)^3 / r₁ ≤ (4 * 10^15 : ℝ) * (Real.log P)^3 / rb := by
      rw [div_le_div_iff₀ hr₁ hrb]
      have hL3 : 0 ≤ (Real.log P)^3 := pow_nonneg hLog 3
      nlinarith only [hR₁Cmp, hR₂Cmp, hL3]
    exact h1
  -- 4. Apply three_pole_far_sections_integrable_integral_norm_le
  have hMem : ∀ᵐ p ∂(μ.prod ν).prod ρ, p.1.1 ∈ J ∧ p.1.2 ∈ IC ∧ p.2 ∈ Ioi Q := by
    dsimp only [μ, ν, ρ]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact (ae_restrict_mem ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Ioi)).mono
      (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  let B₀ := fun p : (ℝ × ℝ) × ℝ =>
    let w := dysonConjugateIf e (EW p.1.1)
    let c := dysonConjugateIf g (EC p.1.2)
    let z := dysonConjugateIf f (Z₀ p.2)
    dysonConjugateIf e (deriv W p.1.1) * dysonConjugateIf g (deriv C p.1.2) * dysonConjugateIf f (V p.2) *
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z) / ((w - c) * (w - z) * (c - z))
  have hBM : Measurable B₀ := by
    have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
    cases e <;> cases g <;> cases f <;> simp only [B₀, dysonConjugateIf, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hFEq : F =ᵐ[(μ.prod ν).prod ρ] (fun p => τ p * B₀ p) := by
    filter_upwards [hMem] with p hp
    dsimp only [F, B₀, EW, EC]
    rw [Set.piecewise_eq_of_mem J _ _ hp.1, Set.piecewise_eq_of_mem J _ _ (hTiny hp.2.1)]
  have hFM : AEStronglyMeasurable F ((μ.prod ν).prod ρ) :=
    (hτ.mul hBM.aestronglyMeasurable).congr hFEq.symm
  have hWInj : InjOn W J := by
    intro p₁ hp₁ p₂ hp₂ he
    have hD₁' := dysonMorseRay_point_data x hv₂ G₂ hG₂ hSrc₂ hTarget₂ hdU hSmall₂ (abs_le.mpr hp₁)
    have hD₂' := dysonMorseRay_point_data x hv₂ G₂ hG₂ hSrc₂ hTarget₂ hdU hSmall₂ (abs_le.mpr hp₂)
    have hG := congrArg (dysonSaddleMorseCoordinate x t u₂ v₂) he
    rw [hD₁'.2.2, hD₂'.2.2] at hG
    have hdNe : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; norm_num)
    exact Complex.ofReal_injective (mul_right_cancel₀ hdNe hG)
  have hNeWC : ∀ᵐ p ∂(μ.prod ν).prod ρ, EW p.1.1 ≠ EC p.1.2 := by
    have hBadM : MeasurableSet {q : ℝ × ℝ | EW q.1 = EC q.2} :=
      measurableSet_eq_fun (hEWM.comp measurable_fst) (hECM.comp measurable_snd)
    have hProdNull : (μ.prod ν) {q : ℝ × ℝ | EW q.1 = EC q.2} = 0 := by
      rw [Measure.prod_apply_symm hBadM]
      have hZero : ∀ s : ℝ, μ ((fun p : ℝ => (p, s)) ⁻¹' {q : ℝ × ℝ | EW q.1 = EC q.2}) = 0 := by
        intro s
        dsimp only [μ]
        rw [Measure.restrict_apply (hBadM.preimage (show Measurable (fun p : ℝ => (p, s)) by fun_prop))]
        have hSubsing : ((fun p : ℝ => (p, s)) ⁻¹' {q : ℝ × ℝ | EW q.1 = EC q.2} ∩ J).Subsingleton := by
          intro p₁ hp₁ p₂ hp₂
          have h1 : W p₁ = EC s := by
            have := hp₁.1; change EW p₁ = EC s at this
            dsimp only [EW] at this
            rwa [Set.piecewise_eq_of_mem J _ _ hp₁.2] at this
          have h2 : W p₂ = EC s := by
            have := hp₂.1; change EW p₂ = EC s at this
            dsimp only [EW] at this
            rwa [Set.piecewise_eq_of_mem J _ _ hp₂.2] at this
          exact hWInj hp₁.2 hp₂.2 (h1.trans h2.symm)
        exact hSubsing.countable.measure_zero volume
      simp only [hZero, lintegral_zero]
    have hAE1 : ∀ᵐ q ∂μ.prod ν, EW q.1 ≠ EC q.2 :=
      ae_iff.mpr (by simpa only [not_ne_iff] using hProdNull)
    exact Measure.quasiMeasurePreserving_fst.ae hAE1
  have hDom : ∀ᵐ p ∂(μ.prod ν).prod ρ, ‖F p‖ ≤ ((3/2 : ℝ) * K p.1) * (FA (p.1.1, p.2) + FC (p.1.2, p.2)) := by
    filter_upwards [hMem, hτB, hNeWC] with p hp hτp hNe
    have hpW := abs_le.mpr hp.1
    have hpC := abs_le.mpr (hTiny hp.2.1)
    have hEqWC : W p.1.1 ≠ C p.1.2 := by
      rwa [show EW p.1.1 = W p.1.1 from Set.piecewise_eq_of_mem J _ _ hp.1,
           show EC p.1.2 = C p.1.2 from Set.piecewise_eq_of_mem J _ _ (hTiny hp.2.1)] at hNe
    have hWU := im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ hdU hSmall₂ hpW
    have hCU := im_dysonMorseRay_pos x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hIe₁U hSmall₁ hpC
    have hZU' := hZU₀ p.2 hp.2.2
    have hWP := dysonMorseRay_phase_eq x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hdU hSmall₂ hpW
    rw [hD₂] at hWP
    have hWeight : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e (W p.1.1)) /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f (Z₀ p.2))‖ ≤
        3 * Real.exp (-p.2 / 2) := by
      have hwIm : 0 < (W p.1.1).im := hWU
      have hPhaseW : finiteDysonPhase t b x (W p.1.1) =
          finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) - ((κ₂ * p.1.1^2 / 2 : ℝ) : ℂ) := by
        change finiteDysonPhase t b x (W p.1.1) - finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) =
          -(κ₂ : ℂ) * (p.1.1 : ℂ)^2 / 2 at hWP
        push_cast; linear_combination hWP
      have hPhaseZ : finiteDysonPhase t b x (Z₀ p.2) =
          finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) + (p.2 : ℂ) := by
        rw [show Z₀ p.2 = Z ⟨p.2, hQ.trans hp.2.2⟩ from positiveCurveExtension_of_pos Z _ (hQ.trans hp.2.2)]
        exact hZP _
      have hNormW : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e (W p.1.1))‖ =
          Real.exp ((finiteDysonPhase t b x (W p.1.1)).re) := by
        cases e
        · exact norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hwIm
        · change ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (conj (W p.1.1))‖ = _
          rw [gaussianInverseHeatIntegrand_dyson_conj, Complex.norm_conj]
          exact norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hwIm
      have hNormZ : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f (Z₀ p.2))‖ =
          Real.exp ((finiteDysonPhase t b x (Z₀ p.2)).re) := by
        cases f
        · exact norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hZU'
        · change ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (conj (Z₀ p.2))‖ = _
          rw [gaussianInverseHeatIntegrand_dyson_conj, Complex.norm_conj]
          exact norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hZU'
      rw [norm_div, hNormW, hNormZ, ← Real.exp_sub, hPhaseW, hPhaseZ]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      have hExpLe : Real.exp (-(κ₂ * p.1.1^2 / 2) - p.2) ≤ Real.exp (-p.2 / 2) := by
        apply Real.exp_le_exp.mpr
        have h1 : 0 ≤ κ₂ * p.1.1^2 / 2 := by positivity
        have h2 : 0 < p.2 := hQ.trans hp.2.2
        linarith only [h1, h2]
      have hClean : (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re - κ₂ * p.1.1^2 / 2 -
          ((finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re + p.2) = -(κ₂ * p.1.1^2 / 2) - p.2 := by ring
      rw [hClean]
      linarith only [hExpLe, Real.exp_pos (-p.2 / 2)]
    have hThree := norm_three_pole_le_local_cauchy_far_sections (q := p.2) hWeight
      (w := dysonConjugateIf e (W p.1.1)) (c := dysonConjugateIf g (C p.1.2)) (z := dysonConjugateIf f (Z₀ p.2))
      (dw := dysonConjugateIf e (deriv W p.1.1)) (dc := dysonConjugateIf g (deriv C p.1.2))
      (dz := dysonConjugateIf f (V p.2))
    have hDerivW := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hdU hSmall₂ hpW
    have hDerivC := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hIe₁U hSmall₁ hpC
    obtain ⟨vW, hDW, hVW⟩ := hDerivW
    obtain ⟨vC, hDC, hVC⟩ := hDerivC
    have hVel : ‖deriv W p.1.1‖ * ‖deriv C p.1.2‖ ≤ 9 := by
      rw [hDW.deriv, hDC.deriv]
      exact (mul_le_mul hVW hVC (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hCauchy : ‖dysonConjugateIf e (deriv W p.1.1) * dysonConjugateIf g (deriv C p.1.2) /
        (dysonConjugateIf e (W p.1.1) - dysonConjugateIf g (C p.1.2))‖ ≤ K p.1 := by
      dsimp only [K, curvedPoleBoxKernel, EW, EC]
      rw [Set.piecewise_eq_of_mem J _ _ hp.1, Set.piecewise_eq_of_mem J _ _ (hTiny hp.2.1)]
      have hInv := inv_norm_sub_dysonConjugateIf_le hWU.le hCU.le hEqWC e g
      simp only [div_eq_mul_inv, norm_mul, norm_inv, norm_dysonConjugateIf]
      exact mul_le_mul hVel hInv (by positivity) (by norm_num)
    have hFA : FA (p.1.1, p.2) = Real.exp (-p.2 / 2) * ‖dysonConjugateIf f (V p.2)‖ /
        ‖dysonConjugateIf e (W p.1.1) - dysonConjugateIf f (Z₀ p.2)‖^2 := by
      dsimp only [FA, EW]; rw [Set.piecewise_eq_of_mem J _ _ hp.1, norm_dysonConjugateIf]
    have hFC : FC (p.1.2, p.2) = Real.exp (-p.2 / 2) * ‖dysonConjugateIf f (V p.2)‖ /
        ‖dysonConjugateIf g (C p.1.2) - dysonConjugateIf f (Z₀ p.2)‖^2 := by
      dsimp only [FC, EC]; rw [Set.piecewise_eq_of_mem J _ _ (hTiny hp.2.1), norm_dysonConjugateIf]
    change ‖τ p * _‖ ≤ _
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hτp).trans (hThree.trans ?_)
    rw [← hFA, ← hFC]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCauchy (by norm_num))
      (add_nonneg (by dsimp only [FA]; positivity) (by dsimp only [FC]; positivity))
  have hKB_scaled : (∫ p, (3/2 : ℝ) * K p ∂μ.prod ν) ≤ (3/2 : ℝ) * (75000 * rb) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hLocalB (by norm_num)
  obtain ⟨hFI, hFB⟩ := three_pole_far_sections_integrable_integral_norm_le μ ν ρ
    (fun p => (3/2 : ℝ) * K p) FA FC (L := (3/2 : ℝ) * (75000 * rb)) hM (measurable_const.mul hKM) hAM hCM
    (fun p => by dsimp only [K, curvedPoleBoxKernel]; positivity)
    (fun p => by dsimp only [FA]; positivity) (fun p => by dsimp only [FC]; positivity)
    (hLocalI.const_mul (3/2)) hKB_scaled hAI hCI F hFM hDom
  refine ⟨hFI, hFB.trans ?_⟩
  have hCancel : 2 * M * ((3/2 : ℝ) * (75000 * rb)) = (9 * 10^20 : ℝ) * (Real.log P)^3 := by
    dsimp only [M]; field_simp [hrb.ne']; ring
  rw [hCancel]
  nlinarith only [pow_nonneg hLog 3]

/-- Rational Type-I bound for ANY bounded measurable mask `‖τ‖ ≤ 1`, in phase far coordinate. -/
theorem DysonDescentGraphPhaseData.rational_arbitrary_mask_far_phase_graph_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₂ v₂ ≠ dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s^2 / 2 : ℝ) : ℂ))
    (Z : C(Ioi (0 : ℝ), ℂ)) (hZUpper : ∀ q, 0 < (Z q).im)
    (hZPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (q.val : ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (τ : ℝ → ℂ) (hτM : Measurable τ) (hτB : ∀ s, ‖τ s‖ ≤ 1) (f g : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let Q := 100 * (P^2)⁻¹
    let F := dysonRationalCoreFarGraphKernel x DB.graph t (dysonGraphEdge t x u₂ v₂) Sa Z
      (stieltjesSpectralPoint u₂ v₂) τ f g
    IntegrableOn F (Icc (-ra) ra ×ˢ Ioi Q) (volume.prod volume) ∧
      (∫ p in Icc (-ra) ra ×ˢ Ioi Q, ‖F p‖ ∂volume.prod volume) ≤
        (10^33 : ℝ) * (Real.log P)^4 := by
  intro ra Q F
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let rb := dysonResidueRadialCutoff x u₂ v₂ P
  let κ₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let κ₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let I_tiny := Icc (-(ra / 60)) (ra / 60)
  let I_out := Icc (-ra) ra \ I_tiny
  let α := (volume : Measure ℝ).restrict (Icc (-ra) ra)
  let β := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let γ := (volume : Measure ℝ).restrict (Ioi Q)
  let K := fun (l e : Bool) (p : ℝ × (ℝ × ℝ)) => τ p.1 *
    dysonRationalCoreFarPhaseKernel x t b Sa (DB.sheet l) Z (stieltjesSpectralPoint u₂ v₂) e f g p
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hPow34 : (Real.log P)^3 ≤ (Real.log P)^4 := by
    have hh := mul_le_mul_of_nonneg_left hLog (pow_nonneg hLog0 3)
    simpa only [mul_one, ← pow_succ] using hh
  obtain ⟨hra, hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrb, hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < ra at hra
  change 0 < rb at hrb
  change κ₁ * ra^2 / 2 = (P^2)⁻¹ at hScale₁
  change κ₂ * rb^2 / 2 = (P^2)⁻¹ at hScale₂
  have hκ₁ : 0 < κ₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hκ₂ : 0 < κ₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hNear₁, hNear₂, hRatio₁, hRatio₂, hSmall₁, hSmall₂⟩ :=
    dyson_mixed_intrinsic_cutoff_radii_comparable x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hInv hShift hCenters
  change ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤ ra / 100 at hNear₁
  change ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤ rb / 100 at hNear₂
  change ra ≤ (4/3 : ℝ) * rb at hRatio₁
  change rb ≤ (4/3 : ℝ) * ra at hRatio₂
  have hKM (l e : Bool) : Measurable (K l e) :=
    (hτM.comp measurable_fst).mul (measurable_dysonRationalCoreFarPhaseKernel x t b Sa hDiffA.continuous
      (DB.sheet l) Z (stieltjesSpectralPoint u₂ v₂) e f g)
  -- Two-chart annulus frame anchored at (u₂, v₂) -> (u₁, v₁)
  obtain ⟨G₂, G₁, d, e₁, hG₂, hG₁, hSrc₂, hSrc₁, hTarget₂, hTarget₁, hd, hNearDir, he₁,
    hD₂, hD₁, -, -, -, hSmall₂', hSmall₁', hCenterSmall⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁ hP hInv
      (by simpa only [abs_sub_comm] using hShift)
      (by simpa only [norm_sub_rev, abs_sub_comm] using hCenters)
  have hZeroShiftB : |b - b| ≤ (10000 * P^10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  -- Tiny-core bound on I_tiny × (Ioi 0 × Ioi Q)
  have hTiny (l e : Bool) :
      IntegrableOn (K l e) (I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) (volume.prod (volume.prod volume)) ∧
      (∫ p in I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q), ‖K l e p‖ ∂volume.prod (volume.prod volume)) ≤
        (10^26 : ℝ) * (Real.log P)^4 := by
    let αT := (volume : Measure ℝ).restrict I_tiny
    let βL := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) Q)
    let βF := (volume : Measure ℝ).restrict (Ioi Q)
    have hSplit : αT.prod (β.prod γ) = αT.prod (βL.prod γ) + αT.prod (βF.prod γ) := by
      dsimp only [β, βL, βF]
      rw [positivePhaseMeasure_eq_local_add_far hQ.le, Measure.add_prod, Measure.prod_add]
    -- Local descent (0, Q) via pullback to two-chart Morse rays
    have hLoc : Integrable (K l e) (αT.prod (βL.prod γ)) ∧
        (∫ p, ‖K l e p‖ ∂αT.prod (βL.prod γ)) ≤ (3 * 10^24 : ℝ) * (Real.log P)^3 := by
      let R := 10 * rb
      have hR : 0 < R := by dsimp only [R]; positivity
      have hRQ : κ₂ * R^2 / 2 = Q := by dsimp only [R, Q]; nlinarith only [hScale₂]
      have hdU : ‖d‖ ≤ (8/7 : ℝ) := by rw [hd]; norm_num
      have he₁L : (6/7 : ℝ) ≤ ‖e₁‖ := norm_direction_lower_of_near_unit hd hNearDir
      have he₁Pos : 0 < ‖e₁‖ := by linarith only [he₁L]
      have hIe₁U : ‖I * e₁‖ ≤ (8/7 : ℝ) := by simpa only [norm_mul, norm_I, one_mul] using he₁
      have hDesc₂ : dysonSaddleHessian x u₂ v₂ * d^2 = (((-1 : ℝ) * κ₂ : ℝ) : ℂ) := by
        simpa only [neg_one_mul, Complex.ofReal_neg] using hD₂
      have hAsc₁ : dysonSaddleHessian x u₁ v₁ * (I * e₁)^2 = (κ₂ : ℂ) := by
        rw [mul_pow, I_sq]; linear_combination -hD₁
      have hNormE₁Sq : κ₁ * ‖e₁‖^2 = κ₂ := by
        have h := congrArg norm hD₁
        simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)] at h
        simpa only [κ₁, κ₂] using h
      obtain ⟨εW, hεW, hRayW⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂
        (hBand₂.trans_lt (by norm_num : (1/4 : ℝ) < 1/2)) (Or.inr rfl) hG₂ hSrc₂ hTarget₂ hκ₂ hDesc₂ hdU
        hR.le hSmall₂' hQ hRQ.ge (DB.sheet l) (DB.sheet_upper l)
        (fun q => by simpa only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, sub_eq_add_neg] using DB.sheet_phase l q)
      obtain ⟨eW, hBindW⟩ := exists_signed_interval_quadratic_ray hκ₂ hR (DB.sheet l)
        (stieltjesSpectralPoint u₂ v₂) G₂ d hεW (fun p hp hSm => hRayW p hp (hSm.trans_eq hRQ))
      -- Bound each arm α' ∈ {1, -1} of Sa on I_tiny
      have hArm (sArm : Bool) :
          let Iarm := morseSignedOpenInterval (ra / 60) sArm
          Integrable (K l e) (((volume : Measure ℝ).restrict Iarm).prod (βL.prod γ)) ∧
          (∫ p, ‖K l e p‖ ∂((volume : Measure ℝ).restrict Iarm).prod (βL.prod γ)) ≤
            (10^24 : ℝ) * (Real.log P)^3 := by
        intro Iarm
        let αs : ℝ := if sArm then 1 else -1
        have hαs : αs = 1 ∨ αs = -1 := by cases sArm <;> simp [αs]
        have hαsAbs : |αs| = 1 := by cases sArm <;> simp [αs]
        obtain ⟨εC, hεC, hRayC⟩ := exists_dyson_band_radial_arm_morse_coordinate x ht hv₁ hMass₁ k₁
          (hBand₁.trans_lt (by norm_num : (1/4 : ℝ) < 1/2)) hG₁ hSrc₁ hTarget₁ hκ₂ hAsc₁ hIe₁U
          hR.le hSmall₁' hQ hRQ.ge hαs Sa hDiffA.continuous hUpperA hPhaseA
        have hεCAbs : |εC| = 1 := by rcases hεC with rfl | rfl <;> norm_num
        have hεCSq : εC^2 = 1 := by rcases hεC with rfl | rfl <;> norm_num
        let cScale : ℝ := αs * εC * ‖e₁‖
        have hcAbs : |cScale| = ‖e₁‖ := by
          dsimp only [cScale]; rw [abs_mul, abs_mul, hαsAbs, hεCAbs, one_mul, one_mul, abs_of_pos he₁Pos]
        have hcNe : cScale ≠ 0 := by intro h; rw [h, abs_zero] at hcAbs; linarith only [hcAbs, he₁Pos]
        let Rc : ℝ := (ra / 60) / ‖e₁‖
        have hRcPos : 0 < Rc := div_pos (by positivity) he₁Pos
        have hExact : ra = ‖e₁‖ * rb := by
          apply (sq_eq_sq₀ hra.le (by positivity)).mp
          apply mul_left_cancel₀ hκ₁.ne'
          have h1' : κ₁ * (‖e₁‖ * rb)^2 = κ₂ * rb^2 := by rw [mul_pow]; nlinarith only [hNormE₁Sq]
          linarith only [h1', hScale₁, hScale₂]
        have hRcEq : Rc = rb / 60 := by
          dsimp only [Rc]; rw [hExact]; field_simp [he₁Pos.ne']
        have hRcLe : Rc ≤ rb / 50 := by rw [hRcEq]; linarith only [hrb]
        have hCBind (pC : ℝ) (hpC : 0 < εC * pC) (hpCLe : |pC| ≤ Rc) :
            Sa (cScale * pC) = dysonMorseRay G₁ (I * e₁) pC := by
          have hArgPos : 0 < εC * (‖e₁‖ * pC) := by
            rw [← mul_assoc, mul_comm εC, mul_assoc]; exact mul_pos he₁Pos hpC
          have hPhaseSmall : κ₁ * (εC * (‖e₁‖ * pC))^2 / 2 ≤ Q := by
            have hEq : κ₁ * (εC * (‖e₁‖ * pC))^2 / 2 = κ₂ * pC^2 / 2 := by
              rw [mul_pow, mul_pow, hεCSq, one_mul]; nlinarith only [hNormE₁Sq]
            rw [hEq]
            have hSq : pC^2 ≤ (10 * rb)^2 := by
              have h1 : |pC| ≤ 10 * rb := hpCLe.trans (hRcLe.trans (by linarith only [hrb]))
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg pC) h1 2
            have hMul := mul_le_mul_of_nonneg_left hSq hκ₂.le
            nlinarith only [hMul, hRQ]
          have hRay := hRayC (εC * (‖e₁‖ * pC)) hArgPos hPhaseSmall
          have hArgEq : αs * (εC * (‖e₁‖ * pC)) = cScale * pC := by dsimp only [cScale]; ring
          have hInv : εC * (εC * (‖e₁‖ * pC)) / ‖I * e₁‖ = pC := by
            rw [norm_mul, norm_I, one_mul]
            have h1 : εC * (εC * (‖e₁‖ * pC)) = εC^2 * (‖e₁‖ * pC) := by ring
            rw [h1, hεCSq, one_mul, mul_div_cancel_left₀ _ he₁Pos.ne']
          rw [hArgEq, hInv] at hRay
          exact hRay
        -- Construct physical bound via `dyson_local_tiny_far_rational_morse_bound`
        let τP : ((ℝ × ℝ) × ℝ) → ℂ := fun p => τ (cScale * p.1.2)
        have hτPM : Measurable τP := hτM.comp (by fun_prop)
        have hPhys := dyson_local_tiny_far_rational_morse_bound x ht hv₁ hv₂ hMass₁ hMass₂
          k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
          G₂ G₁ hG₂ hG₁ hSrc₂ hSrc₁ hTarget₂ hTarget₁ d e₁ hd hNearDir he₁ hrb hκ₂ hD₂ hD₁ hScale₂
          hSmall₂' hSmall₁' hCenterSmall hRatio₁ hRatio₂ Z hZUpper hZPhase τP hτPM.aestronglyMeasurable
          (ae_of_all _ fun p => hτB _) e f g
        let Wray := dysonMorseRay G₂ d
        let Cray := dysonMorseRay G₁ (I * e₁)
        let Z₀ := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
        let Vz := fun q => (deriv (finiteDysonPhase t b x) (Z₀ q))⁻¹
        let KP : ((ℝ × ℝ) × ℝ) → ℂ := fun p =>
          let w := dysonConjugateIf e (Wray p.1.1)
          let c := dysonConjugateIf g (Cray p.1.2)
          let z := dysonConjugateIf f (Z₀ p.2)
          τP p * (dysonConjugateIf e (deriv Wray p.1.1) * dysonConjugateIf g (deriv Cray p.1.2) *
            dysonConjugateIf f (Vz p.2) *
            (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w /
              gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z) / ((w - c) * (w - z) * (c - z)))
        -- Reassociate to ThreeParameterPoint (pW, (pC, q)) on (Icc (-R) R × (Icc (-rb/50) (rb/50) × Ioi Q))
        let K₃ : ThreeParameterPoint → ℂ := fun p => KP ((p.1, p.2.1), p.2.2)
        let μ₁ := (volume : Measure ℝ).restrict (Icc (-R) R)
        let μ₂ := (volume : Measure ℝ).restrict (Icc (-(rb / 50)) (rb / 50))
        let μ₃ := (volume : Measure ℝ).restrict (Ioi Q)
        have hMP := (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm MeasurableEquiv.prodAssoc
        have hK₃I : IntegrableOn K₃ (Icc (-R) R ×ˢ (Icc (-(rb / 50)) (rb / 50) ×ˢ Ioi Q)) threeParameterVolume := by
          have h := hMP.integrable_comp_of_integrable hPhys.1
          simpa only [K₃, KP, μ₁, μ₂, μ₃, R, Q, IntegrableOn, threeParameterVolume, Measure.prod_restrict] using! h
        have hK₃B : (∫ p in Icc (-R) R ×ˢ (Icc (-(rb / 50)) (rb / 50) ×ˢ Ioi Q), ‖K₃ p‖ ∂threeParameterVolume) ≤
            (10^24 : ℝ) * (Real.log P)^3 := by
          have hEq := hMP.integral_comp' (fun p => ‖KP p‖)
          have h := hEq.le.trans hPhys.2
          simpa only [K₃, KP, μ₁, μ₂, μ₃, R, Q, threeParameterVolume, Measure.prod_restrict] using! h
        -- Pull back `Fswap (qW, (s, qZ)) = K l e (s, (qW, qZ))` under `Φ`
        let Fswap : ThreeParameterPoint → ℂ := fun p => K l e (p.2.1, (p.1, p.2.2))
        let Dom := morseSignedOpenInterval R eW ×ˢ (signedClippedOpenInterval κ₂ Rc Q εC ×ˢ Ioi Q)
        let Φ := threeParameterMap (dysonRadialPhaseParameter κ₂) (fun s => cScale * s) id
        have hFswapM : Measurable Fswap :=
          (hKM l e).comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
        have hDomBound (p : ThreeParameterPoint) (hp : p ∈ Dom) :
            ‖|(κ₂ * p.1) * cScale| • Fswap (Φ p)‖ ≤ ‖K₃ p‖ := by
          have hpW := morseSignedOpenInterval_subset_Icc hR.le eW hp.1
          have hpWNe : p.1 ≠ 0 := by
            have hp1 := hp.1
            cases eW
            · exact ne_of_lt (show p.1 < 0 from hp1.2)
            · exact ne_of_gt (show 0 < p.1 from hp1.1)
          have hεCpC : 0 < εC * p.2.1 := hp.2.1.1
          have hεCLt : εC * p.2.1 < Rc := hp.2.1.2.1
          have hpCAbs : |p.2.1| ≤ Rc := by
            have h1 : |εC * p.2.1| = |p.2.1| := by rw [abs_mul, hεCAbs, one_mul]
            rw [← h1, abs_of_pos hεCpC]
            exact hεCLt.le
          have hpCNe : p.2.1 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hεCpC; exact lt_irrefl _ hεCpC
          have hCB := hCBind p.2.1 hεCpC hpCAbs
          have hWB := hBindW p.1 hp.1
          have hVW := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
            hdU hSmall₂' (abs_le.mpr hpW) hκ₂ (Or.inr rfl) hDesc₂ hpWNe
          have hVC := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
            hIe₁U hSmall₁' (hpCAbs.trans (hRcLe.trans (by linarith only [hrb])))
            hκ₂ (Or.inl rfl) (by simpa only [one_mul] using hAsc₁) hpCNe
          have hSV := deriv_quadratic_ascent_eq_inverse_phase x ht hκ₁ a
            (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)) Sa hDiffA hUpperA hPhaseA
            (mul_ne_zero hcNe hpCNe)
          have hSC : ‖cScale‖ * ‖deriv Sa (cScale * p.2.1)‖ = ‖deriv Cray p.2.1‖ := by
            rw [Real.norm_eq_abs, hcAbs, hSV, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_of_pos hκ₁, abs_mul, hcAbs, hCB, hVC]
            have hK : ‖e₁‖ * (κ₁ * (‖e₁‖ * |p.2.1|)) = κ₂ * |p.2.1| := by
              rw [show ‖e₁‖ * (κ₁ * (‖e₁‖ * |p.2.1|)) = (κ₁ * ‖e₁‖^2) * |p.2.1| by ring, hNormE₁Sq]
            change ‖e₁‖ * (κ₁ * (‖e₁‖ * |p.2.1|) * ‖(deriv (finiteDysonPhase t a x) (Cray p.2.1))⁻¹‖) =
              κ₂ * |p.2.1| * ‖(deriv (finiteDysonPhase t a x) (Cray p.2.1))⁻¹‖
            rw [← mul_assoc, hK]
          have hEq : ‖|(κ₂ * p.1) * cScale| • Fswap (Φ p)‖ = ‖K₃ p‖ := by
            rcases p with ⟨pW, pC, qZ⟩
            dsimp only [Fswap, Φ, threeParameterMap, Prod.map, id, K, K₃, KP, τP,
              dysonRationalCoreFarPhaseKernel, Wray, Cray, Z₀, Vz] at hWB hCB hVW hSC ⊢
            rw [hWB, hCB]
            simp only [norm_smul, Real.norm_eq_abs, abs_abs, norm_mul, norm_div, norm_dysonConjugateIf,
              abs_mul, abs_of_pos hκ₂]
            rw [hVW, ← hSC, Real.norm_eq_abs]
            ring
          exact hEq.le
        -- Rescale the middle coordinate by `‖e₁‖` and apply `quadratic_linear_phase_triple_integrable_norm_le`
        have hBase2D : IntegrableOn Fswap (Ioo 0 Q ×ˢ (Iarm ×ˢ Ioi Q)) threeParameterVolume ∧
            (∫ p in Ioo 0 Q ×ˢ (Iarm ×ˢ Ioi Q), ‖Fswap p‖ ∂threeParameterVolume) ≤ (10^24 : ℝ) * (Real.log P)^3 := by
          let Gsc : ThreeParameterPoint → ℂ := fun p => (‖e₁‖ : ℝ) • Fswap (p.1, (‖e₁‖ * p.2.1, p.2.2))
          have hGscNorm (p : ThreeParameterPoint) (hp : p ∈ Dom) :
              ‖|κ₂ * p.1| • Gsc (threeParameterMap (dysonRadialPhaseParameter κ₂) (fun s => (αs * εC) * s) id p)‖ ≤ ‖K₃ p‖ := by
            have hEqArg : (dysonRadialPhaseParameter κ₂ p.1, (‖e₁‖ * ((αs * εC) * p.2.1), p.2.2)) = Φ p := by
              dsimp only [Φ, threeParameterMap, Prod.map, id, cScale]
              congr 1; congr 1; ring
            have hNorm : ‖|κ₂ * p.1| • Gsc (threeParameterMap (dysonRadialPhaseParameter κ₂) (fun s => (αs * εC) * s) id p)‖ =
                ‖|(κ₂ * p.1) * cScale| • Fswap (Φ p)‖ := by
              dsimp only [Gsc, threeParameterMap, Prod.map, id]
              rw [show (dysonRadialPhaseParameter κ₂ p.1, (‖e₁‖ * ((αs * εC) * p.2.1), p.2.2)) = Φ p from hEqArg]
              simp only [norm_smul, Real.norm_eq_abs, abs_abs, abs_mul, hcAbs, abs_of_pos he₁Pos]
              ring
            rw [hNorm]
            exact hDomBound p hp
          have hGscM : AEStronglyMeasurable
              (fun p : ThreeParameterPoint => |κ₂ * p.1| • Gsc (threeParameterMap (dysonRadialPhaseParameter κ₂) (fun s => (αs * εC) * s) id p))
              (threeParameterVolume.restrict Dom) := by
            have hScaleM : Measurable (fun p : ThreeParameterPoint => (p.1, (‖e₁‖ * p.2.1, p.2.2))) :=
              measurable_fst.prodMk ((measurable_const.mul (measurable_fst.comp measurable_snd)).prodMk
                (measurable_snd.comp measurable_snd))
            have hM1 : Measurable Gsc := (measurable_const (a := (‖e₁‖ : ℝ))).smul (hFswapM.comp hScaleM)
            have hM2 : Measurable (threeParameterMap (dysonRadialPhaseParameter κ₂) (fun s => (αs * εC) * s) id) := by
              unfold threeParameterMap dysonRadialPhaseParameter; fun_prop
            exact ((show Measurable (fun p : ThreeParameterPoint => |κ₂ * p.1|) by fun_prop).smul (hM1.comp hM2)).aestronglyMeasurable
          have hClipSub : Icc (-R) R ×ˢ ((Icc (-Rc) Rc ∩ {s : ℝ | κ₂ * s^2 / 2 ≤ Q}) ×ˢ Ioi Q) ⊆
              Icc (-R) R ×ˢ (Icc (-(rb / 50)) (rb / 50) ×ˢ Ioi Q) := by
            intro p hp
            exact ⟨hp.1, ⟨by linarith only [hp.2.1.1.1, hRcLe], by linarith only [hp.2.1.1.2, hRcLe]⟩, hp.2.2⟩
          have hK₃ClipI := hK₃I.mono_set hClipSub
          have hK₃ClipB : (∫ p in Icc (-R) R ×ˢ ((Icc (-Rc) Rc ∩ {s : ℝ | κ₂ * s^2 / 2 ≤ Q}) ×ˢ Ioi Q), ‖K₃ p‖ ∂threeParameterVolume) ≤
              (10^24 : ℝ) * (Real.log P)^3 :=
            (setIntegral_mono_set hK₃I.norm (ae_of_all _ fun _ => norm_nonneg _)
              (Filter.Eventually.of_forall hClipSub)).trans hK₃B
          have hQuad := quadratic_linear_phase_triple_integrable_norm_le hκ₂ hR hαs hεC eW measurableSet_Ioi Gsc K₃
            hK₃ClipI hK₃ClipB hGscM hGscNorm
          rw [hRQ] at hQuad
          have hClipAlpha : signedClippedOpenInterval κ₂ Rc Q αs = morseSignedOpenInterval Rc sArm := by
            ext s
            simp only [signedClippedOpenInterval, morseSignedOpenInterval, mem_setOf_eq]
            cases sArm
            · simp only [αs, Bool.false_eq_true, ↓reduceIte, neg_one_mul, mem_Ioo]
              constructor
              · rintro ⟨h0, hHi, -⟩; exact ⟨by linarith only [hHi], by linarith only [h0]⟩
              · rintro ⟨hLo, h0⟩
                refine ⟨by linarith only [h0], by linarith only [hLo], ?_⟩
                have hSq : s^2 ≤ (10 * rb)^2 := by
                  have hAbs : |s| ≤ 10 * rb := (abs_of_neg h0).symm ▸ (by linarith only [hLo, hRcLe, hrb])
                  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hAbs 2
                have hMul := mul_le_mul_of_nonneg_left hSq hκ₂.le
                nlinarith only [hMul, hRQ]
            · simp only [αs, ↓reduceIte, one_mul, mem_Ioo]
              constructor
              · rintro ⟨h0, hHi, -⟩; exact ⟨h0, hHi⟩
              · rintro ⟨h0, hHi⟩
                refine ⟨h0, hHi, ?_⟩
                have hSq : s^2 ≤ (10 * rb)^2 := by
                  have hAbs : |s| ≤ 10 * rb := (abs_of_pos h0).symm ▸ (hHi.le.trans (hRcLe.trans (by linarith only [hrb])))
                  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hAbs 2
                have hMul := mul_le_mul_of_nonneg_left hSq hκ₂.le
                nlinarith only [hMul, hRQ]
          rw [hClipAlpha] at hQuad
          let ψ : ThreeParameterPoint ≃ᵐ ThreeParameterPoint :=
            (MeasurableEquiv.refl ℝ).prodCongr
              ((MeasurableEquiv.mulLeft₀ ‖e₁‖ he₁Pos.ne').prodCongr (MeasurableEquiv.refl ℝ))
          have hψ_apply (p : ThreeParameterPoint) : ψ p = (p.1, (‖e₁‖ * p.2.1, p.2.2)) := rfl
          have hMidMap : Measure.map (fun s : ℝ => ‖e₁‖ * s) (volume.restrict (morseSignedOpenInterval Rc sArm)) =
              ENNReal.ofReal (‖e₁‖⁻¹) • volume.restrict Iarm := by
            have hMapFull : Measure.map (fun s : ℝ => ‖e₁‖ * s) (volume : Measure ℝ) =
                ENNReal.ofReal (‖e₁‖⁻¹) • volume := by
              rw [Real.map_volume_mul_left he₁Pos.ne', abs_of_pos (inv_pos.mpr he₁Pos)]
            have hPre : (fun s : ℝ => ‖e₁‖ * s) ⁻¹' Iarm = morseSignedOpenInterval Rc sArm := by
              ext s
              simp only [mem_preimage, Iarm, morseSignedOpenInterval]
              cases sArm <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo]
              · constructor
                · rintro ⟨hLo, h0⟩
                  refine ⟨?_, by nlinarith only [h0, he₁Pos]⟩
                  dsimp only [Rc]; rw [← neg_div]; exact (div_lt_iff₀ he₁Pos).mpr (by linarith only [hLo])
                · rintro ⟨hLo, h0⟩
                  refine ⟨?_, by nlinarith only [h0, he₁Pos]⟩
                  dsimp only [Rc] at hLo; rw [← neg_div, div_lt_iff₀ he₁Pos] at hLo; linarith only [hLo]
              · constructor
                · rintro ⟨h0, hHi⟩
                  refine ⟨by nlinarith only [h0, he₁Pos], ?_⟩
                  dsimp only [Rc]; exact (lt_div_iff₀ he₁Pos).mpr (by linarith only [hHi])
                · rintro ⟨h0, hHi⟩
                  refine ⟨by nlinarith only [h0, he₁Pos], ?_⟩
                  dsimp only [Rc] at hHi; rw [lt_div_iff₀ he₁Pos] at hHi; linarith only [hHi]
            have hRes := Measure.restrict_map (show Measurable (fun s : ℝ => ‖e₁‖ * s) by fun_prop)
              (measurableSet_morseSignedOpenInterval (ra / 60) sArm) (μ := (volume : Measure ℝ))
            rw [hPre, hMapFull, Measure.restrict_smul] at hRes
            exact hRes.symm
          have hMap3 : Measure.map ψ (threeParameterVolume.restrict (Ioo 0 Q ×ˢ (morseSignedOpenInterval Rc sArm ×ˢ Ioi Q))) =
              ENNReal.ofReal (‖e₁‖⁻¹) • threeParameterVolume.restrict (Ioo 0 Q ×ˢ (Iarm ×ˢ Ioi Q)) := by
            have hM1 : threeParameterVolume.restrict (Ioo 0 Q ×ˢ (morseSignedOpenInterval Rc sArm ×ˢ Ioi Q)) =
                (volume.restrict (Ioo 0 Q)).prod ((volume.restrict (morseSignedOpenInterval Rc sArm)).prod (volume.restrict (Ioi Q))) := by
              simp only [threeParameterVolume, Measure.prod_restrict]
            have hM2 : threeParameterVolume.restrict (Ioo 0 Q ×ˢ (Iarm ×ˢ Ioi Q)) =
                (volume.restrict (Ioo 0 Q)).prod ((volume.restrict Iarm).prod (volume.restrict (Ioi Q))) := by
              simp only [threeParameterVolume, Measure.prod_restrict]
            rw [hM1, hM2]
            have hStep2 : Measure.map (Prod.map (fun s : ℝ => ‖e₁‖ * s) id)
                ((volume.restrict (morseSignedOpenInterval Rc sArm)).prod (volume.restrict (Ioi Q))) =
                (ENNReal.ofReal (‖e₁‖⁻¹) • volume.restrict Iarm).prod (volume.restrict (Ioi Q)) := by
              rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, hMidMap, Measure.map_id]
            have hStep1 : Measure.map ψ ((volume.restrict (Ioo 0 Q)).prod
                ((volume.restrict (morseSignedOpenInterval Rc sArm)).prod (volume.restrict (Ioi Q)))) =
                (volume.restrict (Ioo 0 Q)).prod ((ENNReal.ofReal (‖e₁‖⁻¹) • volume.restrict Iarm).prod (volume.restrict (Ioi Q))) := by
              change Measure.map (Prod.map id (Prod.map (fun s : ℝ => ‖e₁‖ * s) id)) _ = _
              rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hStep2]
            rw [hStep1, Measure.prod_smul_left, Measure.prod_smul_right]
          have hPullI : Integrable (fun p => Fswap (ψ p))
              (threeParameterVolume.restrict (Ioo 0 Q ×ˢ (morseSignedOpenInterval Rc sArm ×ˢ Ioi Q))) := by
            have h := hQuad.1.smul (‖e₁‖⁻¹)
            refine h.congr (ae_of_all _ fun p => ?_)
            dsimp only [Pi.smul_apply]
            rw [hψ_apply]
            change ‖e₁‖⁻¹ • (‖e₁‖ • Fswap (p.1, (‖e₁‖ * p.2.1, p.2.2))) = _
            rw [smul_smul, inv_mul_cancel₀ he₁Pos.ne', one_smul]
          have hMapInt : Integrable Fswap
              (ENNReal.ofReal (‖e₁‖⁻¹) • threeParameterVolume.restrict (Ioo 0 Q ×ˢ (Iarm ×ˢ Ioi Q))) := by
            rw [← hMap3]
            exact (integrable_map_measure hFswapM.aestronglyMeasurable ψ.measurable.aemeasurable).mpr hPullI
          have hFswapI : IntegrableOn Fswap (Ioo 0 Q ×ˢ (Iarm ×ˢ Ioi Q)) threeParameterVolume := by
            have hNe : ENNReal.ofReal (‖e₁‖⁻¹) ≠ 0 := by
              rw [ne_eq, ENNReal.ofReal_eq_zero]; push_neg; exact inv_pos.mpr he₁Pos
            exact (integrable_smul_measure hNe ENNReal.ofReal_ne_top).mp hMapInt
          have hIntEq : (∫ p in Ioo 0 Q ×ˢ (Iarm ×ˢ Ioi Q), ‖Fswap p‖ ∂threeParameterVolume) =
              ∫ p in Ioo 0 Q ×ˢ (morseSignedOpenInterval Rc sArm ×ˢ Ioi Q), ‖Gsc p‖ ∂threeParameterVolume := by
            have h1 := integral_map (μ := threeParameterVolume.restrict (Ioo 0 Q ×ˢ (morseSignedOpenInterval Rc sArm ×ˢ Ioi Q)))
              ψ.measurable.aemeasurable hFswapM.norm.aestronglyMeasurable
            rw [hMap3, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr he₁Pos.le)] at h1
            have h2 : (∫ p in Ioo 0 Q ×ˢ (morseSignedOpenInterval Rc sArm ×ˢ Ioi Q), ‖Gsc p‖ ∂threeParameterVolume) =
                ‖e₁‖ * ∫ p in Ioo 0 Q ×ˢ (morseSignedOpenInterval Rc sArm ×ˢ Ioi Q), ‖Fswap (ψ p)‖ ∂threeParameterVolume := by
              rw [← integral_const_mul]
              apply integral_congr_ae
              exact ae_of_all _ fun p => by
                dsimp only
                rw [hψ_apply]
                change ‖‖e₁‖ • Fswap (p.1, (‖e₁‖ * p.2.1, p.2.2))‖ = _
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos he₁Pos]
            rw [h2, ← h1]
            simp only [smul_eq_mul]
            field_simp [he₁Pos.ne']
          exact ⟨hFswapI, hIntEq.le.trans hQuad.2⟩
        -- Swap first two coordinates back from (Ioo 0 Q × (Iarm × Ioi Q)) to (Iarm × (Ioo 0 Q × Ioi Q))
        have hMPBack := measurePreserving_swapFirstTwoRealCoordinates
          ((volume : Measure ℝ).restrict Iarm) βL γ
        have hFswapI' : Integrable Fswap (βL.prod (((volume : Measure ℝ).restrict Iarm).prod γ)) := by
          simpa only [βL, γ, IntegrableOn, threeParameterVolume, Measure.prod_restrict] using hBase2D.1
        have hBackI := hMPBack.integrable_comp_of_integrable hFswapI'
        have hBackB := (hMPBack.integral_comp' (fun p => ‖Fswap p‖)).le.trans (by
          simpa only [βL, γ, threeParameterVolume, Measure.prod_restrict] using hBase2D.2)
        have hEqK : Fswap ∘ swapFirstTwoRealCoordinates = K l e := by
          funext ⟨s, q, r'⟩; rfl
        have hBackI' : Integrable (K l e) (((volume : Measure ℝ).restrict Iarm).prod (βL.prod γ)) := by
          rwa [← hEqK]
        have hBackB' : (∫ p, ‖K l e p‖ ∂((volume : Measure ℝ).restrict Iarm).prod (βL.prod γ)) ≤
            (10^24 : ℝ) * (Real.log P)^3 := by
          simpa only [← hEqK, Function.comp_apply] using hBackB
        exact ⟨hBackI', hBackB'⟩
      have hTwo : αT.prod (βL.prod γ) =
          ((volume : Measure ℝ).restrict (morseSignedOpenInterval (ra / 60) false)).prod (βL.prod γ) +
          ((volume : Measure ℝ).restrict (morseSignedOpenInterval (ra / 60) true)).prod (βL.prod γ) := by
        dsimp only [αT, I_tiny]
        rw [localRectangleMeasure_eq_two_signed_intervals (show 0 ≤ ra / 60 by positivity), Measure.add_prod]
      have hL := hArm false
      have hR' := hArm true
      rw [hTwo]
      refine ⟨integrable_add_measure.mpr ⟨hL.1, hR'.1⟩, ?_⟩
      rw [integral_add_measure hL.1.norm hR'.1.norm]
      nlinarith only [hL.2, hR'.2, pow_nonneg hLog0 3]
    -- Far descent (Q, ∞) on I_tiny: both w and z are separated from Sa p by ≥ ra/2
    have hFar : Integrable (K l e) (αT.prod (βF.prod γ)) ∧
        (∫ p, ‖K l e p‖ ∂αT.prod (βF.prod γ)) ≤ (10^25 : ℝ) * (Real.log P)^4 := by
      let Gpair := dysonColoredGaussianPairPhaseKernel x t b b b (DB.sheet l) Z
        (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) e f
      have hBare := dyson_colored_gaussian_pair_far_phase_integrable_of_source x ht hv₂ hv₂
        hMass₂ hMass₂ k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hZeroShiftB
        (DB.sheet l) Z (DB.sheet_upper l) hZUpper (DB.sheet_phase l) hZPhase (DB.sheet_endpoint l) hZEndpoint
        b (Or.inl rfl) e f
      have hSubU : Ioi Q ×ˢ Ioi Q ⊆ Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹) :=
        Set.prod_mono (fun _ hq => by change (P^2)⁻¹ < _; change 100 * (P^2)⁻¹ < _ at hq; linarith only [hq, hε])
          (fun _ hq => by change (P^2)⁻¹ < _; change 100 * (P^2)⁻¹ < _ at hq; linarith only [hq, hε])
      have hGI : IntegrableOn Gpair (Ioi Q ×ˢ Ioi Q) (volume.prod volume) := hBare.1.mono_set hSubU
      have hGB : (∫ p in Ioi Q ×ˢ Ioi Q, ‖Gpair p‖ ∂volume.prod volume) ≤ (36 * 10^18 : ℝ) * (Real.log P)^4 :=
        (setIntegral_mono_set hBare.1.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSubU hmem)).trans hBare.2
      have hDom : ∀ᵐ p ∂(volume.prod (volume.prod volume)).restrict (I_tiny ×ˢ (Ioi Q ×ˢ Ioi Q)),
          ‖K l e p‖ ≤ ((8 : ℝ) / ra) * ‖Gpair p.2‖ := by
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Ioi.prod measurableSet_Ioi))] with p hp
        have hpAbs : |p.1| ≤ ra := (abs_le.mpr hp.1).trans (by linarith only [hra])
        have hqPos : 0 < p.2.1 := hQ.trans hp.2.1
        have hrPos : 0 < p.2.2 := hQ.trans hp.2.2
        let q : Ioi (0 : ℝ) := ⟨p.2.1, hqPos⟩
        let r' : Ioi (0 : ℝ) := ⟨p.2.2, hrPos⟩
        have hWFar : 100 * (P^2)⁻¹ ≤ ‖finiteDysonPhase t b x (DB.sheet l q) -
            finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)‖ := by
          rw [DB.sheet_phase, show finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) - (q.val : ℂ) -
            finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) = -(q.val : ℂ) by ring]
          dsimp only [q]
          simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqPos] using hp.2.1.le
        have hZFar : 100 * (P^2)⁻¹ ≤ ‖finiteDysonPhase t b x (Z r') -
            finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)‖ := by
          rw [hZPhase, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrPos]
          exact hp.2.2.le
        have hWGap := dyson_full_core_far_ascent_separation x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
          hP hInv hShift hCenters Sa hUpperA hPhaseA hpAbs (DB.sheet_upper l q).le hWFar e g
        have hZGap := dyson_full_core_far_ascent_separation x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
          hP hInv hShift hCenters Sa hUpperA hPhaseA hpAbs (hZUpper r').le hZFar f g
        have hpPhase : κ₁ * p.1^2 / 2 ≤ (P^2)⁻¹ := by
          have hSq : p.1^2 ≤ ra^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.1) hpAbs 2
          rw [← hScale₁]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ₁.le) (by norm_num)
        have hDerivS : ‖deriv Sa p.1‖ ≤ 2 :=
          norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP Sa hDiffA hDerivA hUpperA hPhaseA hpPhase
        have hInv3 := inv_three_poles_le_far_pair_of_core_separation (by positivity : 0 < ra / 2) hWGap hZGap
        dsimp only [K, Gpair, dysonRationalCoreFarPhaseKernel, dysonColoredGaussianPairPhaseKernel]
        rw [positiveCurveExtension_of_pos (DB.sheet l) _ hqPos, positiveCurveExtension_of_pos Z _ hrPos, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hτB p.1)).trans ?_
        simp only [div_eq_mul_inv, norm_mul, norm_inv, norm_pow, norm_dysonConjugateIf, mul_inv_rev]
        rw [norm_sub_rev (dysonConjugateIf g (Sa p.1)) (dysonConjugateIf f (Z r'))]
        have h1 : (‖dysonConjugateIf f (Z r') - dysonConjugateIf g (Sa p.1)‖⁻¹ *
            (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖⁻¹ *
             ‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf g (Sa p.1)‖⁻¹)) ≤
            (4 / ra) * (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖^2)⁻¹ := by
          have hEq : 2 / (ra / 2) = 4 / ra := by field_simp [hra.ne']; ring
          have hInv3' : (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf g (Sa p.1)‖ *
              ‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖ *
              ‖dysonConjugateIf f (Z r') - dysonConjugateIf g (Sa p.1)‖)⁻¹ ≤
              (4 / ra) * (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖^2)⁻¹ := by
            have hh := hInv3
            rw [hEq] at hh
            simpa only [one_div, div_eq_mul_inv] using hh
          calc
            _ = (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf g (Sa p.1)‖ *
                ‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖ *
                ‖dysonConjugateIf f (Z r') - dysonConjugateIf g (Sa p.1)‖)⁻¹ := by
              simp only [mul_inv_rev]
            _ ≤ _ := hInv3'
        have hNN : 0 ≤ ‖deriv (finiteDysonPhase t b x) (DB.sheet l q)‖⁻¹ *
            ‖deriv (finiteDysonPhase t b x) (Z r')‖⁻¹ *
            (‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e (DB.sheet l q))‖ *
             ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f (Z r'))‖⁻¹) := by positivity
        have h2 := mul_le_mul hDerivS h1 (by positivity) (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left h2 hNN
        dsimp only [q, r'] at h3 ⊢
        calc
          _ = (‖deriv (finiteDysonPhase t b x) (DB.sheet l ⟨p.2.1, hqPos⟩)‖⁻¹ *
              ‖deriv (finiteDysonPhase t b x) (Z ⟨p.2.2, hrPos⟩)‖⁻¹ *
              (‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e (DB.sheet l ⟨p.2.1, hqPos⟩))‖ *
               ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f (Z ⟨p.2.2, hrPos⟩))‖⁻¹)) *
              (‖deriv Sa p.1‖ * (‖dysonConjugateIf f (Z ⟨p.2.2, hrPos⟩) - dysonConjugateIf g (Sa p.1)‖⁻¹ *
                (‖dysonConjugateIf e (DB.sheet l ⟨p.2.1, hqPos⟩) - dysonConjugateIf f (Z ⟨p.2.2, hrPos⟩)‖⁻¹ *
                 ‖dysonConjugateIf e (DB.sheet l ⟨p.2.1, hqPos⟩) - dysonConjugateIf g (Sa p.1)‖⁻¹))) := by ring
          _ ≤ _ := h3
          _ = _ := by rw [div_eq_mul_inv]; ring
      obtain ⟨hFI, hFB⟩ := bounded_core_pair_majorant_integrable_integral_norm_le hra (by norm_num : (0 : ℝ) ≤ 8)
        measurableSet_Icc (fun s hs => ⟨by linarith only [hs.1, hra], by linarith only [hs.2, hra]⟩)
        Gpair hGI hGB (K l e) (hKM l e).aestronglyMeasurable hDom
      have hProdEq : (volume.prod (volume.prod volume)).restrict (I_tiny ×ˢ (Ioi Q ×ˢ Ioi Q)) =
          αT.prod (βF.prod γ) := by dsimp only [αT, βF, γ]; rw [Measure.prod_restrict, Measure.prod_restrict]
      rw [IntegrableOn, hProdEq] at hFI
      rw [hProdEq] at hFB
      exact ⟨hFI, hFB.trans (by nlinarith only [pow_nonneg hLog0 4])⟩
    have hProdEq : (volume.prod (volume.prod volume)).restrict (I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) =
        αT.prod (β.prod γ) := by dsimp only [αT, β, γ]; rw [Measure.prod_restrict, Measure.prod_restrict]
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, hProdEq, hSplit]
      exact integrable_add_measure.mpr ⟨hLoc.1, hFar.1⟩
    · rw [hProdEq, hSplit, integral_add_measure hLoc.1.norm hFar.1.norm]
      have hL4 : (∫ p, ‖K l e p‖ ∂αT.prod (βL.prod γ)) ≤ (3 * 10^24 : ℝ) * (Real.log P)^4 :=
        hLoc.2.trans (mul_le_mul_of_nonneg_left hPow34 (by norm_num))
      nlinarith only [hL4, hFar.2, pow_nonneg hLog0 4]
  -- Outer-core bound on I_out × (Ioi 0 × Ioi Q)
  have hOuter (l e : Bool) :
      IntegrableOn (K l e) (I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) (volume.prod (volume.prod volume)) ∧
      (∫ p in I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q), ‖K l e p‖ ∂volume.prod (volume.prod volume)) ≤
        (10^32 : ℝ) * (Real.log P)^4 := by
    let Gpair := dysonColoredGaussianPairPhaseKernel x t b b b (DB.sheet l) Z
      (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) e f
    have hBare := dyson_colored_gaussian_pair_whole_descent_far_ascent_integrable_of_source x ht hv₂ hv₂
      hMass₂ hMass₂ k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hZeroShiftB
      (DB.sheet l) Z (DB.sheet_upper l) hZUpper (DB.sheet_phase l) hZPhase (DB.sheet_endpoint l) hZEndpoint
      b (Or.inl rfl) e f
    have hSubU : Ioi (0 : ℝ) ×ˢ Ioi Q ⊆ Ioi (0 : ℝ) ×ˢ Ioi ((P^2)⁻¹) :=
      Set.prod_mono Subset.rfl (fun _ hq => by change (P^2)⁻¹ < _; change 100 * (P^2)⁻¹ < _ at hq; linarith only [hq, hε])
    have hGI : IntegrableOn Gpair (Ioi (0 : ℝ) ×ˢ Ioi Q) (volume.prod volume) := hBare.1.mono_set hSubU
    have hGB : (∫ p in Ioi (0 : ℝ) ×ˢ Ioi Q, ‖Gpair p‖ ∂volume.prod volume) ≤ (2 * 10^25 : ℝ) * (Real.log P)^4 :=
      (setIntegral_mono_set hBare.1.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSubU hmem)).trans hBare.2
    have hOutMeas : MeasurableSet I_out := measurableSet_Icc.diff measurableSet_Icc
    have hDom : ∀ᵐ p ∂(volume.prod (volume.prod volume)).restrict (I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)),
        ‖K l e p‖ ≤ ((1000000 : ℝ) / ra) * ‖Gpair p.2‖ := by
      filter_upwards [ae_restrict_mem (hOutMeas.prod (measurableSet_Ioi.prod measurableSet_Ioi))] with p hp
      have hpAbs : |p.1| ≤ ra := abs_le.mpr hp.1.1
      have hpLo : ra / 60 ≤ |p.1| := by
        by_contra hLt; push_neg at hLt; exact hp.1.2 (abs_le.mp hLt.le)
      have hqPos : 0 < p.2.1 := hp.2.1
      have hrPos : 0 < p.2.2 := hQ.trans hp.2.2
      let q : Ioi (0 : ℝ) := ⟨p.2.1, hqPos⟩
      let r' : Ioi (0 : ℝ) := ⟨p.2.2, hrPos⟩
      have hWGap : ra / 250000 ≤ ‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf g (Sa p.1)‖ :=
        DB.outer_core_descent_sheet_separation (hv₁ := hv₁) (hMass₁ := hMass₁) k₁ k₂ hBand₁ hBand₂
          hP hN hT hInv hA hAP hX ha hb hShift hCenters Sa hUpperA hPhaseA hpLo hpAbs l q e g
      have hZFar : 100 * (P^2)⁻¹ ≤ ‖finiteDysonPhase t b x (Z r') -
          finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)‖ := by
        rw [hZPhase, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrPos]
        exact hp.2.2.le
      have hZGap : ra / 250000 ≤ ‖dysonConjugateIf f (Z r') - dysonConjugateIf g (Sa p.1)‖ := by
        have h := dyson_full_core_far_ascent_separation x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
          hP hInv hShift hCenters Sa hUpperA hPhaseA hpAbs (hZUpper r').le hZFar f g
        linarith only [h, hra]
      have hpPhase : κ₁ * p.1^2 / 2 ≤ (P^2)⁻¹ := by
        have hSq : p.1^2 ≤ ra^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.1) hpAbs 2
        rw [← hScale₁]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ₁.le) (by norm_num)
      have hDerivS : ‖deriv Sa p.1‖ ≤ 2 :=
        norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP Sa hDiffA hDerivA hUpperA hPhaseA hpPhase
      have hInv3 := inv_three_poles_le_far_pair_of_core_separation (by positivity : 0 < ra / 250000) hWGap hZGap
      dsimp only [K, Gpair, dysonRationalCoreFarPhaseKernel, dysonColoredGaussianPairPhaseKernel]
      rw [positiveCurveExtension_of_pos (DB.sheet l) _ hqPos, positiveCurveExtension_of_pos Z _ hrPos, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hτB p.1)).trans ?_
      simp only [div_eq_mul_inv, norm_mul, norm_inv, norm_pow, norm_dysonConjugateIf, mul_inv_rev]
      rw [norm_sub_rev (dysonConjugateIf g (Sa p.1)) (dysonConjugateIf f (Z r'))]
      have h1 : (‖dysonConjugateIf f (Z r') - dysonConjugateIf g (Sa p.1)‖⁻¹ *
          (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖⁻¹ *
           ‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf g (Sa p.1)‖⁻¹)) ≤
          (500000 / ra) * (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖^2)⁻¹ := by
        have hEq : 2 / (ra / 250000) = 500000 / ra := by field_simp [hra.ne']; ring
        have hInv3' : (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf g (Sa p.1)‖ *
            ‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖ *
            ‖dysonConjugateIf f (Z r') - dysonConjugateIf g (Sa p.1)‖)⁻¹ ≤
            (500000 / ra) * (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖^2)⁻¹ := by
          have hh := hInv3
          rw [hEq] at hh
          simpa only [one_div, div_eq_mul_inv] using hh
        calc
          _ = (‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf g (Sa p.1)‖ *
              ‖dysonConjugateIf e (DB.sheet l q) - dysonConjugateIf f (Z r')‖ *
              ‖dysonConjugateIf f (Z r') - dysonConjugateIf g (Sa p.1)‖)⁻¹ := by
            simp only [mul_inv_rev]
          _ ≤ _ := hInv3'
      have hNN : 0 ≤ ‖deriv (finiteDysonPhase t b x) (DB.sheet l q)‖⁻¹ *
          ‖deriv (finiteDysonPhase t b x) (Z r')‖⁻¹ *
          (‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e (DB.sheet l q))‖ *
           ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f (Z r'))‖⁻¹) := by positivity
      have h2 := mul_le_mul hDerivS h1 (by positivity) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 hNN
      dsimp only [q, r'] at h3 ⊢
      calc
        _ = (‖deriv (finiteDysonPhase t b x) (DB.sheet l ⟨p.2.1, hqPos⟩)‖⁻¹ *
            ‖deriv (finiteDysonPhase t b x) (Z ⟨p.2.2, hrPos⟩)‖⁻¹ *
            (‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e (DB.sheet l ⟨p.2.1, hqPos⟩))‖ *
             ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f (Z ⟨p.2.2, hrPos⟩))‖⁻¹)) *
            (‖deriv Sa p.1‖ * (‖dysonConjugateIf f (Z ⟨p.2.2, hrPos⟩) - dysonConjugateIf g (Sa p.1)‖⁻¹ *
              (‖dysonConjugateIf e (DB.sheet l ⟨p.2.1, hqPos⟩) - dysonConjugateIf f (Z ⟨p.2.2, hrPos⟩)‖⁻¹ *
               ‖dysonConjugateIf e (DB.sheet l ⟨p.2.1, hqPos⟩) - dysonConjugateIf g (Sa p.1)‖⁻¹))) := by ring
        _ ≤ _ := h3
        _ = _ := by rw [div_eq_mul_inv]; ring
    obtain ⟨hOI, hOB⟩ := bounded_core_pair_majorant_integrable_integral_norm_le hra (by norm_num : (0 : ℝ) ≤ 1000000)
      hOutMeas diff_subset Gpair hGI hGB (K l e) (hKM l e).aestronglyMeasurable hDom
    exact ⟨hOI, hOB.trans (by nlinarith only [pow_nonneg hLog0 4])⟩
  -- Combine I_tiny and I_out
  have hFull (l e : Bool) : Integrable (K l e) (α.prod (β.prod γ)) ∧
      (∫ p, ‖K l e p‖ ∂α.prod (β.prod γ)) ≤ (2 * 10^32 : ℝ) * (Real.log P)^4 := by
    have hUnion : I_tiny ∪ I_out = Icc (-ra) ra := by
      ext s; simp only [mem_union, I_out, mem_diff, I_tiny]
      constructor
      · rintro (hs | hs)
        · exact ⟨by linarith only [hs.1, hra], by linarith only [hs.2, hra]⟩
        · exact hs.1
      · intro hs
        by_cases hT' : s ∈ Icc (-(ra / 60)) (ra / 60)
        · exact Or.inl hT'
        · exact Or.inr ⟨hs, hT'⟩
    have hDisj : Disjoint (I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) (I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) :=
      Disjoint.set_prod_left disjoint_sdiff_self_right _ _
    have hProdUnion : (I_tiny ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) ∪ (I_out ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) =
        Icc (-ra) ra ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q) := by rw [← Set.union_prod, hUnion]
    have hProdEq : α.prod (β.prod γ) =
        (volume.prod (volume.prod volume)).restrict (Icc (-ra) ra ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q)) := by
      dsimp only [α, β, γ]; rw [Measure.prod_restrict, Measure.prod_restrict]
    rw [hProdEq]
    refine ⟨?_, ?_⟩
    · rw [← hProdUnion]; exact (hTiny l e).1.union (hOuter l e).1
    · change (∫ p in Icc (-ra) ra ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi Q), ‖K l e p‖ ∂volume.prod (volume.prod volume)) ≤ _
      rw [← hProdUnion, setIntegral_union hDisj
        ((measurableSet_Icc.diff measurableSet_Icc).prod (measurableSet_Ioi.prod measurableSet_Ioi))
        (hTiny l e).1.norm (hOuter l e).1.norm]
      nlinarith only [(hTiny l e).2, (hOuter l e).2, pow_nonneg hLog0 4]
  -- Transfer to DB.graph
  have hAvoid : ∀ᵐ p ∂α.prod γ,
      (DB.graph.path (dysonConjugateIf g (Sa p.1)).im).re ≠ (dysonConjugateIf g (Sa p.1)).re ∧
      (DB.graph.path (dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2)).re ∧
      dysonConjugateIf g (Sa p.1) ≠ dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2) := by
    have h1 := ae_restrict_of_ae (s := Icc (-ra) ra)
      (DB.ae_radial_other_graph_avoidance (hv₁ := hv₁) hObs Sa hDiffA hUpperA hPhaseA g)
    have h2 := ae_restrict_of_ae_restrict_of_subset (show Ioi Q ⊆ Ioi (0 : ℝ) from fun _ hq => hQ.trans hq)
      (DB.ae_avoids_own_ascent Z (stieltjesSpectralPoint u₂ v₂) hZUpper hZPhase f)
    have hPos : ∀ᵐ q ∂γ, 0 < q := (ae_restrict_mem measurableSet_Ioi).mono (fun _ hq => hQ.trans hq)
    have h3 := ae_nativeCurve_positivePhase_pair_ne x t b Sa hDiffA.continuous.measurable Z
      (stieltjesSpectralPoint u₂ v₂) (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) hZPhase α γ hPos g f
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h2, h3] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  have hTransfer := DB.rational_core_far_graph_transfer_of_ae_avoidance Sa Z τ (Icc (-ra) ra) Q
    ((2 * 10^32 : ℝ) * (Real.log P)^4) f g hAvoid (fun l e => (hFull l e).1) (fun l e => (hFull l e).2)
  have hFI : IntegrableOn F (Icc (-ra) ra ×ˢ Ioi Q) (volume.prod volume) := by
    simpa only [α, γ, IntegrableOn, Measure.prod_restrict] using hTransfer.1
  have hFB : (∫ p in Icc (-ra) ra ×ˢ Ioi Q, ‖F p‖ ∂volume.prod volume) ≤ (10^33 : ℝ) * (Real.log P)^4 := by
    have hB : (∫ p in Icc (-ra) ra ×ˢ Ioi Q, ‖F p‖ ∂volume.prod volume) ≤
        4 * ((2 * 10^32 : ℝ) * (Real.log P)^4) := by
      simpa only [α, γ, Measure.prod_restrict] using hTransfer.2
    nlinarith only [hB, pow_nonneg hLog0 4]
  exact ⟨hFI, hFB⟩

/-- Rational Type-I bound on the native far radial arm `radialFarArm (10 * rb) left` for ANY
bounded measurable mask `‖τ‖ ≤ 1`. -/
theorem DysonDescentGraphPhaseData.native_rational_arbitrary_mask_far_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₂ v₂ ≠ dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s^2 / 2 : ℝ) : ℂ))
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (hZeroB : Sb 0 = stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s, 0 < (Sb s).im)
    (hPhaseB : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * s^2 / 2 : ℝ) : ℂ))
    (τ : ℝ → ℂ) (hτM : Measurable τ) (hτB : ∀ s, ‖τ s‖ ≤ 1) (f g left : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := dysonNativeRationalCoreFarGraphKernel x DB.graph t (dysonGraphEdge t x u₂ v₂) Sa Sb τ f g
    IntegrableOn K (Icc (-ra) ra ×ˢ radialFarArm (10 * rb) left) (volume.prod volume) ∧
      (∫ p in Icc (-ra) ra ×ˢ radialFarArm (10 * rb) left, ‖K p‖ ∂volume.prod volume) ≤
        (10^33 : ℝ) * (Real.log P)^4 := by
  intro ra rb K
  let b := dysonGraphEdge t x u₂ v₂
  let sb := stieltjesSpectralPoint u₂ v₂
  let κ := ‖dysonSaddleHessian x u₂ v₂‖
  let R := 10 * rb
  let Q := 100 * (P^2)⁻¹
  let Z := radialFarArmPhaseBranch Sb hDiffB.continuous κ left
  let H := fun s z => τ s * dysonConjugateIf g (deriv Sa s) *
    dysonRationalGraphCrossKernel x t b DB.graph (dysonConjugateIf g (Sa s)) z
  have hZ := dyson_radialFarArmPhaseBranch_source_properties x hv₂ Sb hDiffB.continuous hZeroB hUpperB hPhaseB left
  have hP0 : 0 < P := by linarith only [hP]
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hrb, hScaleB⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < rb at hrb
  change κ * rb^2 / 2 = (P^2)⁻¹ at hScaleB
  have hR : 0 < R := by dsimp only [R]; positivity
  have hScale : κ * R^2 / 2 = Q := by dsimp only [R, Q]; nlinarith only [hScaleB]
  have hSource := DB.rational_arbitrary_mask_far_phase_graph_bound (hv₁ := hv₁) (hMass₁ := hMass₁)
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA Z hZ.1 hZ.2.1 hZ.2.2 τ hτM hτB f g
  have hEqPhase : dysonRationalCoreFarGraphKernel x DB.graph t b Sa Z sb τ f g =
      radialFarParameterPhaseKernel x t b Z sb H f := by
    funext p
    dsimp only [dysonRationalCoreFarGraphKernel, radialFarParameterPhaseKernel, radialFarCountPhaseKernel, H]
    ring
  have hEqNative : K = radialFarParameterNativeKernel Sb H f := by
    funext p
    dsimp only [K, dysonNativeRationalCoreFarGraphKernel, radialFarParameterNativeKernel, radialFarCountNativeKernel, H]
    ring
  have hPI : IntegrableOn (radialFarParameterPhaseKernel x t b Z sb H f)
      (Icc (-ra) ra ×ˢ Ioi Q) (volume.prod volume) := hEqPhase ▸ hSource.1
  have hPB : (∫ p in Icc (-ra) ra ×ˢ Ioi Q, ‖radialFarParameterPhaseKernel x t b Z sb H f p‖ ∂volume.prod volume) ≤
      (10^33 : ℝ) * (Real.log P)^4 := hEqPhase ▸ hSource.2
  have hTransfer := radial_far_parameter_product_phase_transfer x ht hκ hR hScale b
    (finiteDysonPhase t b x sb) Sb hDiffB hUpperB hPhaseB Z sb left
    (radialFarArmPhaseBranch_agrees Sb hDiffB.continuous hκ hR left sb)
    (Icc (-ra) ra) measurableSet_Icc H f hPI
  rw [hEqNative]
  exact ⟨hTransfer.1, hTransfer.2.le.trans hPB⟩

/-- Helper: restrict an `IntegrableOn` bound from `Icc (-ra) ra ×ˢ radialFarArm (10 * rb) left`
to the finite intervals `Ioc (-ra) ra ×ˢ dysonFiniteRadialFarInterval (10 * rb) T left` and its swap. -/
theorem finite_ten_far_product_restrict_and_swap (ra rb T B : ℝ) (left : Bool) (K : ℝ × ℝ → ℂ)
    (hI : IntegrableOn K (Icc (-ra) ra ×ˢ radialFarArm (10 * rb) left) (volume.prod volume))
    (hB : (∫ p in Icc (-ra) ra ×ˢ radialFarArm (10 * rb) left, ‖K p‖ ∂volume.prod volume) ≤ B) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-ra) ra)
    let ν := (volume : Measure ℝ).restrict (dysonFiniteRadialFarInterval (10 * rb) T left)
    (Integrable K (μ.prod ν) ∧ (∫ p, ‖K p‖ ∂μ.prod ν) ≤ B) ∧
      (Integrable (fun p : ℝ × ℝ => K (p.2, p.1)) (ν.prod μ) ∧
        (∫ p, ‖K (p.2, p.1)‖ ∂ν.prod μ) ≤ B) := by
  intro μ ν
  have hSubAE : Ioc (-ra) ra ×ˢ dysonFiniteRadialFarInterval (10 * rb) T left ≤ᵐ[volume.prod volume]
      Icc (-ra) ra ×ˢ radialFarArm (10 * rb) left := by
    have hFarAE : dysonFiniteRadialFarInterval (10 * rb) T left ≤ᵐ[volume] radialFarArm (10 * rb) left := by
      cases left
      · exact Filter.Eventually.of_forall fun s hs => hs.1
      · have hNe : ∀ᵐ s : ℝ ∂volume, s ≠ -(10 * rb) := ae_iff.mpr (by simp)
        filter_upwards [hNe] with s hs hMem
        exact lt_of_le_of_ne hMem.2 hs
    have hCoreAE : Ioc (-ra) ra ≤ᵐ[volume] Icc (-ra) ra :=
      Filter.Eventually.of_forall fun _ hs => ⟨hs.1.le, hs.2⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCoreAE,
      Measure.quasiMeasurePreserving_snd.ae hFarAE] with p hp1 hp2 hp
    exact ⟨hp1 hp.1, hp2 hp.2⟩
  have hSmallI : IntegrableOn K (Ioc (-ra) ra ×ˢ dysonFiniteRadialFarInterval (10 * rb) T left) (volume.prod volume) :=
    hI.mono_set_ae hSubAE
  have hSmallB := (setIntegral_mono_set hI.norm (ae_of_all _ fun p => norm_nonneg (K p)) hSubAE).trans hB
  have hKI : Integrable K (μ.prod ν) := by simpa only [μ, ν, IntegrableOn, Measure.prod_restrict] using hSmallI
  have hKB : (∫ p, ‖K p‖ ∂μ.prod ν) ≤ B := by simpa only [μ, ν, Measure.prod_restrict] using hSmallB
  exact ⟨⟨hKI, hKB⟩, ⟨hKI.swap, (integral_prod_swap (fun p => ‖K p‖)).le.trans hKB⟩⟩

end
end AggarwalHuang


