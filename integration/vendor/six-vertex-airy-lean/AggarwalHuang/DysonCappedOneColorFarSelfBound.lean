import AggarwalHuang.DysonCappedLeftSelfPairBound
import AggarwalHuang.DysonCappedBranchFarSelfSourceBound
import AggarwalHuang.DysonRadialSourceReversal
import AggarwalHuang.DysonArcAeReversalTransport
import AggarwalHuang.DysonRightGraphCountFourEndpointPolarization

/-! # Complete source logarithmic bound for one-color far self-pairs and branch corrections -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 5000000

theorem DysonDescentGraphPhaseData.eventually_capped_right_self_pair_bound {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u v A P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im -
      Real.pi * ((k : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hZero : S 0 = stieltjesSpectralPoint u v) (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * p^2 / 2 : ℝ) : ℂ))
    (hOwn : ∀ p, (D.graph.path (S p).im).re < (S p).re ↔ 0 < p)
    (hRight : Tendsto (fun p => (S p).re) atTop atTop) :
    let r := dysonResidueRadialCutoff x u v P
    let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph
    ∀ᶠ T : ℝ in atTop,
      ∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
        ‖nativeReflectedDividedDifferencePair C.rightArc C.rightArc H‖ ≤
          (2 * 10^36 : ℝ) * (Real.log P)^6 := by
  intro r H
  let Sm := fun p => -conj (S (-p))
  obtain ⟨hSm, hSmD, hSm0, hSmU, hSmP, hSmC, hSmL⟩ :=
    D.negConj_reversed_radial_data S hS hSD hZero hUpper hPhase hOwn hRight
  have hBandN := dyson_saddle_quarter_band_neg_source x ht hv hMass hX k hBand
  have hrN : dysonResidueRadialCutoff (fun i => -x i) (-u) v P = r := by
    dsimp only [dysonResidueRadialCutoff, r]
    rw [dysonSaddleHessian_neg_source, Complex.norm_conj]
  have hXn (i : Fin (m+1)) : |(-x i)| ≤ A := by simpa only [abs_neg] using hX i
  have hEn : |dysonGraphEdge t (fun i => -x i) (-u) v| ≤ P := by
    simpa only [dysonGraphEdge_neg_source, abs_neg] using hE
  have hBase := D.negConj.eventually_capped_left_self_pair_bound
    ((m + 1) - (k + 1)) hBandN hP hN hT hInv hA hAP hXn hEn
    Sm hSm hSmD hSm0 hSmU hSmP hSmC hSmL
  dsimp only at hBase
  rw [hrN] at hBase
  simp only [dysonGraphEdge_neg_source, DysonDescentGraphPhaseData.negConj_graph] at hBase
  filter_upwards [hBase] with T hBaseT
  intro G C
  obtain ⟨Cm, hLM, hRM⟩ := DysonRealCappedFarArcPair.exists_negConj_reversed S hS hSD C
  obtain ⟨hIntL, hIntLC, _, _⟩ := C.integrals_negConj_reversed hS Cm hLM hRM
  let HN := dysonGraphCountIntegrand (fun i => -x i) t (-(dysonGraphEdge t x u v)) D.graph.negConj
  have hOrd : r ≤ T + 1 := by linarith only [C.order]
  have hSep : ∀ z ∈ C.rightArc.path '' Icc r (T + 1), (D.graph.path z.im).re ≠ z.re := by
    rintro z ⟨q, hq, rfl⟩
    exact (C.right_data q hq).2.2.ne
  have hEqRev : nativeReflectedDividedDifferencePair Cm.leftArc Cm.leftArc HN =
      nativeReflectedDividedDifferencePair C.rightArc.negConj C.rightArc.negConj HN :=
    nativeReflectedDividedDifferencePair_eq_of_negative_integrals
      Cm.leftArc Cm.leftArc C.rightArc.negConj C.rightArc.negConj hIntL hIntLC hIntL hIntLC HN
  have hMirror := nativeReflectedDividedDifferencePair_negConj_graphCount x ht
    (dysonGraphEdge t x u v) D.graph D.bounded_re D.velocity_measurable D.velocity_bound D.reflection
    hOrd hOrd C.rightArc C.rightArc hSep hSep
  have hBound := hBaseT G.negConj Cm
  rw [hEqRev, hMirror, Complex.norm_conj] at hBound
  exact hBound

theorem DysonDescentGraphPhaseData.eventually_capped_one_color_far_self_remainder_bound {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u v A P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im -
      Real.pi * ((k : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hZero : S 0 = stieltjesSpectralPoint u v) (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * p^2 / 2 : ℝ) : ℂ))
    (hOwn : ∀ p, (D.graph.path (S p).im).re < (S p).re ↔ 0 < p)
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot)
    (hRight : Tendsto (fun p => (S p).re) atTop atTop) :
    let r := dysonResidueRadialCutoff x u v P
    ∀ᶠ T : ℝ in atTop,
      ∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
        ‖dysonCappedOneColorFarSelfRemainder x t (dysonGraphEdge t x u v) D.graph C‖ ≤
          (4 * 10^36 : ℝ) * (Real.log P)^6 := by
  intro r
  have hL := D.eventually_capped_left_self_pair_bound k hBand hP hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwn hLeft
  have hR := D.eventually_capped_right_self_pair_bound k hBand hP hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwn hRight
  filter_upwards [hL, hR] with T hLT hRT G C
  unfold dysonCappedOneColorFarSelfRemainder
  exact (norm_sub_le _ _).trans (by linarith only [hLT G C, hRT G C])

theorem eventually_dyson_capped_covariance_branch_correction_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k : ℝ) + 1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k : ℝ) + 1/2)| ≤ 1/4)
    (hP : 8000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (hZero₁ : S₁ 0 = stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0 = stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ p, 0 < (S₁ p).im) (hUpper₂ : ∀ p, 0 < (S₂ p).im)
    (hPhase₁ : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * p^2 / 2 : ℝ) : ℂ))
    (hPhase₂ : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * p^2 / 2 : ℝ) : ℂ))
    (hOwn₁ : ∀ p, (D₁.graph.path (S₁ p).im).re < (S₁ p).re ↔ 0 < p)
    (hOwn₂ : ∀ p, (D₂.graph.path (S₂ p).im).re < (S₂ p).re ↔ 0 < p)
    {A : ℝ} (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hLeft₁ : Tendsto (fun p => (S₁ p).re) atBot atBot)
    (hLeft₂ : Tendsto (fun p => (S₂ p).re) atBot atBot)
    (hRight₁ : Tendsto (fun p => (S₁ p).re) atTop atTop)
    (hRight₂ : Tendsto (fun p => (S₂ p).re) atTop atTop) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,
      ∀ (C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ cL cR : ℝ,
      DysonCommonCappedResidueWindow x S₁ S₂ D₁.graph D₂.graph r₁ r₂ T P cL cR C₁ C₂ →
      (S₁ (-T)).re ≠ (S₂ (-T)).re → (S₁ T).re ≠ (S₂ T).re →
      ‖((((2 * Real.pi * t : ℝ) : ℂ)⁻¹ * (2 * Real.pi * I : ℂ)⁻¹)^2) *
          dysonCappedCovarianceBranchCorrection x t a b D₁.graph D₂.graph C₁ C₂‖ ≤
        (10^37 : ℝ) * (Real.log P)^6 := by
  intro r₁ r₂ a b
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P :=
    (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog56 : (Real.log P)^5 ≤ (Real.log P)^6 := by
    have h := mul_le_mul_of_nonneg_left hLog (pow_nonneg (zero_le_one.trans hLog) 5)
    simpa only [mul_one, ← pow_succ] using h
  have hBranch := eventually_dyson_capped_branch_far_self_source_bound x hx ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hSD₁ hS₂ hSD₂
    hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb
    hLeft₁ hLeft₂ hRight₁ hRight₂
  have hRem₁ := D₁.eventually_capped_one_color_far_self_remainder_bound k hBand₁ hP' hN hT hInv
    hA hAP hX ha S₁ hS₁ hSD₁ hZero₁ hUpper₁ hPhase₁ hOwn₁ hLeft₁ hRight₁
  have hRem₂ := D₂.eventually_capped_one_color_far_self_remainder_bound k hBand₂ hP' hN hT hInv
    hA hAP hX hb S₂ hS₂ hSD₂ hZero₂ hUpper₂ hPhase₂ hOwn₂ hLeft₂ hRight₂
  have hCoeff : ‖-I / (16 * (Real.pi : ℂ)^3)‖ ≤ 1 := by
    have hPi1 : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
    have hCube : 1 ≤ Real.pi^3 := one_le_pow₀ hPi1
    have hDen : 1 ≤ 16 * Real.pi^3 := by linarith only [hCube]
    simpa only [norm_div, norm_neg, Complex.norm_I, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] using
      (div_le_one (by positivity : 0 < 16 * Real.pi^3)).mpr hDen
  filter_upwards [hBranch, hRem₁, hRem₂] with T hBr hR₁ hR₂
  intro C₁ C₂ cL cR W hDL hDR
  have hDiff := hBr C₁ C₂ cL cR W hDL hDR
  have hSum : ‖(-I / (16 * (Real.pi : ℂ)^3)) *
      (dysonCappedOneColorFarSelfRemainder x t a D₁.graph C₁ +
        dysonCappedOneColorFarSelfRemainder x t b D₂.graph C₂)‖ ≤ (8 * 10^36 : ℝ) * (Real.log P)^6 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hCoeff).trans ?_
    exact (norm_add_le _ _).trans (by linarith only [hR₁ D₂.graph C₁, hR₂ D₁.graph C₂])
  have hTri := norm_add_le
    (((((2 * Real.pi * t : ℝ) : ℂ)⁻¹ * (2 * Real.pi * I : ℂ)⁻¹)^2) *
        dysonCappedCovarianceBranchCorrection x t a b D₁.graph D₂.graph C₁ C₂ -
      (-I / (16 * (Real.pi : ℂ)^3)) *
        (dysonCappedOneColorFarSelfRemainder x t a D₁.graph C₁ +
          dysonCappedOneColorFarSelfRemainder x t b D₂.graph C₂))
    ((-I / (16 * (Real.pi : ℂ)^3)) *
      (dysonCappedOneColorFarSelfRemainder x t a D₁.graph C₁ +
        dysonCappedOneColorFarSelfRemainder x t b D₂.graph C₂))
  rw [sub_add_cancel] at hTri
  have hLP60 : 0 ≤ (Real.log P)^6 := pow_nonneg (zero_le_one.trans hLog) 6
  nlinarith only [hTri, hDiff, hSum, hLog56, hLP60]

end
end AggarwalHuang
