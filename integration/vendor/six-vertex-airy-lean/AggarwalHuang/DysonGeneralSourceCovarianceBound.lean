import AggarwalHuang.DysonOneSidedOwnCutCoreFarBound
import AggarwalHuang.DysonDiagonalFarCornersBound
import AggarwalHuang.DysonSourceCovarianceCoreBoundReduction
import AggarwalHuang.DysonBandOrientedRadialAscent
import AggarwalHuang.DysonCofinalCapSeparation

/-! # Unconditional general-source Dyson count covariance bound

Combines:
- `exists_dyson_source_covariance_mixed_core_uncapping`,
- `eventually_dyson_capped_combined_covariance_graph_bound_of_uniform_radial_data`,
- `eventually_dyson_capped_combined_covariance_residue_norm_bound`,
- `eventually_dyson_four_far_corners_bound_of_distinct_caps` (`(0,0)+(2,2)+(0,2)+(2,0)`),
- `eventually_dyson_five_central_mixed_cells_bound` (`(1,1)+(0,1)+(2,1)+(1,0)+(1,2)`),
- `frequently_distinct_dyson_radial_cap_coordinates`,
to discharge the general-source covariance bound unconditionally with zero analytic premises.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Every global oriented radial ascent stays strictly right of its own descent graph on `(0, ∞)`
and strictly left of it on `(-∞, 0)`. -/
theorem dyson_oriented_radial_ascent_own_graph_side {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S : ℝ → ℂ) (hCont : Continuous S) (hZero : S 0 = stieltjesSpectralPoint u v)
    (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) :
    ∀ r : ℝ, (D.graph.path (S r).im).re < (S r).re ↔ 0 < r := by
  let f : ℝ → ℝ := fun r => (S r).re - (D.graph.path (S r).im).re
  have hfCont : Continuous f :=
    (Complex.continuous_re.comp hCont).sub
      (Complex.continuous_re.comp (D.graph.continuous_path.comp (Complex.continuous_im.comp hCont)))
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hfNe {r : ℝ} (hr : r ≠ 0) : f r ≠ 0 := by
    intro h0
    have hRe : (D.graph.path (S r).im).re = (S r).re := by dsimp only [f] at h0; linarith only [h0]
    have hPt : D.graph.path (S r).im = S r := Complex.ext hRe (D.graph.im_path (S r).im)
    have hPh := (D.phase (S r).im (hUpper r)).2
    rw [hPt, hPhase r] at hPh
    simp only [Complex.add_re, Complex.ofReal_re] at hPh
    have hPos : 0 < ‖dysonSaddleHessian x u v‖ * r ^ 2 / 2 := by positivity
    linarith only [hPh, hPos]
  have hfPos (r : ℝ) (hr : 0 < r) : 0 < f r := by
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((hRight.eventually_gt_atTop D.realBound).and (eventually_gt_atTop r))
    have hPosR : 0 < f R := by
      have h1 := (abs_le.mp (D.bounded_re (S R).im)).2
      have h2 := (hR R le_rfl).1
      dsimp only [f]; linarith only [h1, h2]
    by_contra hLe; push_neg at hLe
    have hLt : f r < 0 := lt_of_le_of_ne hLe (hfNe hr.ne')
    have hMem : (0 : ℝ) ∈ Icc (f r) (f R) := ⟨hLt.le, hPosR.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (hR R le_rfl).2.le hfCont.continuousOn hMem
    exact hfNe (hr.trans_le hc.1).ne' hfc
  have hfNeg (r : ℝ) (hr : r < 0) : f r < 0 := by
    obtain ⟨L, hL⟩ := eventually_atBot.mp ((hLeft.eventually_lt_atBot (-D.realBound)).and (eventually_lt_atBot r))
    have hNegL : f L < 0 := by
      have h1 := (abs_le.mp (D.bounded_re (S L).im)).1
      have h2 := (hL L le_rfl).1
      dsimp only [f]; linarith only [h1, h2]
    by_contra hGe; push_neg at hGe
    have hGt : 0 < f r := lt_of_le_of_ne hGe (hfNe hr.ne).symm
    have hMem : (0 : ℝ) ∈ Icc (f L) (f r) := ⟨hNegL.le, hGt.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (hL L le_rfl).2.le hfCont.continuousOn hMem
    exact hfNe (hc.2.trans_lt hr).ne hfc
  intro r
  constructor
  · intro h
    by_contra hLe; push_neg at hLe
    rcases lt_or_eq_of_le hLe with hr | rfl
    · have hN := hfNeg r hr; dsimp only [f] at hN; linarith only [h, hN]
    · rw [hZero, stieltjesSpectralPoint_im, D.at_saddle] at h
      exact lt_irrefl _ h
  · intro hr
    have hP := hfPos r hr; dsimp only [f] at hP; linarith only [hP]

/-- Unconditional general-source Dyson count covariance bound for narrow half-quantile shifts. -/
theorem dyson_source_covariance_bound_unconditional {m : ℕ}
    (x : Fin (m + 1) → ℝ) (hx : StrictMono x) {t u v ua va ub vb A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2))
    (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va = t⁻¹) (hMassb : dysonHeightMass x ub vb = t⁻¹)
    (hP : 8000000 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (ha : |dysonGraphEdge t x ua va - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hb : |dysonGraphEdge t x ub vb - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hShift : |dysonGraphEdge t x ua va - dysonGraphEdge t x ub vb| = (10000 * P ^ 10)⁻¹)
    (hA : 0 ≤ A) (hAP : A ≤ P)
    (haCap : |dysonGraphEdge t x ua va| ≤ P) (hbCap : |dysonGraphEdge t x ub vb| ≤ P)
    (hSource : ∀ i, |x i| ≤ A) :
    |covariance (fun y => (gueCountAbove (dysonGraphEdge t x ua va) y : ℝ))
      (fun y => (gueCountAbove (dysonGraphEdge t x ub vb) y : ℝ)) (dysonMotionMeasure t ⟨x, hx.monotone⟩)| ≤
      (2 * 10 ^ 41 : ℝ) * (Real.log P) ^ 8 := by
  let a := dysonGraphEdge t x ua va
  let b := dysonGraphEdge t x ub vb
  let ra := dysonResidueRadialCutoff x ua va P
  let rb := dysonResidueRadialCutoff x ub vb P
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hra := (dysonResidueRadialCutoff_properties x ua hva hP0).1
  have hrb := (dysonResidueRadialCutoff_properties x ub hvb hP0).1
  change 0 < ra at hra; change 0 < rb at hrb
  have hStrict : b < a := by
    apply lt_of_le_of_ne hab
    intro he
    have hEq : dysonGraphEdge t x ua va = dysonGraphEdge t x ub vb := he.symm
    rw [hEq, sub_self, abs_zero] at hShift
    exact (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hP0 10))).ne' hShift.symm
  obtain ⟨DA, DB, hGraph, hUncap⟩ := exists_dyson_source_covariance_mixed_core_uncapping x hx ht hv hMass k hHalf
    hva hvb hMassa hMassb hP' hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
  obtain ⟨hBandb, hBanda, hCentersRaw⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP1 hN hInv hab hb ha
  have hCenters : ‖stieltjesSpectralPoint ub vb - stieltjesSpectralPoint ua va‖ ≤ 8 * P * |a - b| := by
    simpa only [norm_sub_rev, abs_sub_comm] using hCentersRaw
  obtain ⟨Sa, hDa, hDCa, hZa, hUa, hPa, hRighta, hLefta, -⟩ :=
    exists_dyson_band_global_oriented_radial_ascent x ht hva hMassa k (hBanda.trans_lt (by norm_num))
  obtain ⟨Sb, hDb, hDCb, hZb, hUb, hPb, hRightb, hLeftb, -⟩ :=
    exists_dyson_band_global_oriented_radial_ascent x ht hvb hMassb k (hBandb.trans_lt (by norm_num))
  have hOwnA := dyson_oriented_radial_ascent_own_graph_side DA Sa hDa.continuous hZa hUa hPa hRighta hLefta
  have hOwnB := dyson_oriented_radial_ascent_own_graph_side DB Sb hDb.continuous hZb hUb hPb hRightb hLeftb
  obtain ⟨cL, cR, hLines, hCaps, hError⟩ := hUncap Sa Sb hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb
    hLefta hRighta hLeftb hRightb hOwnA hOwnB
  have hRR := eventually_dyson_capped_combined_covariance_residue_norm_bound x ht hva hvb hMassa hMassb
    k k hBanda hBandb hP' hN hTime hInv hA hAP hSource haCap hbCap hShift
    Sa Sb hDa hDb hUa hUb hZb hPa hPb DA.graph DB.graph DA.bounded_re DB.bounded_re DA.phase DB.phase
    hRighta hLefta hZa DA.at_saddle DB.at_saddle hOwnA hOwnB hCenters hDCa hab hDCb hRightb hLeftb
    (fun y => by simpa only [Complex.conj_re] using congrArg Complex.re (DA.reflection y))
    (fun y => by simpa only [Complex.conj_re] using congrArg Complex.re (DB.reflection y))
  have hGG := eventually_dyson_capped_combined_covariance_graph_bound_of_uniform_radial_data x ht hva hvb hMassa hMassb
    DA DB hGraph hStrict.ne' hSource Sb Sa hDb hDCb hDa hDCa hZb hZa hUb hUa hPb hPa
  have hCorners := eventually_dyson_four_far_corners_bound_of_distinct_caps x hx ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
    DA DB Sa Sb hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb hOwnA hOwnB cL cR hLines
  have hFive := eventually_dyson_five_central_mixed_cells_bound DA DB u v hv hMass k hHalf ha hb
    k k hBanda hBandb hP' hN hTime hInv hA hAP hSource haCap hbCap hShift hStrict hCenters
    Sa hDa hDCa hZa hUa hPa hOwnA hRighta hLefta
    Sb hDb hDCb hZb hUb hPb hOwnB hRightb hLeftb cL cR hLines
  have hFreq := frequently_distinct_dyson_radial_cap_coordinates x ht hva hvb hMassa hMassb hStrict.ne'
    Sa Sb hDa.continuous hDb.continuous hZa hZb hUa hUb hPa hPb
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hL48 : (Real.log P) ^ 4 ≤ (Real.log P) ^ 8 := pow_le_pow_right₀ hLog (by norm_num)
  have hL68 : (Real.log P) ^ 6 ≤ (Real.log P) ^ 8 := pow_le_pow_right₀ hLog (by norm_num)
  have hL8 : 1 ≤ (Real.log P) ^ 8 := one_le_pow₀ hLog
  apply le_of_forall_pos_le_add
  intro ε hε
  have hEv : ∀ᶠ T : ℝ in atTop,
      max ra rb ≤ T ∧
      Nonempty (DysonCappedCombinedCovarianceData x DA.graph DB.graph t a b (cR T) (cL T) T
        Sb Sa hDb hDCb hDa hDCa) ∧
      (∀ C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t a b (cR T) (cL T) T
        Sb Sa hDb hDCb hDa hDCa, ‖C.uncappingError hx‖ < ε) ∧
      (∀ (cL' cR' : ℝ) (C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t a b cR' cL' T
        Sb Sa hDb hDCb hDa hDCa),
        ‖C.first.integral (fun z => C.second.integral (dysonGraphTwoPoleOuterKernel x t a b DA.graph DB.graph z))‖ ≤
          4 * ((1024 * (10 : ℝ) ^ 36) * (Real.log P) ^ 8 + 1)) ∧
      (∀ (cL' cR' : ℝ) (C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t a b cR' cL' T
        Sb Sa hDb hDCb hDa hDCa),
        ‖C.first.integral (fun z => C.second.integral (dysonNormalizedFullResidueKernel x DA.graph DB.graph t a b cR' cL' z))‖ ≤
          1000000000000000000 * (Real.log P) ^ 4) ∧
      ((Sa (-T)).re ≠ (Sb (-T)).re → (Sa T).re ≠ (Sb T).re →
        let B₁ := dysonRadialThreeBlocks Sb hDb hDCb rb T
        let B₂ := dysonRadialThreeBlocks Sa hDa hDCa ra T
        let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
        ‖dysonCovarianceOuterPrefactor t *
          (nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F +
           nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F +
           nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 2) F +
           nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 0) F)‖ ≤
          (2 * 10 ^ 37 : ℝ) * (Real.log P) ^ 6) ∧
      (∀ C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t a b (cR T) (cL T) T
        Sb Sa hDb hDCb hDa hDCa,
        let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
        let Center := nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDb hDCb (-rb) rb)
          (c1DysonContourArc Sa hDa hDCa (-ra) ra) F
        let Original := dysonFourOneSidedIntegralSum Sb Sa hDb hDCb hDa hDCa ra rb T (fun _ _ => F)
        ‖dysonCovarianceOuterPrefactor t * (Center + Original)‖ ≤ (5 * 10 ^ 34 : ℝ) * (Real.log P) ^ 8) := by
    filter_upwards [eventually_ge_atTop (max ra rb), hCaps, hError ε hε, hGG, hRR, hCorners, hFive]
      with T hTMax hCap hErr hG hR hCorn hFiv
    exact ⟨hTMax, hCap, hErr, fun cL' cR' C => (hG cL' cR' C).2.2,
      fun cL' cR' C => (hR cL' cR' C).2.2.1, hCorn, hFiv⟩
  obtain ⟨T, ⟨hDistL, hDistR⟩, hTMax, ⟨C⟩, hErr, hG, hR, hCorn, hFiv⟩ := (hFreq.and_eventually hEv).exists
  have hTa : ra ≤ T := (le_max_left ra rb).trans hTMax
  have hTb : rb ≤ T := (le_max_right ra rb).trans hTMax
  have hGraphBound := C.scaled_graph_product_integral_bound ht (hG (cL T) (cR T) C)
  have hResidueBound := C.scaled_residue_integral_bound ht (hR (cL T) (cR T) C)
  have hNine := (C.mixed_radial_core_eq_four_nine hra.le hrb.le hTa hTb).2
  let B₁ := dysonRadialThreeBlocks Sb hDb hDCb rb T
  let B₂ := dysonRadialThreeBlocks Sa hDa hDCa ra T
  let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
  let Center := nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDb hDCb (-rb) rb)
    (c1DysonContourArc Sa hDa hDCa (-ra) ra) F
  let Original := dysonFourOneSidedIntegralSum Sb Sa hDb hDCb hDa hDCa ra rb T (fun _ _ => F)
  let Corners := nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F +
    nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F +
    nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 2) F +
    nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 0) F
  have hMixedSplit : dysonScaledMixedRadialCore x DA.graph DB.graph t a b (cR T) (cL T) T
      Sb Sa hDb hDCb hDa hDCa =
      dysonCovarianceOuterPrefactor t * (Center + Original) +
      dysonCovarianceOuterPrefactor t * Corners := by
    unfold dysonScaledMixedRadialCore
    rw [hNine, ← mul_add]
    refine congrArg (fun z : ℂ => dysonCovarianceOuterPrefactor t * z) ?_
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Center, Original, Corners, dysonFourOneSidedIntegralSum,
      B₁, B₂, dysonRadialThreeBlocks, threePieceIntervalLower, threePieceIntervalUpper,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, F]
    ring
  have hMixedBound : ‖dysonScaledMixedRadialCore x DA.graph DB.graph t a b (cR T) (cL T) T
      Sb Sa hDb hDCb hDa hDCa‖ ≤ (5 * 10 ^ 34 + 2 * 10 ^ 37 : ℝ) * (Real.log P) ^ 8 := by
    rw [hMixedSplit]
    have h1 := hFiv C
    have h2 := hCorn hDistL hDistR
    exact (norm_add_le _ _).trans (by nlinarith only [h1, h2, hL68, hL8])
  let Cov := (covariance (fun y => (gueCountAbove a y : ℝ))
    (fun y => (gueCountAbove b y : ℝ)) (dysonMotionMeasure t ⟨x, hx.monotone⟩) : ℝ)
  let Gterm := dysonCovarianceOuterPrefactor t * C.first.integral (fun z => C.second.integral
    (dysonCovarianceGraphGraphOuterKernel x DA.graph DB.graph t a b z))
  let Rterm := dysonCovarianceOuterPrefactor t * C.first.integral (fun z => C.second.integral
    (dysonCovarianceResidueOuterKernel x DA.graph DB.graph t a b (cR T) (cL T) z))
  let Mterm := dysonScaledMixedRadialCore x DA.graph DB.graph t a b (cR T) (cL T) T
    Sb Sa hDb hDCb hDa hDCa
  have hDecomp : (Cov : ℂ) = ((C.uncappingError hx + Gterm) + Rterm) + Mterm := by
    dsimp only [Cov, Gterm, Rterm, Mterm, dysonScaledMixedRadialCore,
      DysonCappedCombinedCovarianceData.uncappingError, dysonCovarianceOuterPrefactor]
    ring
  have hNorm : |Cov| ≤ ‖C.uncappingError hx‖ + ‖Gterm‖ + ‖Rterm‖ + ‖Mterm‖ := by
    calc
      |Cov| = ‖(Cov : ℂ)‖ := by simp only [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((C.uncappingError hx + Gterm) + Rterm) + Mterm‖ := congrArg norm hDecomp
      _ ≤ (‖C.uncappingError hx + Gterm‖ + ‖Rterm‖) + ‖Mterm‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (‖C.uncappingError hx‖ + ‖Gterm‖ + ‖Rterm‖) + ‖Mterm‖ :=
        add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
  have hE := hErr C
  change ‖Gterm‖ ≤ _ at hGraphBound
  change ‖Rterm‖ ≤ _ at hResidueBound
  change ‖Mterm‖ ≤ _ at hMixedBound
  change |Cov| ≤ _
  nlinarith only [hNorm, hE, hGraphBound, hResidueBound, hMixedBound, hL48, hL8]

end
end AggarwalHuang
