import AggarwalHuang.DysonMorseBumpedLeftTubeConnector
import AggarwalHuang.DysonMorseBumpCommonLeft
import AggarwalHuang.DysonNeighborLeftEndpointDefect
import AggarwalHuang.AffineInversePathSource
import AggarwalHuang.DysonMorseNegativeCoordinate
import AggarwalHuang.DysonSteepDirectionComponents

/-! # Actual source data construct a bumped connector on the genuine common left domain -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem exists_dyson_source_bumped_common_left_endpoint_connector {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (GA GB : VerticalGraph)
    (hGASaddle : GA.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hGBSaddle : GB.path v₂=stieltjesSpectralPoint u₂ v₂)
    (hGA : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁)
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hOwnCut₁ : ∀ r,(GA.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(GB.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    ∃ (c : ℂ) (U : DysonContourArc 0 1),‖c‖=1 ∧ (1/2:ℝ) ≤ c.re ∧
      dysonSaddleHessian x u₁ v₁*c^2=(‖dysonSaddleHessian x u₁ v₁‖:ℂ) ∧
      U.path 0=S₁ (-r₁) ∧ U.path 1=S₂ (-r₂) ∧
      (∀ q ∈ Icc (0:ℝ) 1,U.path q ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) ∧
        0 < (U.path q).im ∧
        (U.path q).re < (GA.path (U.path q).im).re ∧
        (dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)/c).re ≤ -r₁/8 ∧
        ‖dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)‖ ≤ 2*r₁ ∧
        ‖U.velocity q‖ ≤ 8*r₁ ∧ ‖U.path q-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*r₁) ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*r₁ ∧
      (∀ q ∈ Ioo (0:ℝ) 1,
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (U.path q)).im ≠
          (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im) ∧
      (∀ q ∈ Icc (0:ℝ) 1,(U.path q).re < (GB.path (U.path q).im).re) := by
  intro r₁ r₂
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₁ hMass₁
  change G.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) at hSrc
  obtain ⟨_,c,-,hc,-,hDirection,-,-,hcRe⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u₁ v₁) (dysonSaddleHessian_re_pos x u₁ hv₁)
  obtain ⟨hr,hSmall,hOwn,hStart,hNorm₀,hProj₀⟩ := dyson_intrinsic_left_radial_endpoint_morse_data
    x ht hv₁ hMass₁ k₁ hBand₁ hP G hG hSrc hTarget hc hcRe hDirection
    GA hGASaddle hGA S₁ hS₁ hZero₁ hUpper₁ hPhase₁ hOwnCut₁
  simp only [Complex.ofReal_neg] at hOwn
  let w := S₂ (-r₂)
  obtain ⟨hwSource,hwLeft,hDefect⟩ := dyson_neighbor_left_radial_endpoint_small_square_defect
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv ha hb hShift hCenters
    G hG hSrc hc hDirection GB hGBSaddle hGB S₂ hS₂ hZero₂ hUpper₂ hPhase₂ hOwnCut₂
  have hwBall : w ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := hSrc ▸ hwSource
  have hDefect' : ‖(dysonSaddleMorseCoordinate x t u₁ v₁ w/c)^2-((r₁^2:ℝ):ℂ)‖ ≤ r₁^2/100 := by
    rw [←hG]
    simpa only [Complex.ofReal_pow] using hDefect
  obtain ⟨hProj₁,hNorm₁⟩ := dysonMorse_negative_coordinate_of_small_square_defect x ht hv₁ hMass₁
    hr hc hcRe hwBall hwLeft hDefect'
  have hStart' : (G.symm ((-r₁:ℂ)*c)).re < (GA.path (G.symm ((-r₁:ℂ)*c)).im).re := by
    rw [←hOwn]
    exact hStart
  let z := dysonSaddleMorseCoordinate x t u₁ v₁ w/c
  have hzNorm : ‖z‖ ≤ 2*r₁ := by
    dsimp only [z]
    rw [norm_div,hc,div_one]
    exact hNorm₁
  obtain ⟨U,hU₀,hU₁,hFormula,hTube,hLength,hAvoid⟩ := exists_dysonMorse_bumped_left_tube_connector
    x ht hv₁ hMass₁ hr hSmall G hG hSrc hTarget hc hDirection hProj₁ hzNorm GA hGA
      (by simpa only [Complex.ofReal_neg] using hStart')
  have hBack : G.symm (z*c)=w := by
    dsimp only [z]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hc];norm_num)),←hG]
    exact G.left_inv hwSource
  have hNegative : ‖z+(r₁:ℂ)‖ ≤ r₁/10 :=
    norm_add_radius_le_tenth_of_negative_square_root hr hProj₁ hDefect'
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₂ at hr₂
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hScale₂
  have hScale₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).2
  have hUpperH : ‖dysonSaddleHessian x u₁ v₁‖ ≤ 2*P :=
    (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hCentersSmall : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₁/100 :=
    polynomial_window_centers_le_phase_radius_div_hundred hP1 hr.le hUpperH hScale₁ hShift hCenters
  have hCoordinate (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)/c=morseTubeConvexSignedBump r₁ z q := by
    have hκ := (morseTubeConvexSignedBump_tube_bounds hr hProj₁ hzNorm).1 q hq
    have hArg : morseTubeConvexSignedBump r₁ z q*c ∈ G.target := hTarget (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_mul,hc,mul_one]
      exact hκ.2.1.trans hSmall)
    rw [←congrFun hG (U.path q),hFormula q hq]
    change G (G.symm (morseTubeConvexSignedBump r₁ z q*c))/c=morseTubeConvexSignedBump r₁ z q
    rw [G.right_inv hArg,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mp (by rw [hc];norm_num))]
  have hEndpoint : U.path 1=w := hU₁.trans hBack
  have hwNotRight : ¬(GB.path w.im).re < w.re := by
    intro h
    have hPos := (hOwnCut₂ (-r₂)).mp h
    linarith only [hPos,hr₂]
  have hwNe : w.re ≠ (GB.path w.im).re := by
    intro hEq
    have hPoint : GB.path w.im=w := Complex.ext hEq.symm (GB.im_path _)
    have hDesc := (hGB w.im (hUpper₂ (-r₂))).2
    rw [hPoint] at hDesc
    have hAsc := congrArg Complex.re (hPhase₂ (-r₂))
    simp only [Complex.add_re,Complex.ofReal_re,neg_sq,hScale₂] at hAsc
    have hε : 0 < (P^2)⁻¹ := by positivity
    change (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x w).re=
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re+(P^2)⁻¹ at hAsc
    linarith only [hDesc,hAsc,hε]
  have hwLeftGB : w.re < (GB.path w.im).re := by
    rcases lt_or_eq_of_le (le_of_not_gt hwNotRight) with h|h
    · exact h
    · exact False.elim (hwNe h)
  have hBoth := dysonMorse_bumped_connector_left_of_neighbor_graph x ht hv₁ hv₂ hMass₁ hMass₂ hr
    (show 8*r₁ ≤ v₁/400 by linarith only [hSmall]) hCentersSmall hc hDirection hNegative U
    (fun q hq => (hTube q hq).1) (fun q hq => (hTube q hq).2.1)
    (fun q hq => (hTube q hq).2.2.2.2.2.2) hCoordinate GB hGB
    (by simpa only [hEndpoint] using hwLeftGB)
  exact ⟨c,U,hc,hcRe,hDirection,
    (by simpa only [Complex.ofReal_neg] using hU₀.trans (by simpa only [Complex.ofReal_neg] using hOwn.symm)),
    hEndpoint,hTube,hLength,(fun q hq => (hAvoid q hq).2),hBoth⟩

end
end AggarwalHuang
