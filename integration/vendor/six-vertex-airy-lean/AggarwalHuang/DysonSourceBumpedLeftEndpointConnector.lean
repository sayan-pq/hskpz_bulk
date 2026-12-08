import AggarwalHuang.DysonMorseBumpedLeftTubeConnector
import AggarwalHuang.DysonNeighborLeftEndpointDefect
import AggarwalHuang.AffineInversePathSource
import AggarwalHuang.DysonMorseNegativeCoordinate
import AggarwalHuang.DysonSteepDirectionComponents

/-! # Actual source data construct a short left-side connector retaining physical chart membership -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem exists_dyson_source_bumped_left_endpoint_connector {m : ℕ}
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
          (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im) := by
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
  obtain ⟨U,hU₀,hU₁,-,hTube,hLength,hAvoid⟩ := exists_dysonMorse_bumped_left_tube_connector
    x ht hv₁ hMass₁ hr hSmall G hG hSrc hTarget hc hDirection hProj₁ hzNorm GA hGA
      (by simpa only [Complex.ofReal_neg] using hStart')
  have hInv : G.symm (z*c)=w := by
    dsimp only [z]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hc];norm_num)),←hG]
    exact G.left_inv hwSource
  exact ⟨c,U,hc,hcRe,hDirection,
    (by simpa only [Complex.ofReal_neg] using hU₀.trans (by simpa only [Complex.ofReal_neg] using hOwn.symm)),
    hU₁.trans hInv,hTube,hLength,fun q hq => (hAvoid q hq).2⟩

end
end AggarwalHuang
