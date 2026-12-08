import AggarwalHuang.DysonDescentTwoPolePhaseTransfer

/-! # Repeated-pole descent transfer with an independent Gaussian observation -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

def dysonDescentColoredTwoPolePhaseIntegrand {n : ℕ} (x : Fin n → ℝ) (t a Ecolor : ℝ)
    (W : C(Ioi (0:ℝ),ℂ)) (s z₁ z₂ : ℂ) (q : ℝ) : ℂ :=
  let w := positiveCurveExtension W s q;
  -(deriv (finiteDysonPhase t a x) w)⁻¹*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Ecolor w/((w-z₁)*(w-z₂)))

theorem dyson_descent_colored_doublePole_phase_transfer {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (Ecolor : ℝ) (WH WL : C(Ioi (0:ℝ),ℂ))
    (hHU : ∀ q, 0 < (WH q).im)
    (hHP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (WH q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHHeight : Tendsto (fun q => (WH q).im) atTop atTop)
    (hLU : ∀ q, 0 < (WL q).im)
    (hLP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (WL q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hLJ : ∀ q, t⁻¹ < dysonHeightMass x (WL q).re (WL q).im)
    (hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0))
    (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y, |(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y))
    (hVelReflect : ∀ y, 0 < y → G.velocity (-y) = -conj (G.velocity y))
    (z : ℂ) (hAvoid : (G.path z.im).re ≠ z.re) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    IntegrableOn (dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WH (stieltjesSpectralPoint u v) z z) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WL (stieltjesSpectralPoint u v) z z) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WH (stieltjesSpectralPoint u v) (conj z) (conj z)) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WL (stieltjesSpectralPoint u v) (conj z) (conj z)) (Ioi (0:ℝ)) ∧
    (∫ y, G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      Ecolor (G.path y)/((G.path y-z)*(G.path y-z)))) =
      ((∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WH (stieltjesSpectralPoint u v) z z q)-
        (∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WL (stieltjesSpectralPoint u v) z z q))-
      conj ((∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WH (stieltjesSpectralPoint u v) (conj z) (conj z) q)-
        (∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WL (stieltjesSpectralPoint u v) (conj z) (conj z) q)) := by
  intro DH DL s hHighPath hLowPath
  let E := dysonGraphEdge t x u v
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Ecolor
  let K (p₁ p₂ : ℂ) (y : ℝ) := G.velocity y*(F (G.path y)/((G.path y-p₁)*(G.path y-p₂)))
  have hTransfer (p₁ p₂ : ℂ) (hI : Integrable (K p₁ p₂)) :
      IntegrableOn (dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WH (stieltjesSpectralPoint u v) p₁ p₂) (Ioi (0:ℝ)) ∧
      IntegrableOn (dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WL (stieltjesSpectralPoint u v) p₁ p₂) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), K p₁ p₂ y) =
        (∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WH (stieltjesSpectralPoint u v) p₁ p₂ q)-
          (∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WL (stieltjesSpectralPoint u v) p₁ p₂ q) := by
    let f := fun w : ℂ => F w/((w-p₁)*(w-p₂))
    have hHigh := G.integrable_and_integral_positiveHeight_phase WH DH.1 DH.2.1 hHHeight s
      (fun q => -(deriv (finiteDysonPhase t E x) (positiveCurveExtension WH s q))⁻¹)
      DH.2.2.2.1 DH.2.2.2.2 hHighPath f hI.integrableOn
    have hLow := G.integrable_and_integral_lowerHeight_phase WL DL.1 DL.2.1 hLHeight s
      (fun q => -(deriv (finiteDysonPhase t E x) (positiveCurveExtension WL s q))⁻¹)
      DL.2.2.2.1 DL.2.2.2.2 hLowPath f hI.integrableOn
    refine ⟨hHigh.1,hLow.1,?_⟩
    have hSplit := integral_Ioi_zero_eq_low_add_high hv hI
    change (∫ y in Ioi (0:ℝ), K p₁ p₂ y) = _ at hSplit
    rw [hLow.2,hHigh.2] at hSplit
    exact hSplit.trans (by
      change -(∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WL (stieltjesSpectralPoint u v) p₁ p₂ q)+
          (∫ q in Ioi (0:ℝ), dysonDescentColoredTwoPolePhaseIntegrand x t (dysonGraphEdge t x u v) Ecolor WH (stieltjesSpectralPoint u v) p₁ p₂ q) = _
      ring)
  have hI : Integrable (K z z) := by
    simpa only [K,pow_two] using G.integrable_gaussian_div_pole hBound hVel hM
      (dysonStartingPolynomial x) ht Ecolor z hAvoid 2
  have hAvoidStar (z : ℂ) (hAvoid : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,Complex.conj_re,hReflect] using hAvoid
  have hIStar : Integrable (K (conj z) (conj z)) := by
    simpa only [K,pow_two] using G.integrable_gaussian_div_pole hBound hVel hM
      (dysonStartingPolynomial x) ht Ecolor (conj z) (hAvoidStar z hAvoid) 2
  have hPos := hTransfer z z hI
  have hPosStar := hTransfer (conj z) (conj z) hIStar
  have hNeg : (∫ y in Iic (0:ℝ), K z z y) =
      -conj (∫ y in Ioi (0:ℝ), K (conj z) (conj z) y) := by
    calc
      _ = ∫ y in Ioi (0:ℝ), K z z (-y) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (K z z)).symm
      _ = ∫ y in Ioi (0:ℝ), -conj (K (conj z) (conj z) y) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only [K]
        rw [hVelReflect y hy,hReflect,show F (conj (G.path y)) = conj (F (G.path y)) from
          gaussianInverseHeatIntegrand_dyson_conj x t Ecolor (G.path y)]
        simp only [map_mul,map_div₀,map_sub,Complex.conj_conj]
        ring
      _ = _ := by rw [integral_neg,integral_conj]
  refine ⟨hPos.1,hPos.2.1,hPosStar.1,hPosStar.2.1,?_⟩
  have hSplit := (integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hI).symm
  rw [compl_Ioi,hNeg,hPos.2.2,hPosStar.2.2] at hSplit
  exact hSplit.trans (by ring)


end
end AggarwalHuang
