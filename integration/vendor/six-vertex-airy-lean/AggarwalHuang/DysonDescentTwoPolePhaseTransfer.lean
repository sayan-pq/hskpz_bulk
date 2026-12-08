import AggarwalHuang.HeightCurveGlobalIntegral
import AggarwalHuang.DysonHighDescentHeightArc
import AggarwalHuang.DysonLowDescentHeightArc
import AggarwalHuang.DysonVarianceTwoPoleDeformation
import AggarwalHuang.DysonCountConjugation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The actual whole descent two-pole integral in four phase pieces

Gaussian decay on the constructed bounded graph proves `L¹` first.
The genuine height Jacobian transfers this to the high and low sheets,
with the lower sheet's reversed orientation. Reflection gives the two
conjugate lower-half-plane pieces. No phase-integrability estimate is
an input.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000

def dysonDescentTwoPolePhaseIntegrand {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (W : C(Ioi (0:ℝ),ℂ)) (z₁ z₂ : ℂ) (q : ℝ) : ℂ :=
  let w := positiveCurveExtension W (stieltjesSpectralPoint u v) q;
  -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) w/
      ((w-z₁)*(w-z₂)))

theorem integral_Ioi_zero_eq_low_add_high {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {v : ℝ} (hv : 0 < v) {f : ℝ → V} (hf : Integrable f) :
    (∫ y in Ioi (0:ℝ), f y) = (∫ y in Ioo 0 v, f y)+(∫ y in Ioi v, f y) := by
  have hUnion : Ioc (0:ℝ) v ∪ Ioi v = Ioi 0 := by
    ext y
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hv.trans h
    · intro hy
      by_cases hyv : y ≤ v
      · exact Or.inl ⟨hy,hyv⟩
      · exact Or.inr (lt_of_not_ge hyv)
  have hDisj : Disjoint (Ioc (0:ℝ) v) (Ioi v) :=
    disjoint_left.mpr fun _ h₁ h₂ => h₂.not_ge h₁.2
  rw [←hUnion,setIntegral_union hDisj measurableSet_Ioi hf.integrableOn hf.integrableOn,
    integral_Ioc_eq_integral_Ioo]

theorem dyson_descent_twoPole_phase_transfer {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (WH WL : C(Ioi (0:ℝ),ℂ))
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
    (z₁ z₂ : ℂ) (hAvoid₁ : (G.path z₁.im).re ≠ z₁.re)
    (hAvoid₂ : (G.path z₂.im).re ≠ z₂.re) (h₁₂ : z₁ ≠ z₂) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    IntegrableOn (dysonDescentTwoPolePhaseIntegrand x t u v WH z₁ z₂) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentTwoPolePhaseIntegrand x t u v WL z₁ z₂) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentTwoPolePhaseIntegrand x t u v WH (conj z₁) (conj z₂)) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentTwoPolePhaseIntegrand x t u v WL (conj z₁) (conj z₂)) (Ioi (0:ℝ)) ∧
    (∫ y, G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v) (G.path y)/((G.path y-z₁)*(G.path y-z₂)))) =
      ((∫ q in Ioi (0:ℝ), dysonDescentTwoPolePhaseIntegrand x t u v WH z₁ z₂ q)-
        (∫ q in Ioi (0:ℝ), dysonDescentTwoPolePhaseIntegrand x t u v WL z₁ z₂ q))-
      conj ((∫ q in Ioi (0:ℝ), dysonDescentTwoPolePhaseIntegrand x t u v WH (conj z₁) (conj z₂) q)-
        (∫ q in Ioi (0:ℝ), dysonDescentTwoPolePhaseIntegrand x t u v WL (conj z₁) (conj z₂) q)) := by
  intro DH DL s hHighPath hLowPath
  let E := dysonGraphEdge t x u v
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let K (p₁ p₂ : ℂ) (y : ℝ) := G.velocity y*(F (G.path y)/((G.path y-p₁)*(G.path y-p₂)))
  have hTransfer (p₁ p₂ : ℂ) (hI : Integrable (K p₁ p₂)) :
      IntegrableOn (dysonDescentTwoPolePhaseIntegrand x t u v WH p₁ p₂) (Ioi (0:ℝ)) ∧
      IntegrableOn (dysonDescentTwoPolePhaseIntegrand x t u v WL p₁ p₂) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), K p₁ p₂ y) =
        (∫ q in Ioi (0:ℝ), dysonDescentTwoPolePhaseIntegrand x t u v WH p₁ p₂ q)-
          (∫ q in Ioi (0:ℝ), dysonDescentTwoPolePhaseIntegrand x t u v WL p₁ p₂ q) := by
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
      change -(∫ q in Ioi (0:ℝ), dysonDescentTwoPolePhaseIntegrand x t u v WL p₁ p₂ q)+
          (∫ q in Ioi (0:ℝ), dysonDescentTwoPolePhaseIntegrand x t u v WH p₁ p₂ q) = _
      ring)
  have hI : Integrable (K z₁ z₂) := G.integrable_gaussian_twoPole hBound hVel hM _ ht E z₁ z₂ hAvoid₁ hAvoid₂ h₁₂
  have hAvoidStar (z : ℂ) (hAvoid : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,Complex.conj_re,hReflect] using hAvoid
  have hIStar : Integrable (K (conj z₁) (conj z₂)) := G.integrable_gaussian_twoPole hBound hVel hM _ ht E
    (conj z₁) (conj z₂) (hAvoidStar z₁ hAvoid₁) (hAvoidStar z₂ hAvoid₂)
    (fun h => h₁₂ (by simpa only [Complex.conj_conj] using congrArg conj h))
  have hPos := hTransfer z₁ z₂ hI
  have hPosStar := hTransfer (conj z₁) (conj z₂) hIStar
  have hNeg : (∫ y in Iic (0:ℝ), K z₁ z₂ y) =
      -conj (∫ y in Ioi (0:ℝ), K (conj z₁) (conj z₂) y) := by
    calc
      _ = ∫ y in Ioi (0:ℝ), K z₁ z₂ (-y) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (K z₁ z₂)).symm
      _ = ∫ y in Ioi (0:ℝ), -conj (K (conj z₁) (conj z₂) y) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only [K]
        rw [hVelReflect y hy,hReflect,show F (conj (G.path y)) = conj (F (G.path y)) from
          gaussianInverseHeatIntegrand_dyson_conj x t E (G.path y)]
        simp only [map_mul,map_div₀,map_sub,Complex.conj_conj]
        ring
      _ = _ := by rw [integral_neg,integral_conj]
  refine ⟨hPos.1,hPos.2.1,hPosStar.1,hPosStar.2.1,?_⟩
  have hSplit := (integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hI).symm
  rw [compl_Ioi,hNeg,hPos.2.2,hPosStar.2.2] at hSplit
  exact hSplit.trans (by ring)

end
end AggarwalHuang
