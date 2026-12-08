import AggarwalHuang.DysonDescentPhaseCycleProduct

/-! # The exact four-sheet expansion of the whole descent graph integral -/
namespace AggarwalHuang
open Set Complex Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

def dysonDescentPhaseSheet (WH WL : C(Ioi (0:ℝ),ℂ)) (low : Bool) : C(Ioi (0:ℝ),ℂ) :=
  if low then WL else WH

def dysonDescentPhaseSheetCoefficient (i : Bool×Bool) : ℂ :=
  if i.1=i.2 then 1 else -1

theorem dysonDescentPhaseSheetCoefficient_norm (i : Bool×Bool) :
    ‖dysonDescentPhaseSheetCoefficient i‖=1 := by
  rcases i with ⟨low,reflection⟩
  cases low <;> cases reflection <;> norm_num [dysonDescentPhaseSheetCoefficient]

def dysonExpandedDescentTwoPolePhaseIntegral {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (WH WL : C(Ioi (0:ℝ),ℂ)) (z₁ z₂ : ℂ) (f₁ f₂ : Bool) : ℂ :=
  ∑ i : Bool×Bool,∫ q in Ioi (0:ℝ),dysonDescentPhaseSheetCoefficient i*
    dysonSignedDescentTwoPolePhaseIntegrand x t u v (dysonDescentPhaseSheet WH WL i.1) z₁ z₂ i.2 f₁ f₂ q

theorem dysonExpandedDescentTwoPolePhaseIntegral_eq {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (WH WL : C(Ioi (0:ℝ),ℂ)) (z₁ z₂ : ℂ) (f₁ f₂ : Bool) :
    dysonExpandedDescentTwoPolePhaseIntegral x t u v WH WL z₁ z₂ f₁ f₂=
      ((∫ q in Ioi (0:ℝ),dysonDescentTwoPolePhaseIntegrand x t u v WH
          (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₂ z₂) q)-
        (∫ q in Ioi (0:ℝ),dysonDescentTwoPolePhaseIntegrand x t u v WL
          (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₂ z₂) q))-
      conj ((∫ q in Ioi (0:ℝ),dysonDescentTwoPolePhaseIntegrand x t u v WH
          (conj (dysonConjugateIf f₁ z₁)) (conj (dysonConjugateIf f₂ z₂)) q)-
        (∫ q in Ioi (0:ℝ),dysonDescentTwoPolePhaseIntegrand x t u v WL
          (conj (dysonConjugateIf f₁ z₁)) (conj (dysonConjugateIf f₂ z₂)) q)) := by
  simp only [dysonExpandedDescentTwoPolePhaseIntegral,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [dysonDescentPhaseSheetCoefficient,dysonDescentPhaseSheet,dysonSignedDescentTwoPolePhaseIntegrand,
    dysonConjugateIf,integral_neg,integral_conj,map_sub]
  ring

theorem dyson_descent_twoPole_expanded_phase_transfer {m : ℕ}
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
    (z₁ z₂ : ℂ) (f₁ f₂ : Bool)
    (hAvoid₁ : (G.path (dysonConjugateIf f₁ z₁).im).re ≠ (dysonConjugateIf f₁ z₁).re)
    (hAvoid₂ : (G.path (dysonConjugateIf f₂ z₂).im).re ≠ (dysonConjugateIf f₂ z₂).re)
    (h₁₂ : dysonConjugateIf f₁ z₁ ≠ dysonConjugateIf f₂ z₂) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    (∫ y,G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v) (G.path y)/
        ((G.path y-dysonConjugateIf f₁ z₁)*(G.path y-dysonConjugateIf f₂ z₂))))=
      dysonExpandedDescentTwoPolePhaseIntegral x t u v WH WL z₁ z₂ f₁ f₂ := by
  intro DH DL s hHighPath hLowPath
  have h := dyson_descent_twoPole_phase_transfer x ht hv hMass WH WL hHU hHP hHE hHHeight
    hLU hLP hLE hLJ hLHeight G hBound hVel hM hReflect hVelReflect
    (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₂ z₂) hAvoid₁ hAvoid₂ h₁₂ hHighPath hLowPath
  rw [dysonExpandedDescentTwoPolePhaseIntegral_eq]
  exact h.2.2.2.2

end
end AggarwalHuang
