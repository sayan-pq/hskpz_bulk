import AggarwalHuang.DysonLowDescentGraphData
import AggarwalHuang.DysonMorseComplementCurveRegularity
import AggarwalHuang.LowerHeightCurveIntegral

/-! # Actual decreasing-height native descent arcs with their exact orientation -/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_low_descent_height_data {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im) :
    let s := stieltjesSpectralPoint u v
    let V (q : ℝ) := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
      (positiveCurveExtension W s q))⁻¹
    StrictAnti (fun q => (W q).im) ∧
      Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v) ∧
      ContinuousOn V (Ioi 0) ∧
      (∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q) ∧
      (∀ q,0 < q → (V q).im < 0) := by
  intro s V
  have hNeg (q : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x s+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hPhase q
  refine ⟨strictAnti_dyson_descent_height_of_mass_gt x ht hv hMass W hUpper hPhase hMassGt,?_,?_,?_,?_⟩
  · simpa only [stieltjesSpectralPoint_im,Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hEndpoint
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
      continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass (σ := -1) (by norm_num) W hUpper hNeg
  · intro q hq
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
      hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass (σ := -1) (by norm_num) W hUpper hNeg hq
  · intro q hq
    have h := im_negative_inv_deriv_finiteDysonPhase_neg_of_mass_gt x ht (dysonGraphEdge t x u v)
      (hUpper ⟨q,hq⟩) (hMassGt ⟨q,hq⟩)
    simpa only [V,positiveCurveExtension_of_pos W s hq] using h

def dysonLowDescentHeightParameter {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hHeight : Tendsto (fun q => (W q).im) atTop (𝓝 0)) : ℝ → ℝ :=
  let D := dyson_low_descent_height_data x ht hv hMass W hUpper hPhase hEndpoint hMassGt
  lowerHeightInverseParameter W D.1 D.2.1 hHeight

def dysonLowDescentHeightArc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hHeight : Tendsto (fun q => (W q).im) atTop (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < v) : DysonContourArc a b :=
  let D := dyson_low_descent_height_data x ht hv hMass W hUpper hPhase hEndpoint hMassGt
  lowerHeightDysonContourArc W D.1 D.2.1 hHeight (stieltjesSpectralPoint u v)
    (fun q => -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
      (positiveCurveExtension W (stieltjesSpectralPoint u v) q))⁻¹)
    D.2.2.1 D.2.2.2.1 D.2.2.2.2 hab ha hb

theorem dysonLowDescentHeightParameter_pos {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hHeight : Tendsto (fun q => (W q).im) atTop (𝓝 0)) {y : ℝ} (hy : y ∈ Ioo 0 v) :
    0 < dysonLowDescentHeightParameter x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight y :=
  lowerHeightInverseParameter_pos _ _ _ _ hy

theorem antitoneOn_dysonLowDescentHeightParameter {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hHeight : Tendsto (fun q => (W q).im) atTop (𝓝 0)) :
    AntitoneOn (dysonLowDescentHeightParameter x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight) (Ioo 0 v) :=
  antitoneOn_lowerHeightInverseParameter _ _ _ _

theorem dysonLowDescentHeightArc_integral {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hHeight : Tendsto (fun q => (W q).im) atTop (𝓝 0)) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) {f : ℂ → ℂ} :
    let ρ := dysonLowDescentHeightParameter x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight
    let s := stieltjesSpectralPoint u v
    ContinuousOn f (positiveCurveExtension W s '' Icc (ρ b) (ρ a)) →
    (dysonLowDescentHeightArc x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight hab ha hb).integral f =
      ∫ q in ρ a..ρ b,-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
        (positiveCurveExtension W s q))⁻¹*f (positiveCurveExtension W s q) := by
  intro ρ s hf
  let D := dyson_low_descent_height_data x ht hv hMass W hUpper hPhase hEndpoint hMassGt
  exact lowerHeightDysonContourArc_integral W D.1 D.2.1 hHeight s
    (fun q => -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
      (positiveCurveExtension W s q))⁻¹) D.2.2.1 D.2.2.2.1 D.2.2.2.2 hab ha hb hf

end
end AggarwalHuang
