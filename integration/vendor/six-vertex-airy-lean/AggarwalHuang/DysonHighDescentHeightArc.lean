import AggarwalHuang.DysonGlobalDescentGraphData
import AggarwalHuang.PositiveHeightCurveIntegral

/-!
# Actual height-parametric arcs of the high descent

Strict monotonicity, endpoint height, true derivative and its positive
imaginary part are derived from the actual phase curve. The generic
height inverse then supplies native arcs and an exact integral transfer.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_high_descent_height_data {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) :
    let s := stieltjesSpectralPoint u v
    let V (q : ℝ) := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
      (positiveCurveExtension W s q))⁻¹
    StrictMono (fun q => (W q).im) ∧
      Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v) ∧
      ContinuousOn V (Ioi 0) ∧
      (∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q) ∧
      (∀ q,0 < q → 0 < (V q).im) := by
  intro s V
  have hNeg (q : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x s+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hPhase q
  refine ⟨strictMono_dyson_descent_height_of_im_atTop x ht hv hMass W hUpper hPhase hHeight,?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,stieltjesSpectralPoint_im] using
      Complex.continuous_im.continuousAt.tendsto.comp hEndpoint
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
      continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass (σ := -1)
        (by norm_num) W hUpper hNeg
  · intro q hq
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
      hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass (σ := -1)
        (by norm_num) W hUpper hNeg hq
  · intro q hq
    have hJ := dyson_descent_mass_lt_of_im_atTop x ht hv hMass W hUpper hPhase hHeight ⟨q,hq⟩
    have h := im_negative_inv_deriv_finiteDysonPhase_pos_of_mass_lt x ht (dysonGraphEdge t x u v)
      (hUpper ⟨q,hq⟩) hJ
    simpa only [V,positiveCurveExtension_of_pos W s hq] using h

def dysonHighDescentHeightParameter {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) : ℝ → ℝ :=
  let D := dyson_high_descent_height_data x ht hv hMass W hUpper hPhase hEndpoint hHeight
  positiveHeightInverseParameter W D.1 D.2.1 hHeight

def dysonHighDescentHeightArc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop)
    {a b : ℝ} (hab : a ≤ b) (ha : v < a) : DysonContourArc a b :=
  let D := dyson_high_descent_height_data x ht hv hMass W hUpper hPhase hEndpoint hHeight
  positiveHeightDysonContourArc W D.1 D.2.1 hHeight (stieltjesSpectralPoint u v)
    (fun q => -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
      (positiveCurveExtension W (stieltjesSpectralPoint u v) q))⁻¹)
    D.2.2.1 D.2.2.2.1 D.2.2.2.2 hab ha

theorem dysonHighDescentHeightParameter_pos {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) {y : ℝ} (hy : v < y) :
    0 < dysonHighDescentHeightParameter x ht hv hMass W hUpper hPhase hEndpoint hHeight y := by
  exact positiveHeightInverseParameter_pos _ _ _ _ hy

theorem monotoneOn_dysonHighDescentHeightParameter {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) :
    MonotoneOn (dysonHighDescentHeightParameter x ht hv hMass W hUpper hPhase hEndpoint hHeight) (Ioi v) :=
  monotoneOn_positiveHeightInverseParameter _ _ _ _

theorem dysonHighDescentHeightArc_integral {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) {a b : ℝ} (hab : a ≤ b) (ha : v < a)
    {f : ℂ → ℂ} :
    let ρ := dysonHighDescentHeightParameter x ht hv hMass W hUpper hPhase hEndpoint hHeight
    let s := stieltjesSpectralPoint u v
    ContinuousOn f (positiveCurveExtension W s '' Icc (ρ a) (ρ b)) →
    (dysonHighDescentHeightArc x ht hv hMass W hUpper hPhase hEndpoint hHeight hab ha).integral f =
      ∫ q in ρ a..ρ b,-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
        (positiveCurveExtension W s q))⁻¹*f (positiveCurveExtension W s q) := by
  intro ρ s hf
  let D := dyson_high_descent_height_data x ht hv hMass W hUpper hPhase hEndpoint hHeight
  exact positiveHeightDysonContourArc_integral W D.1 D.2.1 hHeight s
    (fun q => -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
      (positiveCurveExtension W s q))⁻¹) D.2.2.1 D.2.2.2.1 D.2.2.2.2 hab ha hf

end
end AggarwalHuang
