import AggarwalHuang.DysonMorseComplementCrossRectangle
import AggarwalHuang.DysonGlobalSteepArcs
import AggarwalHuang.DysonArcCountIntegrability
import AggarwalHuang.DysonArcRealRectangle
import AggarwalHuang.DysonTiltedEnclosingContour

/-!
# Logarithmic bounds for the actual native steep count arcs

Finite product integrability and real Fubini convert the verified
phase-coordinate estimates to the native contour integral used by the
exact count formula. All kernel integrability is proved from compact
source and pole avoidance.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem abs_re_dysonGlobalSteep_native_count_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    let δ := dysonGlobalDescentArc x ht hv hMass W hWUpper hWPhase ha hab
    let γ := dysonGlobalAscentArc x ht hv hMass Z hZUpper hZPhase hc hcd
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    |(γ.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤
      3*(Real.log 768+6*Real.log P)+48 := by
  intro δ γ F
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  have hNodes (r : ℝ) (hr : r ∈ Icc c d) (i : Fin (m+1)) : γ.path r ≠ (x i:ℂ) := by
    have hR : 0 < r := hc.trans_le hr.1
    have hU : 0 < (γ.path r).im := by
      change 0 < (positiveCurveExtension Z s r).im
      simpa only [positiveCurveExtension_of_pos Z s hR] using hZUpper ⟨r,hR⟩
    intro he
    exact hU.ne' (by rw [he]; simp)
  have hAvoid (q : ℝ) (hq : q ∈ Icc a b) (r : ℝ) (hr : r ∈ Icc c d) : δ.path q ≠ γ.path r := by
    have hQ : 0 < q := ha.trans_le hq.1
    have hR : 0 < r := hc.trans_le hr.1
    have hWP : Φ (δ.path q)=Φ s-(q:ℂ) := by
      change Φ (positiveCurveExtension W s q)=_
      simpa only [positiveCurveExtension_of_pos W s hQ] using hWPhase ⟨q,hQ⟩
    have hZP : Φ (γ.path r)=Φ s+(r:ℂ) := by
      change Φ (positiveCurveExtension Z s r)=_
      simpa only [positiveCurveExtension_of_pos Z s hR] using hZPhase ⟨r,hR⟩
    intro he
    have h := congrArg Φ he
    rw [hWP,hZP] at h
    have hReal := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hReal
    linarith only [hReal,hQ,hR]
  have hI := δ.integrable_dysonCount_product_of_avoiding hab hcd γ x t (dysonGraphEdge t x u v) hNodes hAvoid
  rw [δ.re_integral_integral_eq_swap hab hcd γ
    (fun p => (F p.2)⁻¹*deriv F p.1/(p.1-p.2)) hI]
  have hBound := abs_integral_integral_dysonSteep_count_le_commonCap x ht hv hMass
    k hHalf hA hX hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase
    hWEndpoint hZEndpoint ha hab hc hcd
  simpa only [δ,γ,dysonGlobalDescentArc,dysonGlobalAscentArc,
    dysonGlobalSteepArc_path,dysonGlobalSteepArc_velocity,
    Complex.ofReal_neg,Complex.ofReal_one,one_mul,neg_one_mul,starRingEnd_apply] using hBound

theorem abs_re_dysonGlobalSteep_native_cross_count_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    let δ := dysonGlobalDescentArc x ht hv hMass W hWUpper hWPhase ha hab
    let γ := dysonGlobalAscentArc x ht hv hMass Z hZUpper hZPhase hc hcd
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    |(γ.conjugate.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤
      3*(Real.log 768+6*Real.log P)+30 := by
  intro δ γ F
  let s := stieltjesSpectralPoint u v
  have hZLow (r : ℝ) (hr : r ∈ Icc c d) : (γ.conjugate.path r).im < 0 := by
    have hR : 0 < r := hc.trans_le hr.1
    have hU : 0 < (γ.path r).im := by
      change 0 < (positiveCurveExtension Z s r).im
      simpa only [positiveCurveExtension_of_pos Z s hR] using hZUpper ⟨r,hR⟩
    change -(γ.path r).im < 0
    exact neg_neg_of_pos hU
  have hNodes (r : ℝ) (hr : r ∈ Icc c d) (i : Fin (m+1)) : γ.conjugate.path r ≠ (x i:ℂ) := by
    intro he
    have hIm := congrArg Complex.im he
    simp only [Complex.ofReal_im] at hIm
    exact (hZLow r hr).ne hIm
  have hAvoid (q : ℝ) (hq : q ∈ Icc a b) (r : ℝ) (hr : r ∈ Icc c d) : δ.path q ≠ γ.conjugate.path r := by
    have hQ : 0 < q := ha.trans_le hq.1
    have hU : 0 < (δ.path q).im := by
      change 0 < (positiveCurveExtension W s q).im
      simpa only [positiveCurveExtension_of_pos W s hQ] using hWUpper ⟨q,hQ⟩
    intro he
    have hIm := congrArg Complex.im he
    have hLow := hZLow r hr
    linarith only [hU,hIm,hLow]
  have hI := δ.integrable_dysonCount_product_of_avoiding hab hcd γ.conjugate x t
    (dysonGraphEdge t x u v) hNodes hAvoid
  rw [δ.re_integral_integral_eq_swap hab hcd γ.conjugate
    (fun p => (F p.2)⁻¹*deriv F p.1/(p.1-p.2)) hI]
  have hBound := abs_integral_integral_dysonSteep_cross_count_le_commonCap x ht hv hMass
    k hHalf hA hX hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase
    hWEndpoint hZEndpoint ha hab hc hcd
  simpa only [δ,γ,DysonContourArc.conjugate,dysonGlobalDescentArc,dysonGlobalAscentArc,
    dysonGlobalSteepArc_path,dysonGlobalSteepArc_velocity,
    Complex.ofReal_neg,Complex.ofReal_one,one_mul,neg_one_mul,starRingEnd_apply] using hBound

end
end AggarwalHuang
