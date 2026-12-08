import AggarwalHuang.DysonLowDescentHeightArc
import AggarwalHuang.DysonGlobalSteepNativeCount

/-! # Oriented count transfer for the lower descent height arcs -/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dysonLowDescentHeightArc_count_integral_eq_neg_phaseArc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hHeight : Tendsto (fun q => (W q).im) atTop (𝓝 0)) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) (z : ℂ) :
    let ρ := dysonLowDescentHeightParameter x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight
    let s := stieltjesSpectralPoint u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ∀ (hPos : 0 < ρ b) (hOrder : ρ b ≤ ρ a),
    (∀ q ∈ Icc (ρ b) (ρ a),positiveCurveExtension W s q ≠ z) →
    (dysonLowDescentHeightArc x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight hab ha hb).integral
      (fun w => (F z)⁻¹*deriv F w/(w-z))=
    -(dysonGlobalDescentArc x ht hv hMass W hUpper hPhase hPos hOrder).integral
      (fun w => (F z)⁻¹*deriv F w/(w-z)) := by
  intro ρ s F hPos hOrder hAvoid
  have hCont : ContinuousOn (fun w : ℂ => (F z)⁻¹*deriv F w/(w-z))
      (positiveCurveExtension W s '' Icc (ρ b) (ρ a)) := by
    apply (continuousOn_const.mul (continuous_gaussianInverseHeatIntegrand_deriv _ _ _).continuousOn).div
      (continuousOn_id.sub continuousOn_const) ?_
    rintro w ⟨q,hq,rfl⟩
    exact sub_ne_zero.mpr (hAvoid q hq)
  have h := dysonLowDescentHeightArc_integral x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight hab ha hb hCont
  rw [intervalIntegral.integral_symm] at h
  simpa only [dysonGlobalDescentArc,dysonGlobalSteepArc_velocity,dysonGlobalSteepArc_path,
    DysonContourArc.integral,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using h

theorem dysonLowDescentHeight_count_outer_integral_eq_neg_phaseArc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hHeight : Tendsto (fun q => (W q).im) atTop (𝓝 0)) {a b c d : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) (hcd : c ≤ d) (γ : DysonContourArc c d) :
    let ρ := dysonLowDescentHeightParameter x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight
    let s := stieltjesSpectralPoint u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ∀ (hPos : 0 < ρ b) (hOrder : ρ b ≤ ρ a),
    (∀ q ∈ Icc (ρ b) (ρ a),∀ r ∈ Icc c d,positiveCurveExtension W s q ≠ γ.path r) →
    γ.integral (fun z =>
      (dysonLowDescentHeightArc x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight hab ha hb).integral
        (fun w => (F z)⁻¹*deriv F w/(w-z)))=
    -γ.integral (fun z =>
      (dysonGlobalDescentArc x ht hv hMass W hUpper hPhase hPos hOrder).integral
        (fun w => (F z)⁻¹*deriv F w/(w-z))) := by
  intro ρ s F hPos hOrder hAvoid
  change (∫ r in c..d,γ.velocity r*
      (dysonLowDescentHeightArc x ht hv hMass W hUpper hPhase hEndpoint hMassGt hHeight hab ha hb).integral
        (fun w => (F (γ.path r))⁻¹*deriv F w/(w-γ.path r)))=
    -(∫ r in c..d,γ.velocity r*
      (dysonGlobalDescentArc x ht hv hMass W hUpper hPhase hPos hOrder).integral
        (fun w => (F (γ.path r))⁻¹*deriv F w/(w-γ.path r)))
  rw [←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hcd] at hr
  have h := dysonLowDescentHeightArc_count_integral_eq_neg_phaseArc x ht hv hMass W hUpper hPhase
    hEndpoint hMassGt hHeight hab ha hb (γ.path r) hPos hOrder (fun q hq => hAvoid q hq r hr)
  dsimp only
  rw [h,mul_neg]

theorem abs_re_dysonLowDescentHeight_native_count_bounds {m : ℕ}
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
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hMassGt : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hHeight : Tendsto (fun q => (W q).im) atTop (𝓝 0))
    {a b c d : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < v) (hc : 0 < c) (hcd : c ≤ d) :
    let δ := dysonLowDescentHeightArc x ht hv hMass W hWUpper hWPhase hWEndpoint hMassGt hHeight hab ha hb
    let γ := dysonGlobalAscentArc x ht hv hMass Z hZUpper hZPhase hc hcd
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    |(γ.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤
      3*(Real.log 768+6*Real.log P)+48 ∧
    |(γ.conjugate.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤
      3*(Real.log 768+6*Real.log P)+30 := by
  intro δ γ F
  let ρ := dysonLowDescentHeightParameter x ht hv hMass W hWUpper hWPhase hWEndpoint hMassGt hHeight
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  have hQA : 0 < ρ b := dysonLowDescentHeightParameter_pos x ht hv hMass W hWUpper hWPhase hWEndpoint
    hMassGt hHeight ⟨ha.trans_le hab,hb⟩
  have hQAB : ρ b ≤ ρ a := antitoneOn_dysonLowDescentHeightParameter x ht hv hMass W hWUpper hWPhase
    hWEndpoint hMassGt hHeight ⟨ha,hab.trans_lt hb⟩ ⟨ha.trans_le hab,hb⟩ hab
  have hWExtUpper (q : ℝ) (hq : q ∈ Icc (ρ b) (ρ a)) : 0 < (positiveCurveExtension W s q).im := by
    have hQ : 0 < q := hQA.trans_le hq.1
    simpa only [positiveCurveExtension_of_pos W s hQ] using hWUpper ⟨q,hQ⟩
  have hZExtUpper (r : ℝ) (hr : r ∈ Icc c d) : 0 < (γ.path r).im := by
    have hR : 0 < r := hc.trans_le hr.1
    change 0 < (positiveCurveExtension Z s r).im
    simpa only [positiveCurveExtension_of_pos Z s hR] using hZUpper ⟨r,hR⟩
  have hAvoid (q : ℝ) (hq : q ∈ Icc (ρ b) (ρ a)) (r : ℝ) (hr : r ∈ Icc c d) :
      positiveCurveExtension W s q ≠ γ.path r := by
    have hQ : 0 < q := hQA.trans_le hq.1
    have hR : 0 < r := hc.trans_le hr.1
    have hWP : Φ (positiveCurveExtension W s q)=Φ s-(q:ℂ) := by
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
  have hAvoidCross (q : ℝ) (hq : q ∈ Icc (ρ b) (ρ a)) (r : ℝ) (hr : r ∈ Icc c d) :
      positiveCurveExtension W s q ≠ γ.conjugate.path r := by
    intro he
    have h := congrArg Complex.im he
    change (positiveCurveExtension W s q).im= -(γ.path r).im at h
    have hWU := hWExtUpper q hq
    have hZU := hZExtUpper r hr
    linarith only [h,hWU,hZU]
  constructor
  · rw [dysonLowDescentHeight_count_outer_integral_eq_neg_phaseArc x ht hv hMass W hWUpper hWPhase hWEndpoint
      hMassGt hHeight hab ha hb hcd γ hQA hQAB hAvoid,Complex.neg_re,abs_neg]
    exact abs_re_dysonGlobalSteep_native_count_le_commonCap x ht hv hMass k hHalf hA hX
      hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint hQA hQAB hc hcd
  · rw [dysonLowDescentHeight_count_outer_integral_eq_neg_phaseArc x ht hv hMass W hWUpper hWPhase hWEndpoint
      hMassGt hHeight hab ha hb hcd γ.conjugate hQA hQAB hAvoidCross,Complex.neg_re,abs_neg]
    exact abs_re_dysonGlobalSteep_native_cross_count_le_commonCap x ht hv hMass k hHalf hA hX
      hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint hQA hQAB hc hcd

end
end AggarwalHuang
