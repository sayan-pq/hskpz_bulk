import AggarwalHuang.DysonRadialCoreCountSelfPairBound

/-! # A native arc contained in the neighboring saddle core has a true count self-pair bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem dysonResidueRadialCutoff_half_parameter {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {u v P : ℝ} (hv : 0 < v) (hP : 0 < P) :
    dysonResidueRadialCutoff x u v (P/2)=2*dysonResidueRadialCutoff x u v P := by
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP
  obtain ⟨hrH,hScaleH⟩ := dysonResidueRadialCutoff_properties x u hv (show 0 < P/2 by positivity)
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hInv : ((P/2)^2)⁻¹=4*(P^2)⁻¹ := by field_simp [hP.ne'];ring
  rw [hInv] at hScaleH
  have hSq : (dysonResidueRadialCutoff x u v (P/2))^2=(2*dysonResidueRadialCutoff x u v P)^2 := by
    apply mul_left_cancel₀ hκ.ne'
    nlinarith only [hScale,hScaleH]
  nlinarith only [hSq,hr,hrH]

theorem DysonDescentGraphPhaseData.norm_dslope_exterior_count_on_triple_core_balls_le
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 2000000 ≤ P)
    (hc : u+8*dysonResidueRadialCutoff x u v P<c)
    (e f : Bool) (z w : ℂ)
    (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ 3*dysonResidueRadialCutoff x u v P)
    (hw : ‖w-stieltjesSpectralPoint u v‖ ≤ 3*dysonResidueRadialCutoff x u v P) :
    ‖dslope (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z)
      (dysonConjugateIf e z) (dysonConjugateIf f w)‖ ≤ 20000/(dysonResidueRadialCutoff x u v P)^2 := by
  let r := dysonResidueRadialCutoff x u v P
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv (by linarith only [hP] : 0 < P)).1
  have hHalf := dysonResidueRadialCutoff_half_parameter (u:=u) x hv (show 0 < P by linarith only [hP])
  change dysonResidueRadialCutoff x u v (P/2)=2*r at hHalf
  have h := D.norm_dslope_exterior_count_on_core_balls_le k hBand (P := P/2) (by linarith only [hP])
    (c := c) (by rw [hHalf];linarith only [hc]) e f z w
    (by rw [hHalf];change _ ≤ 3*r at hz;linarith only [hz,hr])
    (by rw [hHalf];change _ ≤ 3*r at hw;linarith only [hw,hr])
  rw [hHalf] at h
  change _ ≤ 20000/r^2
  convert h using 1
  field_simp [hr.ne']
  ring

theorem DysonDescentGraphPhaseData.nearby_core_arc_count_self_pair_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c a b : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 2000000 ≤ P)
    (hc : u+8*dysonResidueRadialCutoff x u v P<c)
    (K : DysonContourArc a b) (hab : a ≤ b)
    (hK : ∀ q ∈ Icc a b,‖K.path q-stieltjesSpectralPoint u v‖ ≤ 3*dysonResidueRadialCutoff x u v P)
    (hLength : (∫ q in a..b,‖K.velocity q‖) ≤ 5*dysonResidueRadialCutoff x u v P) :
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    let J := fun (e f : Bool) => ((Icc a b) ×ˢ (Icc a b)).indicator (fun p : ℝ×ℝ =>
      (if e then K.conjugate else K).velocity p.1*(if f then K.conjugate else K).velocity p.2*
        dslope Q ((if e then K.conjugate else K).path p.1) ((if f then K.conjugate else K).path p.2))
    (∀ e f : Bool, Integrable (J e f) (volume.prod volume) ∧
      (∫ p,‖J e f p‖ ∂volume.prod volume) ≤ 500000 ∧
      ‖nativeDividedDifferencePair (if e then K.conjugate else K) (if f then K.conjugate else K) Q‖ ≤ 500000) ∧
      ‖nativeReflectedDividedDifferencePair K K Q‖ ≤ 2000000 := by
  intro Q J
  let r := dysonResidueRadialCutoff x u v P
  have hP0 : 0 < P := by linarith only [hP]
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv hP0).1
  have hHalf := dysonResidueRadialCutoff_half_parameter (u:=u) x hv hP0
  change dysonResidueRadialCutoff x u v (P/2)=2*r at hHalf
  have hPoint (e f : Bool) (p : ℝ) (hp : p ∈ Icc a b) (q : ℝ) (hq : q ∈ Icc a b) :
      ‖dslope Q (dysonConjugateIf e (K.path p)) (dysonConjugateIf f (K.path q))‖ ≤ 20000/r^2 := by
    have h := D.norm_dslope_exterior_count_on_core_balls_le k hBand (P := P/2) (by linarith only [hP])
      (c := c) (by rw [hHalf];linarith only [hc]) e f (K.path p) (K.path q)
      (by rw [hHalf];have h := hK p hp;change _ ≤ 3*r at h;linarith only [h,hr])
      (by rw [hHalf];have h := hK q hq;change _ ≤ 3*r at h;linarith only [h,hr])
    rw [hHalf] at h
    convert h using 1
    field_simp
    ring
  let A := fun e : Bool => if e then K.conjugate else K
  have hPath (e : Bool) (q : ℝ) : (A e).path q=dysonConjugateIf e (K.path q) := by cases e <;> rfl
  have hArcLength (e : Bool) : (∫ q in a..b,‖(A e).velocity q‖) ≤ 5*r := by
    cases e
    · exact hLength
    · change (∫ q in a..b,‖conj (K.velocity q)‖) ≤ 5*r
      simpa only [Complex.norm_conj] using hLength
  let B := fun p : ℂ × ℂ => dslope Q p.1 p.2
  have hQM : Measurable Q := measurable_const.mul (measurable_dysonVerticalCountKernel x t _ c)
  have hBM : Measurable B := measurable_complex_dslope_kernel hQM
  have hEach (e f : Bool) : Integrable (J e f) (volume.prod volume) ∧
      (∫ p,‖J e f p‖ ∂volume.prod volume) ≤ 500000 ∧
      ‖nativeDividedDifferencePair (A e) (A f) Q‖ ≤ 500000 := by
    obtain ⟨hI,hMass⟩ := (A e).integrable_product_of_bounded_kernel hab hab (A f) B hBM
      (by positivity : 0 ≤ 20000/r^2) (fun p hp q hq => by dsimp only [B];rw [hPath,hPath];exact hPoint e f p hp q hq)
    change Integrable (J e f) (volume.prod volume) at hI
    change (∫ p,‖J e f p‖ ∂volume.prod volume) ≤
      (20000/r^2)*(∫ p in a..b,‖(A e).velocity p‖)*(∫ p in a..b,‖(A f).velocity p‖) at hMass
    have hMass' : (∫ p,‖J e f p‖ ∂volume.prod volume) ≤ 500000 := by
      calc
        _ ≤ (20000/r^2)*(5*r)*(5*r) := hMass.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hArcLength e) (by positivity)) (hArcLength f)
          (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)) (by positivity))
        _ = _ := by field_simp [hr.ne'];norm_num
    refine ⟨hI,hMass',?_⟩
    have hEq := (A e).integral_integral_eq_rectangle hab hab (A f) B hI
    change nativeDividedDifferencePair (A e) (A f) Q=∫ p,J e f p ∂volume.prod volume at hEq
    rw [hEq]
    exact (norm_integral_le_integral_norm _).trans hMass'
  refine ⟨hEach,?_⟩
  have h00 := (hEach false false).2.2
  have h01 := (hEach false true).2.2
  have h10 := (hEach true false).2.2
  have h11 := (hEach true true).2.2
  change ‖nativeDividedDifferencePair K K Q‖ ≤ 500000 at h00
  change ‖nativeDividedDifferencePair K K.conjugate Q‖ ≤ 500000 at h01
  change ‖nativeDividedDifferencePair K.conjugate K Q‖ ≤ 500000 at h10
  change ‖nativeDividedDifferencePair K.conjugate K.conjugate Q‖ ≤ 500000 at h11
  unfold nativeReflectedDividedDifferencePair
  have hTri := (norm_add_le
    (nativeDividedDifferencePair K K Q-nativeDividedDifferencePair K K.conjugate Q-
      nativeDividedDifferencePair K.conjugate K Q) (nativeDividedDifferencePair K.conjugate K.conjugate Q)).trans
    (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
  linarith only [hTri,h00,h01,h10,h11]

end
end AggarwalHuang
