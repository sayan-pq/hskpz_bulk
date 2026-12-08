import AggarwalHuang.DysonAscentCauchyPrefixIntegral
import AggarwalHuang.DysonReflectedPoleEndpointTransport
import AggarwalHuang.DysonGlobalSteepArcs

/-! # Transport of the high-phase suffix is bounded by a low-phase integral -/

namespace AggarwalHuang

open Complex Metric Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000

theorem dyson_ascent_suffix_reflected_pole_transport_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P a b L R : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (ha : |dysonGraphEdge t x u v| ≤ P)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ p, 0 < (Z p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p.val:ℂ))
    (q : Ioi (0:ℝ)) (haCut : (P^2)⁻¹ ≤ a) (hab : a ≤ b)
    (hGap : dysonBandPhaseInverseRadius b/8 ≤ q.val-b)
    (U : DysonContourArc L R) (hLR : L ≤ R) (hStart : conj (U.path L)=U.path L)
    (hEnd : U.path R=Z q) (hWeakUpper : ∀ p ∈ Icc L R, 0 ≤ (U.path p).im)
    (hHigher : ∀ p ∈ Icc L R,
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re+q.val ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path p)).re) :
    let W := positiveCurveExtension Z (stieltjesSpectralPoint u v)
    ‖nativeReflectedPoleIntegral U (W b)-nativeReflectedPoleIntegral U (W a)‖ ≤
      64*(2*Real.log 768+14*Real.log P+Real.log 32+10*(b+q.val))*(2*b+2*Real.log P) := by
  intro W
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have ha0 : 0 < a := (show 0 < (P^2)⁻¹ by positivity).trans_le haCut
  have hb0 : 0 < b := ha0.trans_le hab
  have hbq : b < q.val := by
    have hPos := dysonBandPhaseInverseRadius_pos hb0
    linarith only [hGap,hPos]
  let V := dysonGlobalAscentArc x ht hv hMass Z hUpper hPhase ha0 hab
  have hV (p : ℝ) : V.path p = W p := rfl
  have hPLine (p : ℝ) (hp : p ∈ Icc a b) :
      finiteDysonPhase t (dysonGraphEdge t x u v) x (V.path p) =
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p:ℂ) := by
    have hp0 := ha0.trans_le hp.1
    rw [hV,show W p=Z ⟨p,hp0⟩ from positiveCurveExtension_of_pos Z _ hp0]
    exact hPhase ⟨p,hp0⟩
  have hAvoid : Disjoint (V.path '' Icc a b) (U.path '' Icc L R) := by
    rw [Set.disjoint_left]
    rintro z ⟨p,hp,rfl⟩ ⟨s,hs,he⟩
    have h := hHigher s hs
    rw [he,hPLine p hp,Complex.add_re,Complex.ofReal_re] at h
    linarith only [h,hp.2,hbq]
  have hAvoidConj : Disjoint (V.path '' Icc a b) (U.conjugate.path '' Icc L R) := by
    rw [Set.disjoint_left]
    rintro z ⟨p,hp,rfl⟩ ⟨s,hs,he⟩
    have hp0 := ha0.trans_le hp.1
    have hu := hUpper ⟨p,hp0⟩
    have h := congrArg Complex.im he
    change -(U.path s).im=(V.path p).im at h
    rw [hV,show W p=Z ⟨p,hp0⟩ from positiveCurveExtension_of_pos Z _ hp0] at h
    linarith only [h,hu,hWeakUpper s hs]
  have hEq := U.reflectedPoleIntegral_transport_of_real_start hLR hab V hStart hAvoid hAvoidConj
  rw [hV,hV,hEnd] at hEq
  have hSep (p : ℝ) (hp : p ∈ Icc a b) : dysonBandPhaseInverseRadius p/8 ≤ |p-q.val| := by
    have hMon : dysonBandPhaseInverseRadius p ≤ dysonBandPhaseInverseRadius b :=
      min_le_min_right _ (div_le_div_of_nonneg_right hp.2 (by norm_num))
    rw [abs_of_neg (sub_neg.mpr (hp.2.trans_lt hbq))]
    linarith only [hMon,hGap,hp.2]
  have hIntegral := (dyson_ascent_separated_cauchy_difference_interval_bound x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX ha Z hUpper hPhase q haCut hab hSep).2
  rw [hEq]
  unfold DysonContourArc.integral
  have hVel (p : ℝ) : V.velocity p =
      (deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W p))⁻¹ := by
    change (↑(1:ℝ):ℂ)*_ = _
    rw [Complex.ofReal_one,one_mul]
  simp_rw [hV,hVel]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans hIntegral

end

end AggarwalHuang
