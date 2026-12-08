import AggarwalHuang.DysonAscentCauchyPrefixIntegral
import AggarwalHuang.DysonReflectedPoleEndpointBound
import AggarwalHuang.DysonGlobalSteepArcs

/-! # A separated phase interval has a bounded reflected pole integral -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_separated_phase_reflected_pole_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (hE : |dysonGraphEdge t x u v| ≤ P)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ p, 0 < (Z p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p.val:ℂ))
    (ha0 : 0 < a) (haCut : (P^2)⁻¹ ≤ a) (hab : a ≤ b) (q : Ioi (0:ℝ))
    (hSep : ∀ p ∈ Icc a b, dysonBandPhaseInverseRadius p/8 ≤ |p-q.val|) :
    let U := dysonGlobalAscentArc x ht hv hMass Z hUpper hPhase ha0 hab
    ‖nativeReflectedPoleIntegral U (Z q)‖ ≤
      64*(2*Real.log 768+14*Real.log P+Real.log 32+10*(b+q.val))*(2*b+2*Real.log P)+4*Real.pi := by
  intro U
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let W := positiveCurveExtension Z (stieltjesSpectralPoint u v)
  let K (w : ℂ) := (w-Z q)⁻¹-(w-conj (Z q))⁻¹
  have hW (p : ℝ) : U.path p=W p := rfl
  have hV (p : ℝ) : U.velocity p=(deriv Φ (W p))⁻¹ := by
    change (↑(1:ℝ):ℂ)*(deriv Φ (W p))⁻¹ = _
    rw [Complex.ofReal_one,one_mul]
  have hAt (p : ℝ) (hp : 0 < p) : U.path p=Z ⟨p,hp⟩ := (hW p).trans (positiveCurveExtension_of_pos Z _ hp)
  have hNo : Z q ∉ U.path '' Icc a b := by
    rintro ⟨p,hp,he⟩
    have hp0 := ha0.trans_le hp.1
    rw [hAt p hp0] at he
    have h := congrArg Φ he
    change ∀ p,Φ (Z p)=Φ (stieltjesSpectralPoint u v)+(p.val:ℂ) at hPhase
    rw [hPhase,hPhase] at h
    have hSame : p = q.val := Complex.ofReal_injective (add_left_cancel h)
    have hGap := hSep p hp
    have hZero : |p-q.val|=0 := by rw [hSame,sub_self,abs_zero]
    rw [hZero] at hGap
    exact (div_pos (dysonBandPhaseInverseRadius_pos hp0) (by norm_num)).not_ge hGap
  have hUpper' (p : ℝ) (hp : p ∈ Icc a b) : 0 ≤ (U.path p).im := by
    rw [hAt p (ha0.trans_le hp.1)]
    exact (hUpper ⟨p,ha0.trans_le hp.1⟩).le
  have hJ := U.norm_reflectedPoleIntegral_le_cauchy_difference hab (hUpper q) hUpper' hNo
  change ‖nativeReflectedPoleIntegral U (Z q)‖ ≤ ‖U.integral K‖+4*Real.pi at hJ
  have hMassBound := (dyson_ascent_separated_cauchy_difference_interval_bound x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX hE Z hUpper hPhase q haCut hab hSep).2
  have hB : ‖U.integral K‖ ≤ _ := (intervalIntegral.norm_integral_le_integral_norm hab).trans (by
    change (∫ p in a..b, ‖U.velocity p*K (U.path p)‖) ≤ _
    simp_rw [hV,hW]
    exact hMassBound)
  exact hJ.trans (add_le_add_left hB _)

end
end AggarwalHuang
