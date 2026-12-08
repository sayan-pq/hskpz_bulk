import AggarwalHuang.DysonAscentSelfCauchyLocalBound
import AggarwalHuang.DysonMorseComplementCurveRegularity
import AggarwalHuang.SymmetricCauchyIntegralBound
import AggarwalHuang.NativeReflectedTruncatedPole
import AggarwalHuang.DysonGlobalSteepArcs

/-! # A principal-value bound over the true ascent phase around its diagonal -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_ascent_phase_principal_value_local_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P a b η : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (hE : |dysonGraphEdge t x u v| ≤ P)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ p, 0 < (Z p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p.val:ℂ))
    (q : Ioi (0:ℝ)) (hqCut : (P^2)⁻¹ ≤ q.val) (ha : a < q.val) (hb : q.val < b) (hη : 0 < η)
    (hLeft : q.val-dysonBandPhaseInverseRadius q.val/4 ≤ a)
    (hRight : b ≤ q.val+dysonBandPhaseInverseRadius q.val/4) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let W := positiveCurveExtension Z (stieltjesSpectralPoint u v)
    let K (p : ℝ) := (deriv Φ (W p))⁻¹*((W p-Z q)⁻¹-(W p-conj (Z q))⁻¹)
    ‖∫ p in Ioc a b, if η < |p-q.val| then K p else 0‖ ≤
      2*(2*Real.log 768+14*Real.log P+Real.log 2+Real.log 4+30*q.val)+
        |Real.log (b-q.val)-Real.log (q.val-a)| := by
  intro Φ W K
  let R := dysonBandPhaseInverseRadius q.val
  let B := 2*Real.log 768+14*Real.log P+Real.log 2+Real.log 4+30*q.val
  have hq : 0 < q.val := q.prop
  have hR : 0 < R := dysonBandPhaseInverseRadius_pos hq
  have hRq : R ≤ q.val/2 := min_le_left _ _
  have ha0 : 0 < a := by change q.val-R/4 ≤ a at hLeft; linarith only [hLeft,hRq,hq]
  have hB : 0 ≤ B := by
    dsimp only [B]
    linarith only [Real.log_nonneg hP,hq,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 768),
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hW : ContinuousOn W (Icc a b \ {q.val}) := by
    exact (continuousOn_positiveCurveExtension_Ioi Z _).mono fun _ hp => ha0.trans_le hp.1.1
  have hV : ContinuousOn (fun p => (deriv Φ (W p))⁻¹) (Icc a b \ {q.val}) := by
    have h := continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass (σ:=1)
      (by norm_num) Z hUpper (fun p => by simpa only [Complex.ofReal_one,mul_one] using hPhase p)
    simpa only [Complex.ofReal_one,one_mul] using h.mono
      (show (Icc a b \ {q.val}) ⊆ Ioi (0:ℝ) from fun _ hp => ha0.trans_le hp.1.1)
  have hNo (p : ℝ) (hp : p ∈ Icc a b \ {q.val}) : W p-Z q ≠ 0 := by
    have hp0 := ha0.trans_le hp.1.1
    rw [show W p=Z ⟨p,hp0⟩ from positiveCurveExtension_of_pos Z _ hp0]
    intro he
    have h := congrArg Φ (sub_eq_zero.mp he)
    change ∀ s,Φ (Z s)=Φ (stieltjesSpectralPoint u v)+(s.val:ℂ) at hPhase
    change Φ (Z ⟨p,hp0⟩)=Φ (Z q) at h
    rw [hPhase,hPhase] at h
    exact hp.2 (Complex.ofReal_injective (add_left_cancel h))
  have hNoC (p : ℝ) (hp : p ∈ Icc a b \ {q.val}) : W p-conj (Z q) ≠ 0 := by
    have hp0 := ha0.trans_le hp.1.1
    rw [show W p=Z ⟨p,hp0⟩ from positiveCurveExtension_of_pos Z _ hp0]
    intro he
    have h := congrArg Complex.im he
    rw [Complex.sub_im,Complex.conj_im,Complex.zero_im] at h
    linarith only [h,hUpper ⟨p,hp0⟩,hUpper q]
  have hK : ContinuousOn K (Icc a b \ {q.val}) := hV.mul
    (((hW.sub continuousOn_const).inv₀ hNo).sub ((hW.sub continuousOn_const).inv₀ hNoC))
  have hPoint (p : ℝ) (hp : p ∈ Icc a b \ {q.val}) : ‖K p-(((p-q.val:ℝ):ℂ)⁻¹)‖ ≤ (4/R)*B := by
    have hp0 := ha0.trans_le hp.1.1
    change q.val-R/4 ≤ a at hLeft
    change b ≤ q.val+R/4 at hRight
    have hNear : |p-q.val| < R/2 := abs_lt.mpr ⟨by linarith only [hLeft,hp.1.1,hR],
      by linarith only [hRight,hp.1.2,hR]⟩
    have h := dyson_ascent_self_cauchy_local_bound x ht hv hMass k hBand hP hN hT hInv
      hA hAP hX hE Z hUpper hPhase ⟨p,hp0⟩ q hqCut hp.2 hNear
    change ‖(deriv Φ (Z ⟨p,hp0⟩))⁻¹*((Z ⟨p,hp0⟩-Z q)⁻¹-(Z ⟨p,hp0⟩-conj (Z q))⁻¹)-
      ((p:ℂ)-(q.val:ℂ))⁻¹‖ ≤ _ at h
    change ‖(deriv Φ (W p))⁻¹*((W p-Z q)⁻¹-(W p-conj (Z q))⁻¹)-(((p-q.val:ℝ):ℂ)⁻¹)‖ ≤ _
    rw [show W p=Z ⟨p,hp0⟩ from positiveCurveExtension_of_pos Z _ hp0,Complex.ofReal_sub]
    exact h.trans (mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith only [hRight,hRq,hq,hp.1.2])
      (div_nonneg (by norm_num) hR.le))
  have hBound := norm_symmetric_truncated_integral_le_endpoint_log ha hb hη
    (mul_nonneg (div_nonneg (by norm_num) hR.le) hB) K hK hPoint
  have hLen : b-a ≤ R/2 := by
    change q.val-R/4 ≤ a at hLeft
    change b ≤ q.val+R/4 at hRight
    linarith only [hLeft,hRight]
  have hM : 0 ≤ (4/R)*B := mul_nonneg (div_nonneg (by norm_num) hR.le) hB
  have hMul := mul_le_mul_of_nonneg_left hLen hM
  have hEq : (4/R)*B*(R/2)=2*B := by
    field_simp
    ring
  rw [hEq] at hMul
  exact hBound.trans (add_le_add_left hMul _)

theorem dyson_ascent_phase_truncated_reflected_pole_local_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P a b η q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (hE : |dysonGraphEdge t x u v| ≤ P)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ p, 0 < (Z p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p.val:ℂ))
    (ha0 : 0 < a) (ha : a < q) (hb : q < b) (hη : 0 < η) (hqCut : (P^2)⁻¹ ≤ q)
    (hLeft : q-dysonBandPhaseInverseRadius q/4 ≤ a) (hRight : b ≤ q+dysonBandPhaseInverseRadius q/4) :
    let U := dysonGlobalAscentArc x ht hv hMass Z hUpper hPhase ha0 (ha.trans hb).le
    ‖U.truncatedReflectedPole q η (U.path q)‖ ≤
      2*(2*Real.log 768+14*Real.log P+Real.log 2+Real.log 4+30*q)+
        |Real.log (b-q)-Real.log (q-a)|+8*Real.pi := by
  intro U
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let W := positiveCurveExtension Z (stieltjesSpectralPoint u v)
  have hq : 0 < q := ha0.trans ha
  have hUW (p : ℝ) : U.path p=W p := rfl
  have hUV (p : ℝ) : U.velocity p=(deriv Φ (W p))⁻¹ := by
    change (↑(1:ℝ):ℂ)*(deriv Φ (W p))⁻¹ = _
    rw [Complex.ofReal_one,one_mul]
  have hUpp (p : ℝ) (hp : 0 < p) : 0 < (U.path p).im := by
    rw [hUW,show W p=Z ⟨p,hp⟩ from positiveCurveExtension_of_pos Z _ hp]
    exact hUpper ⟨p,hp⟩
  have hUPhase (p : ℝ) (hp : 0 < p) : Φ (U.path p)=Φ (stieltjesSpectralPoint u v)+(p:ℂ) := by
    rw [hUW,show W p=Z ⟨p,hp⟩ from positiveCurveExtension_of_pos Z _ hp]
    exact hPhase ⟨p,hp⟩
  have hAvoid (p : ℝ) (hp : p ∈ Icc a b) (hNe : p ≠ q) : U.path p ≠ U.path q := by
    intro he
    have h := congrArg Φ he
    rw [hUPhase p (ha0.trans_le hp.1),hUPhase q hq] at h
    exact hNe (Complex.ofReal_injective (add_left_cancel h))
  have hVC : ContinuousOn U.velocity (Icc a b) := by
    rw [show U.velocity=(fun p => (deriv Φ (W p))⁻¹) from funext hUV]
    have h := continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass (σ:=1)
      (by norm_num) Z hUpper (fun p => by simpa only [Complex.ofReal_one,mul_one] using hPhase p)
    have hSub : Icc a b ⊆ Ioi (0:ℝ) := fun _ hp => ha0.trans_le hp.1
    simpa only [Complex.ofReal_one,one_mul] using h.mono hSub
  have hDelta := U.norm_truncatedReflectedPole_sub_phaseDifference_le ha hb hη hVC (hUpp q hq)
    (fun p hp => (hUpp p (ha0.trans_le hp.1)).le) hAvoid
  let K := ∫ p in Ioc a b, if η < |p-q| then
    (deriv Φ (W p))⁻¹*((W p-Z ⟨q,hq⟩)⁻¹-(W p-conj (Z ⟨q,hq⟩))⁻¹) else 0
  have hAt : U.path q=Z ⟨q,hq⟩ := (hUW q).trans (positiveCurveExtension_of_pos Z _ hq)
  have hEq : (∫ p in Ioc a b,if η < |p-q| then
      U.velocity p*((U.path p-U.path q)⁻¹-(U.path p-conj (U.path q))⁻¹) else 0)=K := by
    simp_rw [hAt,hUV,hUW]
    rfl
  rw [hEq] at hDelta
  have hLocal := dyson_ascent_phase_principal_value_local_bound x ht hv hMass k hBand hP hN hT hInv
    hA hAP hX hE Z hUpper hPhase ⟨q,hq⟩ hqCut ha hb hη hLeft hRight
  change ‖K‖ ≤ _ at hLocal
  have hTri := norm_add_le (U.truncatedReflectedPole q η (U.path q)-K) K
  rw [sub_add_cancel] at hTri
  linarith only [hTri,hDelta,hLocal]

end
end AggarwalHuang
