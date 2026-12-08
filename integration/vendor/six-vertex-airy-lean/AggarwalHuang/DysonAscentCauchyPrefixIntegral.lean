import AggarwalHuang.DysonAscentSelfCauchySeparatedBound
import AggarwalHuang.DysonMorseComplementCurveRegularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The separated reflected Cauchy difference has an integrated logarithmic bound -/

namespace AggarwalHuang

open Complex Set MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_ascent_separated_cauchy_difference_interval_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (ha : |dysonGraphEdge t x u v| ≤ P)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ p, 0 < (Z p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p.val:ℂ))
    (q : Ioi (0:ℝ)) (haCut : (P^2)⁻¹ ≤ a) (hab : a ≤ b)
    (hSep : ∀ p ∈ Icc a b, dysonBandPhaseInverseRadius p/8 ≤ |p-q.val|) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let W := positiveCurveExtension Z (stieltjesSpectralPoint u v)
    let K (p : ℝ) := (deriv Φ (W p))⁻¹*((W p-Z q)⁻¹-(W p-conj (Z q))⁻¹)
    IntervalIntegrable K volume a b ∧
      (∫ p in a..b, ‖K p‖) ≤ 64*(2*Real.log 768+14*Real.log P+Real.log 32+10*(b+q.val))*
        (2*b+2*Real.log P) := by
  intro Φ W K
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have ha0 : 0 < a := (show 0 < (P^2)⁻¹ by positivity).trans_le haCut
  have hb0 : 0 < b := ha0.trans_le hab
  have hV0 := continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass (σ:=1)
    (by norm_num) Z hUpper (fun p => by simpa only [Complex.ofReal_one,mul_one] using hPhase p)
  have hSub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hp => mem_Ioi.mpr (ha0.trans_le hp.1)
  have hV : ContinuousOn (fun p => (deriv Φ (W p))⁻¹) (Icc a b) := by
    apply ContinuousOn.mono (s := Ioi (0:ℝ)) _ hSub
    simpa only [Complex.ofReal_one,one_mul] using hV0
  have hW : ContinuousOn W (Icc a b) :=
    (continuousOn_positiveCurveExtension_Ioi Z _).mono hSub
  have hUpper' (p : ℝ) (hp : p ∈ Icc a b) : 0 < (W p).im := by
    have hp0 := ha0.trans_le hp.1
    simpa only [W,positiveCurveExtension_of_pos Z _ hp0] using hUpper ⟨p,hp0⟩
  have hNo (p : ℝ) (hp : p ∈ Icc a b) : W p-Z q ≠ 0 := by
    intro he
    have hp0 := ha0.trans_le hp.1
    have he' : Z ⟨p,hp0⟩=Z q := by
      simpa only [W,positiveCurveExtension_of_pos Z _ hp0,sub_eq_zero] using he
    have hh := congrArg Φ he'
    change Φ (Z ⟨p,hp0⟩)=Φ (Z q) at hh
    change ∀ r : Ioi (0:ℝ), Φ (Z r)=Φ (stieltjesSpectralPoint u v)+(r.val:ℂ) at hPhase
    rw [hPhase,hPhase] at hh
    have heq : p=q.val := Complex.ofReal_injective (add_left_cancel hh)
    have hGap := hSep p hp
    rw [heq,sub_self,abs_zero] at hGap
    exact (div_pos (dysonBandPhaseInverseRadius_pos (show 0 < q.val from q.prop)) (by norm_num)).not_ge hGap
  have hOpp (p : ℝ) (hp : p ∈ Icc a b) : W p-conj (Z q) ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im] at h
    linarith only [h,hUpper' p hp,hUpper q]
  have hCont : ContinuousOn K (Icc a b) := hV.mul
    (((hW.sub continuousOn_const).inv₀ hNo).sub ((hW.sub continuousOn_const).inv₀ hOpp))
  have hKI : IntervalIntegrable K volume a b := hCont.intervalIntegrable_of_Icc hab
  let B := 2*Real.log 768+14*Real.log P+Real.log 32+10*(b+q.val)
  have hB : 0 ≤ B := by
    dsimp only [B]
    have hq : 0 < q.val := q.prop
    linarith only [Real.log_nonneg hP, Real.log_nonneg (by norm_num : (1:ℝ)≤768),
      Real.log_nonneg (by norm_num : (1:ℝ)≤32), hb0, hq]
  have hPoint (p : ℝ) (hp : p ∈ Icc a b) : ‖K p‖ ≤ (64*B)*(1+p⁻¹) := by
    have hp0 := ha0.trans_le hp.1
    have hCut := haCut.trans hp.1
    have hPhaseW : finiteDysonPhase t (dysonGraphEdge t x u v) x (W p) =
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p:ℂ) := by
      simpa only [W,positiveCurveExtension_of_pos Z _ hp0] using hPhase ⟨p,hp0⟩
    have h := dyson_ascent_self_cauchy_separated_bound x ht hv hMass k hBand hP hN hT hInv hA hAP hX ha
      hCut (show 0 < q.val from q.prop) (hSep p hp) (hUpper' p hp) (hUpper q) hPhaseW (hPhase q)
    have hCoeff : 16/dysonBandPhaseInverseRadius p ≤ 64*(1+p⁻¹) := by
      have hInvRadius := mul_le_mul_of_nonneg_left (inv_dysonBandPhaseInverseRadius_le hp0)
        (by norm_num : (0:ℝ)≤16)
      nlinarith only [hInvRadius,show (16:ℝ)/dysonBandPhaseInverseRadius p=
        16*(dysonBandPhaseInverseRadius p)⁻¹ by ring]
    have hB' : 2*Real.log 768+14*Real.log P+Real.log 32+10*(p+q.val) ≤ B := by
      dsimp only [B]
      linarith only [hp.2]
    refine h.trans ?_
    have hProduct := mul_le_mul_of_nonneg_right hCoeff hB
    have hFirst := mul_le_mul_of_nonneg_left hB'
      (show 0 ≤ (16:ℝ)/dysonBandPhaseInverseRadius p from div_nonneg (by norm_num)
        (dysonBandPhaseInverseRadius_pos hp0).le)
    nlinarith only [hFirst,hProduct]
  have hNZ : ∀ p ∈ Icc a b, p ≠ 0 := fun p hp => (mem_Ioi.mp (hSub hp)).ne'
  have hInvI : IntervalIntegrable (fun p : ℝ => p⁻¹) volume a b :=
    (continuousOn_id.inv₀ hNZ).intervalIntegrable_of_Icc hab
  have hOneI : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a b := intervalIntegrable_const
  have hMI : IntervalIntegrable (fun p : ℝ => (64*B)*(1+p⁻¹)) volume a b :=
    (hOneI.add hInvI).const_mul _
  have hDom := intervalIntegral.norm_integral_le_of_norm_le (f := fun p => (‖K p‖:ℝ)) hab
    (ae_of_all _ fun p hp => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hPoint p ⟨hp.1.le,hp.2⟩) hMI
  have hEq : (∫ p in a..b, (64*B)*(1+p⁻¹)) = (64*B)*((b-a)+Real.log (b/a)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hInvI,
      integral_inv_of_pos ha0 hb0,intervalIntegral.integral_const]
    simp
  have hLogA := Real.log_le_log (show 0 < (P^2)⁻¹ by positivity) haCut
  rw [Real.log_inv,Real.log_pow] at hLogA
  norm_num at hLogA
  have hBound : b-a+Real.log (b/a) ≤ 2*b+2*Real.log P := by
    rw [Real.log_div hb0.ne' ha0.ne']
    linarith only [Real.log_le_sub_one_of_pos hb0,hLogA,ha0]
  have hNonneg : 0 ≤ ∫ p in a..b,‖K p‖ := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  rw [Real.norm_of_nonneg hNonneg,hEq] at hDom
  refine ⟨hKI, hDom.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hBound (by positivity)

end

end AggarwalHuang
