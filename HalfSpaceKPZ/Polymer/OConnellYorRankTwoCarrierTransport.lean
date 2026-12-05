module

public import HalfSpaceKPZ.Polymer.MatsumotoYorQuasiInvariance
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenTransport
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Finite-start carrier as a stopped Matsumoto–Yor shift -/

noncomputable section
public section

open MeasureTheory Real ProbabilityTheory Set
open scoped NNReal ENNReal Interval Classical

namespace HalfSpaceKPZ.Polymer

/-- Recover the visible and hidden terminal coordinates from the shifted
Brownian path at a known starting hidden coordinate. -/
@[expose] def oyRankTwoCarrierTransport (T : ℝ≥0) (x v : ℝ) (p : C(ℝ≥0,ℝ)) : ℝ × ℝ :=
  (x-p T,oyRankTwoHiddenTransport x (matsumotoYorPrimitive p T) (p T) v)

theorem measurable_oyRankTwoCarrierTransport (T : ℝ≥0) (x : ℝ) :
    Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ oyRankTwoCarrierTransport T x z.1 z.2) := by
  have mS : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ z.2) := measurable_snd
  have mF : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ z.1) := measurable_fst
  have mA := (measurable_matsumotoYorPrimitive T).comp mS
  have mB := (ContinuousMap.measurable_eval (Y := ℝ) T).comp mS
  have mLog := (mF.sub_const x).exp.mul mA |>.const_sub 1 |>.log
  exact (mB.const_sub x).prodMk ((mF.add mB).sub mLog)

theorem oyRankTwoCarrierTransport_stop (T : ℝ≥0) (x v : ℝ) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoCarrierTransport T x v (matsumotoYorStop T p) = oyRankTwoCarrierTransport T x v p := by
  have hEnd : matsumotoYorStop T p T = p T := by
    change p (min T T) = p T
    rw [min_self]
  unfold oyRankTwoCarrierTransport
  rw [matsumotoYorPrimitive_stop_end,hEnd]

/-- The finite-initial-state carrier is the exact Matsumoto–Yor shift
with parameter `exp(v-x)` followed by the terminal readout. -/
theorem oyRankTwoCarrierStep_eq_transport (T : ℝ≥0) (x v : ℝ) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoCarrierStep T x v p = oyRankTwoCarrierTransport T x v
      (matsumotoYorShift (exp (v-x)) (exp_pos _).le (matsumotoYorHalfPath p)) := by
  let b := matsumotoYorHalfPath p
  let A := matsumotoYorPrimitive b T
  let c := exp (v-x)
  let U := 1+c*A
  have hU : 0 < U := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (exp_pos _).le (matsumotoYorPrimitive_nonneg b T.coe_nonneg))
  have hb (t : ℝ≥0) : b t = p t/√2 := by
    simp only [b,matsumotoYorHalfPath,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hA : (∫ t in (0:ℝ)..(T:ℝ), exp (2*(v+p t.toNNReal/√2))) = exp (2*v)*A := by
    unfold A matsumotoYorPrimitive
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change exp (2*(v+p t.toNNReal/√2)) = exp (2*v)*exp (2*b t.toNNReal)
    rw [hb,mul_add,exp_add]
  have hStart : exp (x+v)+exp (2*v)*A = exp (x+v)*U := by
    have he : exp (x+v)*c = exp (2*v) := by
      unfold c
      rw [←exp_add]
      congr 1
      ring
    unfold U
    rw [mul_add,mul_one,←mul_assoc,he]
  have hH : 1-c*(A/U) = U⁻¹ := by
    have hu : U ≠ 0 := hU.ne'
    field_simp
    unfold U
    ring
  have hS : matsumotoYorShift c (exp_pos _).le b T = b T-log U := rfl
  have hP : matsumotoYorPrimitive (matsumotoYorShift c (exp_pos _).le b) T = A/U :=
    matsumotoYorPrimitive_shift c (exp_pos _).le b T.coe_nonneg
  unfold oyRankTwoCarrierStep oyRankTwoCarrierTransport oyRankTwoHiddenTransport
  change (log (exp (x+v)+(∫ t in (0:ℝ)..(T:ℝ), exp (2*(v+p t.toNNReal/√2))))-
    (v+p ((T:ℝ).toNNReal)/√2),v+p ((T:ℝ).toNNReal)/√2) =
      (x-matsumotoYorShift c (exp_pos _).le b T,
        v+matsumotoYorShift c (exp_pos _).le b T -
          log (1-c*matsumotoYorPrimitive (matsumotoYorShift c (exp_pos _).le b) T))
  rw [Real.toNNReal_coe,←hb T,hA,hStart,hS,hP,hH,log_inv,log_mul (exp_pos _).ne' hU.ne',log_exp]
  exact Prod.ext (by ring) (by ring)

theorem measurable_oyRankTwoCarrierStep (T : ℝ≥0) (x : ℝ) :
    Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ oyRankTwoCarrierStep T x z.1 z.2) := by
  let F (z : ℝ × C(ℝ≥0,ℝ)) := matsumotoYorShift (exp (z.1-x)) (exp_pos _).le (matsumotoYorHalfPath z.2)
  have mS : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ z.2) := measurable_snd
  have mFirst : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ z.1) := measurable_fst
  have mF : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have mA := (measurable_matsumotoYorPrimitive t).comp
      (measurable_matsumotoYorHalfPath.comp mS)
    have mB := (ContinuousMap.measurable_eval (Y := ℝ) t).comp
      (measurable_matsumotoYorHalfPath.comp mS)
    exact mB.sub (((mFirst.sub_const x).exp.mul mA).const_add 1).log
  have h := (measurable_oyRankTwoCarrierTransport T x).comp (mFirst.prodMk mF)
  simpa only [Function.comp_def,F,←oyRankTwoCarrierStep_eq_transport] using h

/-- The same stopped change of measure allows a test of the entire
shifted path together with its hidden endpoint. -/
theorem lintegral_oyRankTwoCarrierShift (T : ℝ≥0) (hT : 0 < T) (x v : ℝ)
    (f : C(ℝ≥0,ℝ) × ℝ → ℝ≥0∞) (mf : Measurable f)
    (hStop : ∀ p w, f (matsumotoYorStop T p,w) = f (p,w)) :
    (∫⁻ p, f (matsumotoYorShift (exp (v-x)) (exp_pos _).le (matsumotoYorHalfPath p),
      (oyRankTwoCarrierStep T x v p).2) ∂brownianPathLaw) =
      ∫⁻ p, matsumotoYorShiftLikelihood (exp (v-x)) (T:ℝ) p *
        f (p,(oyRankTwoCarrierTransport T x v p).2) ∂matsumotoYorBrownianLaw := by
  let S := matsumotoYorStop T
  let c := exp (v-x)
  let D := matsumotoYorShift c (exp_pos _).le
  let F (p : C(ℝ≥0,ℝ)) := f (p,(oyRankTwoCarrierTransport T x v p).2)
  let L := matsumotoYorShiftLikelihood c (T:ℝ)
  have mS := measurable_matsumotoYorStop T
  have mD := measurable_matsumotoYorShift c (exp_pos _).le
  have mA : Measurable (fun p : C(ℝ≥0,ℝ) ↦ (v,p)) := measurable_const.prodMk measurable_id
  have mF : Measurable F := mf.comp (measurable_id.prodMk
    ((measurable_oyRankTwoCarrierTransport T x).comp mA).snd)
  have mL := measurable_matsumotoYorShiftLikelihood c (T:ℝ)
  have hS (p : C(ℝ≥0,ℝ)) : F (S p) = F p := by
    unfold F S
    rw [oyRankTwoCarrierTransport_stop T x v p,hStop]
  have hShift := matsumotoYorAdaptedQuasiInvariance (T:ℝ) (show 0 < (T:ℝ) from hT) c (exp_pos _)
  rw [Real.toNNReal_coe] at hShift
  simp_rw [oyRankTwoCarrierStep_eq_transport]
  change (∫⁻ p, (F ∘ D) (matsumotoYorHalfPath p) ∂brownianPathLaw) = _
  rw [←lintegral_map (mF.comp mD) measurable_matsumotoYorHalfPath]
  change (∫⁻ p, F (D p) ∂matsumotoYorBrownianLaw) = _
  have hF (p : C(ℝ≥0,ℝ)) : F (D p) = F ((S ∘ D) p) := (hS (D p)).symm
  simp_rw [hF]
  rw [←lintegral_map mF (mS.comp mD),hShift,lintegral_map mF mS]
  change (∫⁻ p, (F ∘ S) p ∂matsumotoYorBrownianLaw.withDensity L) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mL (mF.comp mS)]
  exact lintegral_congr fun p ↦ congrArg (fun z ↦ L p*z) (hS p)

end HalfSpaceKPZ.Polymer
