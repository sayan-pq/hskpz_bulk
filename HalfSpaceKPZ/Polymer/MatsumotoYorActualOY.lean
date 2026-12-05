module

public import HalfSpaceKPZ.Polymer.MatsumotoYorPathTransform
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoDriverLaw

/-! # Identifying the actual OY hidden history with the scalar path transform -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Scale a standard Brownian path to variance one half. -/
@[expose] def matsumotoYorHalfPath (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) := (√2)⁻¹ • p

theorem measurable_matsumotoYorHalfPath : Measurable matsumotoYorHalfPath := by
  unfold matsumotoYorHalfPath
  exact measurable_id.const_smul ((√2:ℝ)⁻¹)

/-- The variance-one-half Brownian law of the hidden half-gap. -/
@[expose] def matsumotoYorBrownianLaw : Measure C(ℝ≥0,ℝ) := brownianPathLaw.map matsumotoYorHalfPath

instance : IsProbabilityMeasure matsumotoYorBrownianLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_matsumotoYorHalfPath.aemeasurable).mpr inferInstance

/-- The complete visible history up to a positive terminal time. -/
@[expose] def matsumotoYorVisiblePast {t : ℝ} (p : C(ℝ≥0,ℝ)) (s : Ioc (0:ℝ) t) : ℝ :=
  matsumotoYorVisible p s.val.toNNReal

theorem measurable_matsumotoYorVisiblePast (t : ℝ) : Measurable (matsumotoYorVisiblePast (t := t)) :=
  Measurable.of_eval fun s ↦ measurable_matsumotoYorVisible s.val.toNNReal

theorem matsumotoYorVisiblePast_shift {t : ℝ} (c : ℝ) (hc : 0 ≤ c) (p : C(ℝ≥0,ℝ)) :
    matsumotoYorVisiblePast (t := t) (matsumotoYorShift c hc p) = matsumotoYorVisiblePast p := by
  funext s
  exact matsumotoYorVisible_shift c hc p (Real.toNNReal_pos.mpr s.property.1)

@[expose] def matsumotoYorOYDriver (ω : OYBrownianSample) : C(ℝ≥0,ℝ) :=
  matsumotoYorHalfPath (oyRankTwoDriverPaths ω).2

private theorem oyRankTwoCarrierEntrance_eq_matsumotoYor (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoCarrierEntrance T p =
      (matsumotoYorVisible (matsumotoYorHalfPath p) T,matsumotoYorHalfPath p T) := by
  have hh (u : ℝ≥0) : matsumotoYorHalfPath p u = p u/√2 := by
    simp only [matsumotoYorHalfPath,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  unfold oyRankTwoCarrierEntrance matsumotoYorVisible matsumotoYorPrimitive
  simp_rw [hh,Real.toNNReal_coe]

/-- The scalar transform reads the actual visible OY history and actual
hidden driver simultaneously. -/
theorem ae_matsumotoYorOYDriver_past_eq (t : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂oyBrownianLaw,
      (oyRankTwoVisiblePast ω,oyRankTwoHiddenCoordinate t ω) =
        (matsumotoYorVisiblePast (t := t) (matsumotoYorOYDriver ω),matsumotoYorOYDriver ω t.toNNReal) := by
  filter_upwards [ae_oyRankTwoCarrierEntrance_eq_coordinates] with ω hω
  have hPoint (s : Ioc (0:ℝ) t) :
      (oyRankTwoVisiblePast ω s,oyRankTwoHiddenCoordinate s.val ω) =
        (matsumotoYorVisiblePast (t := t) (matsumotoYorOYDriver ω) s,
          matsumotoYorOYDriver ω s.val.toNNReal) := by
    have h := hω s.val.toNNReal (Real.toNNReal_pos.mpr s.property.1)
    rw [oyRankTwoCarrierEntrance_eq_matsumotoYor] at h
    exact Prod.ext (by
      have he := congrArg Prod.fst h
      simpa only [oyRankTwoVisiblePast,matsumotoYorVisiblePast,matsumotoYorOYDriver,
        Real.coe_toNNReal s.val s.property.1.le] using he) (by
      have he := congrArg Prod.snd h
      simpa only [matsumotoYorOYDriver,Real.coe_toNNReal s.val s.property.1.le] using he)
  have hEnd : oyRankTwoHiddenCoordinate t ω = matsumotoYorOYDriver ω t.toNNReal :=
    congrArg (fun z : ℝ × ℝ ↦ z.2) (hPoint ⟨t,ht,le_rfl⟩)
  exact Prod.ext (funext fun s ↦ congrArg (fun z : ℝ × ℝ ↦ z.1) (hPoint s)) hEnd

/-- The scalar full-history filtering assertion, for the variance-one-half
driver and the exact OY Givental density. -/
@[expose] def MatsumotoYorFullPastFilterLaw : Prop :=
  ∀ (t : ℝ) (ht : 0 < t),
    let eval (p : Ioc (0:ℝ) t → ℝ) := p ⟨t,ht,le_rfl⟩
    matsumotoYorBrownianLaw.map (fun p ↦ (matsumotoYorVisiblePast p,p t.toNNReal)) =
      (matsumotoYorBrownianLaw.map matsumotoYorVisiblePast).compProd
        (oyRankTwoHiddenKernel.comap eval (measurable_pi_apply _))

end HalfSpaceKPZ.Polymer
