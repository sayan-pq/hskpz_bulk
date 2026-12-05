module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFiniteHiddenFilter
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalOneSidedHiddenTransport

/-! # A one-sided Matsumoto–Yor change of path and hidden state -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Recover the initial hidden coordinate from a transformed carrier
path and its terminal hidden coordinate. -/
@[expose] def oyRankTwoHiddenInitial (T : ℝ≥0) (x : ℝ) (p : C(ℝ≥0,ℝ)) (w : ℝ) : ℝ :=
  matsumotoYorMidpointStep (exp (p T)) (exp (-x)*matsumotoYorPrimitive p T) w

/-- With only the right link included in the reference weight, the
adjacent path change leaves the unused initial link accessible
through the explicit inverse hidden coordinate. -/
theorem lintegral_oyRankTwoCarrierShift_right {T : ℝ≥0} (hT : 0 < T) (x : ℝ)
    (f : C(ℝ≥0,ℝ) × ℝ × ℝ → ℝ≥0∞) (mf : Measurable f)
    (hStop : ∀ p v w, f (matsumotoYorStop T p,v,w) = f (p,v,w)) :
    (∫⁻ v : ℝ, ENNReal.ofReal (exp (-exp (v-x))) *
      (∫⁻ p, f (oyRankTwoFiniteShift x (v,p),v,(oyRankTwoCarrierStep T x v p).2)
        ∂brownianPathLaw)) =
    ∫⁻ p, (∫⁻ w : ℝ, ENNReal.ofReal (exp (-exp (w-(x-p T)))) *
      f (p,oyRankTwoHiddenInitial T x p w,w)) ∂matsumotoYorBrownianLaw := by
  let M := matsumotoYorBrownianLaw
  let P := brownianPathLaw
  let W (v : ℝ) := ENNReal.ofReal (exp (-exp (v-x)))
  let L (v : ℝ) (p : C(ℝ≥0,ℝ)) := matsumotoYorShiftLikelihood (exp (v-x)) (T:ℝ) p
  let F (v : ℝ) (p : C(ℝ≥0,ℝ)) := f (p,v,(oyRankTwoCarrierTransport T x v p).2)
  let Φ (z : ℝ × C(ℝ≥0,ℝ)) := W z.1 * (L z.1 z.2*F z.1 z.2)
  have mW : Measurable W := ((measurable_id.sub_const x).exp.neg.exp).ennreal_ofReal
  have mL : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ L z.1 z.2) := measurable_rankTwoCarrierLikelihood T hT x
  have mF : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ F z.1 z.2) :=
    mf.comp (measurable_snd.prodMk (measurable_fst.prodMk (measurable_oyRankTwoCarrierTransport T x).snd))
  have mΦ : Measurable Φ := (mW.comp measurable_fst).mul (mL.mul mF)
  have hStep (v : ℝ) :
      (∫⁻ p, f (oyRankTwoFiniteShift x (v,p),v,(oyRankTwoCarrierStep T x v p).2) ∂P) =
      ∫⁻ p, L v p*F v p ∂M := by
    let f' (z : C(ℝ≥0,ℝ) × ℝ) := f (z.1,v,z.2)
    have m' : Measurable f' := mf.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact lintegral_oyRankTwoCarrierShift T hT x v f' m' (fun p w ↦ hStop p v w)
  change (∫⁻ v, W v*(∫⁻ p, f (oyRankTwoFiniteShift x (v,p),v,(oyRankTwoCarrierStep T x v p).2) ∂P)) = _
  simp_rw [hStep]
  have hΦ (v : ℝ) : W v*(∫⁻ p, L v p*F v p ∂M) = ∫⁻ p, Φ (v,p) ∂M := by
    exact (lintegral_const_mul _ ((mL.mul mF).comp measurable_prodMk_left)).symm
  simp_rw [hΦ]
  rw [lintegral_lintegral_swap mΦ.aemeasurable]
  apply lintegral_congr
  intro p
  let A := matsumotoYorPrimitive p T
  let b := p T
  let S := {v : ℝ | 0 < 1-exp (v-x)*A}
  have hA : 0 ≤ A := matsumotoYorPrimitive_nonneg p T.coe_nonneg
  have hs : MeasurableSet S := measurableSet_lt measurable_const
    ((((measurable_id.sub_const x).exp).mul_const A).const_sub 1)
  have hL (v : ℝ) : L v p =
      if v ∈ S then ENNReal.ofReal (exp (exp (v-x)-exp (v-x)*exp (2*b)/(1-exp (v-x)*A))/(1-exp (v-x)*A))
      else 0 := by
    unfold L
    rw [matsumotoYorShiftLikelihood_eq_terminal _ _ (show 0 < (T:ℝ) from hT),Real.toNNReal_coe]
    rfl
  have hEq : (∫⁻ v, Φ (v,p)) =
      ∫⁻ v in S, W v *
        ENNReal.ofReal (exp (exp (v-x)-exp (v-x)*exp (2*b)/(1-exp (v-x)*A))/(1-exp (v-x)*A)) *
        f (p,v,oyRankTwoHiddenTransport x A b v) := by
    rw [←lintegral_indicator hs]
    apply lintegral_congr
    intro v
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]
      change W v*(L v p*F v p) = _
      rw [hL,ite_eq_left hv,mul_assoc]
      rfl
    · rw [indicator_of_notMem hv]
      change W v*(L v p*F v p) = 0
      rw [hL,ite_eq_right hv,zero_mul,mul_zero]
  rw [hEq]
  exact lintegral_oyRankTwoHiddenTransport_right x A b hA (fun v w ↦ f (p,v,w))

end HalfSpaceKPZ.Polymer
