module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoRelativeKernel
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCarrierMarkov
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoVisibleMarkov

/-! # The hidden endpoint filter of the finite-start two-line carrier -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The finite-start Matsumoto–Yor path before negation and translation
back to the visible half-gap. -/
@[expose] def oyRankTwoFiniteShift (x : ℝ) (z : ℝ × C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  matsumotoYorShift (exp (z.1-x)) (exp_pos _).le (matsumotoYorHalfPath z.2)

theorem measurable_oyRankTwoFiniteShift (x : ℝ) : Measurable (oyRankTwoFiniteShift x) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have mHalf : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ matsumotoYorHalfPath z.2) :=
    measurable_matsumotoYorHalfPath.comp measurable_snd
  have mA := (measurable_matsumotoYorPrimitive t).comp mHalf
  have mB := (ContinuousMap.measurable_eval t).comp mHalf
  exact mB.sub (((measurable_fst.sub_const x).exp.mul mA).const_add 1).log

private def oyRankTwoFiniteShiftWeight (T : ℝ≥0) (x : ℝ) (p : C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹ *
    ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) *
    ENNReal.ofReal (oyRankTwoHiddenGroundState (x-p T))

private theorem measurable_oyRankTwoFiniteShiftWeight (T : ℝ≥0) (x : ℝ) :
    Measurable (oyRankTwoFiniteShiftWeight T x) :=
  (measurable_const.mul (((measurable_matsumotoYorPrimitive T).const_mul _).neg.exp.ennreal_ofReal)).mul
    ((measurable_oyRankTwoHiddenGroundState.comp
      ((ContinuousMap.measurable_eval T).const_sub _)).ennreal_ofReal)

/-- A finite initial hidden link remains the correct hidden-coordinate
filter after the full stopped visible path has been observed. -/
theorem map_oyRankTwoFiniteShift_hidden {T : ℝ≥0} (hT : 0 < T) (x : ℝ) :
    let μ := (oyRankTwoHiddenKernel x).prod brownianPathLaw
    let P (z : ℝ × C(ℝ≥0,ℝ)) := matsumotoYorStop T (oyRankTwoFiniteShift x z)
    let e (p : C(ℝ≥0,ℝ)) := x-p T
    μ.map (fun z ↦ (P z,(oyRankTwoCarrierStep T x z.1 z.2).2)) =
      (μ.map P).compProd (oyRankTwoHiddenKernel.comap e ((ContinuousMap.measurable_eval T).const_sub x)) := by
  intro μ P e
  let Ω := C(ℝ≥0,ℝ)
  let M := matsumotoYorBrownianLaw
  let S := matsumotoYorStop T
  let W := oyRankTwoFiniteShiftWeight T x
  let K := oyRankTwoHiddenKernel.comap e ((ContinuousMap.measurable_eval T).const_sub x)
  let C := (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹
  let A (p : Ω) := ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T)))
  let B (p : Ω) := ENNReal.ofReal (oyRankTwoHiddenGroundState (e p))
  let V (z : Ω × ℝ) := ENNReal.ofReal (oyRankTwoHiddenWeight (e z.1) z.2)
  have me : Measurable e := (ContinuousMap.measurable_eval T).const_sub x
  have mS := measurable_matsumotoYorStop T
  have mP : Measurable P := mS.comp (measurable_oyRankTwoFiniteShift x)
  have mW := measurable_oyRankTwoFiniteShiftWeight T x
  have mV : Measurable V :=
    (measurable_oyRankTwoHiddenWeight.comp ((me.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have he (p : Ω) : e (S p) = e p := by
    change x-p (min T T) = x-p T
    rw [min_self]
  have hS (p : Ω) : S (S p) = S p := by
    ext s
    change p (min (min s T) T) = p (min s T)
    rw [min_assoc,min_self]
  let _ := isMarkovKernel_oyRankTwoHiddenKernel
  let _ : IsMarkovKernel K := inferInstance
  have hJoint : μ.map (fun z ↦ (P z,(oyRankTwoCarrierStep T x z.1 z.2).2)) =
      ((M.withDensity W).map S).compProd K := by
    apply Measure.ext_of_lintegral
    intro f mf
    let F (z : Ω × ℝ) := f (S z.1,z.2)
    have mF : Measurable F := mf.comp ((mS.comp measurable_fst).prodMk measurable_snd)
    have hfS (p : Ω) (w : ℝ) : F (S p,w) = F (p,w) := by
      change f (S (S p),w) = f (S p,w)
      rw [hS]
    have mJ : Measurable (fun z : ℝ × Ω ↦ (P z,(oyRankTwoCarrierStep T x z.1 z.2).2)) :=
      mP.prodMk (measurable_oyRankTwoCarrierStep T x).snd
    have mI : Measurable (fun p : Ω ↦ ∫⁻ w, f (p,w) ∂K p) :=
      mf.lintegral_kernel_prod_right' (κ := K)
    have mIS : Measurable (fun p : Ω ↦ ∫⁻ w, f (S p,w) ∂K (S p)) := mI.comp mS
    rw [lintegral_map mf mJ,Measure.lintegral_compProd mf,lintegral_map mI mS]
    change _ = ∫⁻ p, (∫⁻ w, f (S p,w) ∂K (S p)) ∂M.withDensity W
    rw [lintegral_withDensity_eq_lintegral_mul _ mW mIS]
    have h : (∫⁻ z, f (P z,(oyRankTwoCarrierStep T x z.1 z.2).2) ∂μ) =
        C * ∫⁻ p, (∫⁻ w, A p * V (p,w) * F (p,w)) ∂M :=
      lintegral_oyRankTwoCarrierShift_feynmanKac hT x F mF hfS
    change (∫⁻ z, f (P z,(oyRankTwoCarrierStep T x z.1 z.2).2) ∂μ) = _
    rw [h]
    have mZ : Measurable (fun z : Ω × ℝ ↦ V z * F z) := mV.mul mF
    have hA (p : Ω) : ∫⁻ w, A p * V (p,w) * F (p,w) =
        A p * ∫⁻ w, V (p,w)*F (p,w) := by
      simp_rw [mul_assoc]
      exact lintegral_const_mul _ (mZ.comp measurable_prodMk_left)
    simp_rw [hA]
    have mInt (p : Ω) : Measurable (fun w ↦ V (p,w)*F (p,w)) := mZ.comp measurable_prodMk_left
    have hMul : Measurable (fun p : Ω ↦ A p * ∫⁻ w, V (p,w)*F (p,w)) :=
      ((measurable_matsumotoYorPrimitive T).const_mul _).neg.exp.ennreal_ofReal.mul mZ.lintegral_prod_right'
    rw [←lintegral_const_mul C hMul]
    apply lintegral_congr
    intro p
    have hD : K (S p) = volume.withDensity (fun w ↦ (B p)⁻¹*V (p,w)) := by
      rw [show K (S p) = _ from Kernel.comap_apply _ _ _,he,oyRankTwoHiddenKernel_eq_withDensity]
    have mG : Measurable (fun w ↦ (B p)⁻¹*V (p,w)) :=
      (mV.comp measurable_prodMk_left).const_mul _
    have mF' : Measurable (fun w ↦ f (S p,w)) := mf.comp measurable_prodMk_left
    change C*(A p*∫⁻ w, V (p,w)*F (p,w)) = C*A p*B p*(∫⁻ w, f (S p,w) ∂K (S p))
    rw [hD,lintegral_withDensity_eq_lintegral_mul _ mG mF']
    change C*(A p*∫⁻ w, V (p,w)*F (p,w)) =
      C*A p*B p*(∫⁻ w, ((B p)⁻¹*V (p,w))*F (p,w))
    simp_rw [mul_assoc ((B p)⁻¹)]
    rw [lintegral_const_mul _ (mInt p)]
    have hB : B p * (B p)⁻¹ = 1 := ENNReal.mul_inv_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (oyRankTwoHiddenGroundState_pos _)) ENNReal.ofReal_ne_top
    calc
      _ = C*A p*(B p*(B p)⁻¹)*(∫⁻ w, V (p,w)*F (p,w)) := by rw [hB,mul_one,mul_assoc]
      _ = _ := by ac_rfl
  have hMarg := congrArg (Measure.map Prod.fst) hJoint
  rw [Measure.map_map measurable_fst (mP.prodMk (measurable_oyRankTwoCarrierStep T x).snd)] at hMarg
  change μ.map P = (((M.withDensity W).map S).compProd K).fst at hMarg
  rw [Measure.fst_compProd] at hMarg
  rw [hMarg]
  exact hJoint

end HalfSpaceKPZ.Polymer
