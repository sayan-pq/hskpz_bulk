module

public import HalfSpaceKPZ.Polymer.MatsumotoYorReciprocalKernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Isolating the stochastic quasi-invariance needed for OY filtering -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- Stopping a path at the terminal horizon leaves its complete
preceding history unchanged. -/
@[expose] def matsumotoYorStop (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  p.comp ⟨fun s ↦ min s T,continuous_id.min continuous_const⟩

theorem measurable_matsumotoYorStop (T : ℝ≥0) : Measurable (matsumotoYorStop T) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ ↦ ContinuousMap.measurable_eval _

private theorem matsumotoYorPrimitive_stop {T s : ℝ≥0} (hs : s ≤ T) (p : C(ℝ≥0,ℝ)) :
    matsumotoYorPrimitive (matsumotoYorStop T p) s = matsumotoYorPrimitive p s := by
  unfold matsumotoYorPrimitive
  apply intervalIntegral.integral_congr
  intro t ht
  change exp (2*p (min t.toNNReal T)) = exp (2*p t.toNNReal)
  have h : t ≤ (s:ℝ) := ((uIcc_of_le s.coe_nonneg ▸ ht) : t ∈ Icc (0:ℝ) (s:ℝ)).2
  have htS : t.toNNReal ≤ s := by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal h
  rw [min_eq_left (htS.trans hs)]

/-- The complete observed history and the reciprocal terminal state. -/
@[expose] def matsumotoYorJointReciprocal (t : ℝ) (p : C(ℝ≥0,ℝ)) : (Ioc (0:ℝ) t → ℝ) × ℝ :=
  (matsumotoYorVisiblePast p,matsumotoYorReciprocal p t.toNNReal)

theorem measurable_matsumotoYorJointReciprocal (t : ℝ) : Measurable (matsumotoYorJointReciprocal t) :=
  (measurable_matsumotoYorVisiblePast t).prodMk (measurable_matsumotoYorReciprocal _)

theorem matsumotoYorJointReciprocal_stop (t : ℝ) (p : C(ℝ≥0,ℝ)) :
    matsumotoYorJointReciprocal t (matsumotoYorStop t.toNNReal p) = matsumotoYorJointReciprocal t p := by
  apply Prod.ext
  · funext s
    have hs : s.val.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal s.property.2
    change log (matsumotoYorPrimitive (matsumotoYorStop t.toNNReal p) s.val.toNNReal) -
      p (min s.val.toNNReal t.toNNReal) = log (matsumotoYorPrimitive p s.val.toNNReal)-p s.val.toNNReal
    rw [matsumotoYorPrimitive_stop hs,min_eq_left hs]
  · change (matsumotoYorPrimitive (matsumotoYorStop t.toNNReal p) t.toNNReal)⁻¹ =
      (matsumotoYorPrimitive p t.toNNReal)⁻¹
    rw [matsumotoYorPrimitive_stop le_rfl]

theorem matsumotoYorJointReciprocal_shift (c : ℝ) (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t)
    (p : C(ℝ≥0,ℝ)) :
    matsumotoYorJointReciprocal t (matsumotoYorShift c hc p) =
      ((matsumotoYorJointReciprocal t p).1,(matsumotoYorJointReciprocal t p).2+c) :=
  Prod.ext (matsumotoYorVisiblePast_shift c hc p) (matsumotoYorReciprocal_shift c hc p (Real.toNNReal_pos.mpr ht))

/-- The adapted shift likelihood expressed in the reciprocal coordinate.
The numerator vanishes on the inaccessible side of the shifted window. -/
@[expose] def matsumotoYorShiftLikelihood (c t : ℝ) (p : C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  let r := matsumotoYorReciprocal p t.toNNReal
  let x := matsumotoYorVisible p t.toNNReal
  matsumotoYorReciprocalWeight (x,r-c) / matsumotoYorReciprocalWeight (x,r)

theorem measurable_matsumotoYorShiftLikelihood (c t : ℝ) :
    Measurable (matsumotoYorShiftLikelihood c t) := by
  unfold matsumotoYorShiftLikelihood
  have mx := measurable_matsumotoYorVisible t.toNNReal
  have mr := measurable_matsumotoYorReciprocal t.toNNReal
  exact (measurable_matsumotoYorReciprocalWeight.comp (mx.prodMk (mr.sub_const c))).div
    (measurable_matsumotoYorReciprocalWeight.comp (mx.prodMk mr))

/-- The single stochastic input for the adapted route. This compares
only the path up to the terminal time. -/
@[expose] def MatsumotoYorAdaptedQuasiInvariance : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ (c : ℝ) (hc : 0 < c),
    matsumotoYorBrownianLaw.map (matsumotoYorStop t.toNNReal ∘ matsumotoYorShift c hc.le) =
      (matsumotoYorBrownianLaw.withDensity (matsumotoYorShiftLikelihood c t)).map
        (matsumotoYorStop t.toNNReal)

private theorem matsumotoYorShiftLikelihood_mul_density (c t : ℝ) (ht : 0 < t)
    (p : C(ℝ≥0,ℝ)) :
    let s := t.toNNReal
    let x := matsumotoYorVisible p s
    let r := matsumotoYorReciprocal p s
    matsumotoYorShiftLikelihood c t p*matsumotoYorReciprocalDensity (x,r) =
      matsumotoYorReciprocalDensity (x,r-c) := by
  intro s x r
  have hr : 0 < r := inv_pos.mpr (matsumotoYorPrimitive_pos p
    (NNReal.coe_pos.mpr (Real.toNNReal_pos.mpr ht)))
  have hw : matsumotoYorReciprocalWeight (x,r) ≠ 0 := by
    unfold matsumotoYorReciprocalWeight
    rw [ite_eq_left hr]
    exact (ENNReal.ofReal_pos.mpr (div_pos (exp_pos _) hr)).ne'
  have htop : matsumotoYorReciprocalWeight (x,r) ≠ ∞ := by
    unfold matsumotoYorReciprocalWeight
    rw [ite_eq_left hr]
    exact ENNReal.ofReal_ne_top
  let C := (weightedSectionMass volume oyRankTwoHiddenENNWeight x)⁻¹
  let W := matsumotoYorReciprocalWeight (x,r-c)
  let U := matsumotoYorReciprocalWeight (x,r)
  change W/U*(C*U) = C*W
  rw [div_eq_mul_inv]
  calc
    _ = C*W*(U⁻¹*U) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hw htop,mul_one]

private theorem matsumotoYor_weighted_shifts_of_quasiInvariance
    (h : MatsumotoYorAdaptedQuasiInvariance) (t : ℝ) (ht : 0 < t)
    (c : ℝ) (hc : 0 < c) (F : (Ioc (0:ℝ) t → ℝ) × ℝ → ℝ≥0∞) (mF : Measurable F) :
    let V := matsumotoYorBrownianLaw.map (matsumotoYorJointReciprocal t)
    let P (z : (Ioc (0:ℝ) t → ℝ) × ℝ) := matsumotoYorReciprocalDensity (z.1 ⟨t,ht,le_rfl⟩,z.2)
    (∫⁻ z, F (z.1,z.2+c)*P (z.1,z.2+c) ∂V) =
      ∫⁻ z, F z*P (z.1,z.2-c) ∂V := by
  intro V P
  let J := matsumotoYorJointReciprocal t
  let M := matsumotoYorBrownianLaw
  let S := matsumotoYorStop t.toNNReal
  let T := matsumotoYorShift c hc.le
  let D := matsumotoYorShiftLikelihood c t
  have mJ := measurable_matsumotoYorJointReciprocal t
  have mT := measurable_matsumotoYorShift c hc.le
  have mD := measurable_matsumotoYorShiftLikelihood c t
  have mS := measurable_matsumotoYorStop t.toNNReal
  have mP : Measurable P := measurable_matsumotoYorReciprocalDensity.comp
    (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  have hS : J ∘ S = J := funext (matsumotoYorJointReciprocal_stop t)
  have hRN : M.map (J ∘ T) = (M.withDensity D).map J := by
    have hh := congrArg (Measure.map J) (h t ht c hc)
    change (M.map (S ∘ T)).map J = ((M.withDensity D).map S).map J at hh
    rw [Measure.map_map mJ (mS.comp mT),Measure.map_map mJ mS,← Function.comp_assoc,hS] at hh
    exact hh
  let G (z : (Ioc (0:ℝ) t → ℝ) × ℝ) := F z * P z
  let R (z : (Ioc (0:ℝ) t → ℝ) × ℝ) := (z.1,z.2+c)
  let Q (z : (Ioc (0:ℝ) t → ℝ) × ℝ) := F z*P (z.1,z.2-c)
  let mG : Measurable G := mF.mul mP
  let mR : Measurable R := measurable_fst.prodMk (measurable_snd.add_const c)
  let mQ : Measurable Q := mF.mul (mP.comp (measurable_fst.prodMk (measurable_snd.sub_const c)))
  change (∫⁻ z, (G ∘ R) z ∂M.map J) = ∫⁻ z, Q z ∂M.map J
  rw [lintegral_map (mG.comp mR) mJ,lintegral_map mQ mJ]
  have hEq : (G ∘ R) ∘ J = G ∘ (J ∘ T) := funext fun p ↦
    congrArg G (matsumotoYorJointReciprocal_shift c hc.le ht p).symm
  change (∫⁻ p, ((G ∘ R) ∘ J) p ∂M) = _
  rw [hEq]
  change (∫⁻ p, G ((J ∘ T) p) ∂M) = _
  have mJT : Measurable (J ∘ T) := mJ.comp mT
  have mJ' : Measurable J := mJ
  rw [← lintegral_map mG mJT,hRN,lintegral_map mG mJ']
  change (∫⁻ p, (G ∘ J) p ∂M.withDensity D) = _
  have mD' : Measurable D := mD
  rw [lintegral_withDensity_eq_lintegral_mul M mD' (mG.comp mJ')]
  apply lintegral_congr
  intro p
  change D p * (F (J p)*P (J p)) = F (J p)*P ((J p).1,(J p).2-c)
  rw [show D p*(F (J p)*P (J p)) = F (J p)*(D p*P (J p)) by ac_rfl]
  have hp := matsumotoYorShiftLikelihood_mul_density c t ht p
  exact congrArg (F (J p) * ·) hp

/-- The adapted path quasi-invariance implies the full observed-past
filtering law, with exactly the Givental hidden-coordinate kernel. -/
theorem matsumotoYorFullPastFilterLaw_of_adaptedQuasiInvariance
    (h : MatsumotoYorAdaptedQuasiInvariance) : MatsumotoYorFullPastFilterLaw := by
  intro t ht E
  let M := matsumotoYorBrownianLaw
  let V := matsumotoYorVisiblePast (t := t)
  let J := matsumotoYorJointReciprocal t
  let N := M.map J
  let x (z : Ioc (0:ℝ) t → ℝ) := z ⟨t,ht,le_rfl⟩
  let K := oyRankTwoHiddenKernel.comap x (measurable_pi_apply _)
  let P (z : (Ioc (0:ℝ) t → ℝ) × ℝ) := matsumotoYorReciprocalDensity (x z.1,z.2)
  let H (z : (Ioc (0:ℝ) t → ℝ) × ℝ) := (z.1,matsumotoYorReciprocalToHidden (x z.1) z.2)
  have mV := measurable_matsumotoYorVisiblePast t
  have mJ := measurable_matsumotoYorJointReciprocal t
  have mP : Measurable P := measurable_matsumotoYorReciprocalDensity.comp
    (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  have mH : Measurable H := by
    unfold H matsumotoYorReciprocalToHidden
    exact measurable_fst.prodMk (((measurable_pi_apply _).comp measurable_fst).neg.sub
      (Real.measurable_log.comp measurable_snd))
  have hJN : H ∘ J = fun p ↦ (V p,p t.toNNReal) := by
    funext p
    change (V p,matsumotoYorReciprocalToHidden (matsumotoYorVisible p t.toNNReal)
      (matsumotoYorReciprocal p t.toNNReal)) = (V p,p t.toNNReal)
    rw [show matsumotoYorReciprocalToHidden (matsumotoYorVisible p t.toNNReal)
      (matsumotoYorReciprocal p t.toNNReal) = p t.toNNReal from
        (matsumotoYorHidden_eq_visible_reciprocal p t.toNNReal).symm]
  let : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  have hk : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (oyRankTwoHiddenKernel.comap x _))
  change M.map (fun p ↦ (V p,p t.toNNReal)) = (M.map V).compProd K
  rw [← hJN,← Measure.map_map mH mJ]
  ext I mI
  let φ : (Ioc (0:ℝ) t → ℝ) × ℝ → ℝ≥0∞ := (H ⁻¹' I).indicator 1
  have mφ : Measurable φ := measurable_const.indicator (mH mI)
  rw [Measure.map_apply mH mI,← lintegral_indicator_one (mH mI)]
  change (∫⁻ z, φ z ∂N) = _
  rw [lintegral_eq_conditional_density_of_weighted_shifts N P mP
    (fun z ↦ lintegral_matsumotoYorReciprocalDensity_eq_one (x z))
    (fun c hc F mF ↦ matsumotoYor_weighted_shifts_of_quasiInvariance h t ht c hc F mF) φ mφ,
    Measure.compProd_apply mI]
  have hφ (z : (Ioc (0:ℝ) t → ℝ) × ℝ) :
      (∫⁻ r, φ (z.1,r)*P (z.1,r)) = K z.1 (Prod.mk z.1 ⁻¹' I) := by
    have mφ' : Measurable (fun r ↦ φ (z.1,r)) := mφ.comp measurable_prodMk_left
    have mP' : Measurable (fun r ↦ P (z.1,r)) := mP.comp measurable_prodMk_left
    have mF : Measurable (matsumotoYorHiddenToReciprocal (x z.1)) := by
      unfold matsumotoYorHiddenToReciprocal
      fun_prop
    simp only [mul_comm (φ _)]
    change (∫⁻ r, ((fun v ↦ P (z.1,v)) * fun v ↦ φ (z.1,v)) r) = _
    rw [← lintegral_withDensity_eq_lintegral_mul volume mP' mφ']
    change (∫⁻ r, φ (z.1,r) ∂volume.withDensity (fun r ↦ matsumotoYorReciprocalDensity (x z.1,r))) = _
    rw [← map_oyRankTwoHiddenKernel_eq_reciprocal,lintegral_map mφ' mF]
    have he :
        (fun v ↦ φ (z.1,matsumotoYorHiddenToReciprocal (x z.1) v)) =
          (Prod.mk z.1 ⁻¹' I).indicator 1 := by
      funext v
      change ((H ⁻¹' I).indicator 1) (z.1,matsumotoYorHiddenToReciprocal (x z.1) v) = _
      have hHv : H (z.1,matsumotoYorHiddenToReciprocal (x z.1) v) = (z.1,v) :=
        Prod.ext rfl (matsumotoYorReciprocalToHidden_leftInverse (x z.1) v)
      by_cases hv : (z.1,v) ∈ I <;> simp [hHv,hv]
    rw [he,lintegral_indicator_one (measurable_prodMk_left mI)]
    exact congrArg (fun θ : Measure ℝ ↦ θ (Prod.mk z.1 ⁻¹' I)) (Kernel.comap_apply _ _ _).symm
  simp_rw [hφ]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left mI) mV]
  let g (z : Ioc (0:ℝ) t → ℝ) := K z (Prod.mk z ⁻¹' I)
  have mg : Measurable g := Kernel.measurable_kernel_prodMk_left mI
  change (∫⁻ z, (g ∘ Prod.fst) z ∂M.map J) = ∫⁻ p, g (V p) ∂M
  rw [lintegral_map (mg.comp measurable_fst) mJ]
  rfl

end HalfSpaceKPZ.Polymer
