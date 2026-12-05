module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCarrierTransport

/-! # The unpinned relative Toda Feynman–Kac weight from the carrier -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical

namespace HalfSpaceKPZ.Polymer

theorem measurable_oyRankTwoHiddenWeight :
    Measurable (fun p : ℝ × ℝ ↦ oyRankTwoHiddenWeight p.1 p.2) := by
  unfold oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
  fun_prop

theorem oyRankTwoHiddenKernel_eq_withDensity (x : ℝ) :
    oyRankTwoHiddenKernel x = volume.withDensity (fun v ↦
      (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹ * ENNReal.ofReal (oyRankTwoHiddenWeight x v)) := by
  have m : Measurable oyRankTwoHiddenENNWeight := measurable_oyRankTwoHiddenWeight.ennreal_ofReal
  rw [oyRankTwoHiddenKernel,normalizedWeightedSectionKernel_apply volume m]
  congr 1
  have hMass : weightedSectionMass volume oyRankTwoHiddenENNWeight x =
      ENNReal.ofReal (oyRankTwoHiddenGroundState x) := by
    unfold weightedSectionMass oyRankTwoHiddenGroundState oyRankTwoHiddenENNWeight
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_oyRankTwoHiddenWeight x)
      (ae_of_all _ fun _ ↦ (exp_pos _).le)).symm
  rw [hMass]
  rfl

theorem measurable_rankTwoCarrierLikelihood (T : ℝ≥0) (hT : 0 < T) (x : ℝ) :
    Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ matsumotoYorShiftLikelihood (exp (z.1-x)) (T:ℝ) z.2) := by
  let D (z : ℝ × C(ℝ≥0,ℝ)) := exp (z.1-x)
  let H (z : ℝ × C(ℝ≥0,ℝ)) := 1-D z*matsumotoYorPrimitive z.2 T
  have mB : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ z.2) := measurable_snd
  have mV : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ z.1) := measurable_fst
  have mD : Measurable D := (mV.sub_const x).exp
  have mH : Measurable H := (mD.mul ((measurable_matsumotoYorPrimitive T).comp mB)).const_sub 1
  have mP := (ContinuousMap.measurable_eval (Y := ℝ) T).comp mB
  have mExp : Measurable (fun z ↦ exp (D z-D z*exp (2*z.2 T)/H z)) :=
    (mD.sub ((mD.mul (mP.const_mul 2).exp).div mH)).exp
  simp_rw [matsumotoYorShiftLikelihood_eq_terminal _ (T:ℝ) (show 0 < (T:ℝ) from hT),Real.toNNReal_coe]
  exact ((mExp.div mH).ennreal_ofReal).ite (measurableSet_lt measurable_const mH) measurable_const

/-- The stopped finite-start path and its hidden endpoint have the
same terminal hidden weight as the endpoint formula, tested jointly
with the entire shifted path through time `T`. -/
theorem lintegral_oyRankTwoCarrierShift_feynmanKac {T : ℝ≥0} (hT : 0 < T) (x : ℝ)
    (f : C(ℝ≥0,ℝ) × ℝ → ℝ≥0∞) (mf : Measurable f)
    (hStop : ∀ p w, f (matsumotoYorStop T p,w) = f (p,w)) :
    (∫⁻ z, f (matsumotoYorShift (exp (z.1-x)) (exp_pos _).le (matsumotoYorHalfPath z.2),
      (oyRankTwoCarrierStep T x z.1 z.2).2) ∂(oyRankTwoHiddenKernel x).prod brownianPathLaw) =
      (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹ *
        ∫⁻ p, (∫⁻ w : ℝ, ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) *
          ENNReal.ofReal (oyRankTwoHiddenWeight (x-p T) w) * f (p,w)) ∂matsumotoYorBrownianLaw := by
  let M := matsumotoYorBrownianLaw
  let P := brownianPathLaw
  let W (v : ℝ) := ENNReal.ofReal (oyRankTwoHiddenWeight x v)
  let C := (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹
  let L (v : ℝ) (p : C(ℝ≥0,ℝ)) := matsumotoYorShiftLikelihood (exp (v-x)) (T:ℝ) p
  let D (v : ℝ) (p : C(ℝ≥0,ℝ)) := matsumotoYorShift (exp (v-x)) (exp_pos _).le
    (matsumotoYorHalfPath p)
  let F (v : ℝ) (p : C(ℝ≥0,ℝ)) := f (p,(oyRankTwoCarrierTransport T x v p).2)
  let Φ (z : ℝ × C(ℝ≥0,ℝ)) := W z.1 * (L z.1 z.2*F z.1 z.2)
  have mW : Measurable W := (measurable_oyRankTwoHiddenWeight.comp measurable_prodMk_left).ennreal_ofReal
  have mL : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ L z.1 z.2) := measurable_rankTwoCarrierLikelihood T hT x
  have mF : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ F z.1 z.2) :=
    mf.comp (measurable_snd.prodMk (measurable_oyRankTwoCarrierTransport T x).snd)
  have mΦ : Measurable Φ := (mW.comp measurable_fst).mul (mL.mul mF)
  let G (z : ℝ × C(ℝ≥0,ℝ)) := f (D z.1 z.2,(oyRankTwoCarrierStep T x z.1 z.2).2)
  have mD : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ D z.1 z.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have mHalf : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ matsumotoYorHalfPath z.2) :=
      measurable_matsumotoYorHalfPath.comp measurable_snd
    have mA := (measurable_matsumotoYorPrimitive t).comp mHalf
    have mB := (ContinuousMap.measurable_eval t).comp mHalf
    exact mB.sub (((measurable_fst.sub_const x).exp.mul mA).const_add 1).log
  have mG : Measurable G := mf.comp (mD.prodMk (measurable_oyRankTwoCarrierStep T x).snd)
  rw [lintegral_prod _ mG.aemeasurable,oyRankTwoHiddenKernel_eq_withDensity]
  change (∫⁻ v, (∫⁻ p, G (v,p) ∂P) ∂volume.withDensity (fun v ↦ C*W v)) = _
  have mI : Measurable (fun v ↦ ∫⁻ p, G (v,p) ∂P) := mG.lintegral_prod_right'
  have mW' : Measurable (fun v ↦ C*W v) := mW.const_mul C
  rw [lintegral_withDensity_eq_lintegral_mul _ mW' mI]
  change (∫⁻ v, (C*W v)*(∫⁻ p, G (v,p) ∂P)) = _
  have hStep (v : ℝ) : (∫⁻ p, G (v,p) ∂P) =
      ∫⁻ p, L v p*F v p ∂M := lintegral_oyRankTwoCarrierShift T hT x v f mf hStop
  simp_rw [hStep]
  change (∫⁻ v, (C*W v)*(∫⁻ p, L v p*F v p ∂M)) = _
  have hΦ (v : ℝ) : W v*(∫⁻ p, L v p*F v p ∂M) = ∫⁻ p, Φ (v,p) ∂M := by
    exact (lintegral_const_mul _ ((mL.mul mF).comp measurable_prodMk_left)).symm
  simp_rw [mul_assoc,hΦ]
  rw [lintegral_const_mul _ mΦ.lintegral_prod_right',lintegral_lintegral_swap mΦ.aemeasurable]
  congr 1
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
        f (p,oyRankTwoHiddenTransport x A b v) := by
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
  simpa only [mul_assoc] using lintegral_oyRankTwoHiddenTransport x A b hA (fun w ↦ f (p,w))

/-- After averaging the initial hidden link, the exact joint terminal
law uses an unpinned Brownian Feynman–Kac weight and the final hidden
weight. The remaining pinning is an ordinary Brownian disintegration. -/
theorem lintegral_oyRankTwoCarrierStep_feynmanKac {T : ℝ≥0} (hT : 0 < T) (x : ℝ)
    (f : ℝ × ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z, f (oyRankTwoCarrierStep T x z.1 z.2) ∂(oyRankTwoHiddenKernel x).prod brownianPathLaw) =
      (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹ *
        ∫⁻ p, (∫⁻ w : ℝ, ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) *
          ENNReal.ofReal (oyRankTwoHiddenWeight (x-p T) w) * f (x-p T,w)) ∂matsumotoYorBrownianLaw := by
  let F (p : C(ℝ≥0,ℝ) × ℝ) := f (x-p.1 T,p.2)
  have mF : Measurable F := mf.comp
    ((((ContinuousMap.measurable_eval T).comp measurable_fst).const_sub x).prodMk measurable_snd)
  have hStop (p : C(ℝ≥0,ℝ)) (w : ℝ) : F (matsumotoYorStop T p,w) = F (p,w) := by
    change f (x-p (min T T),w) = _
    rw [min_self]
  have hStep (p : ℝ × C(ℝ≥0,ℝ)) :
      f (oyRankTwoCarrierStep T x p.1 p.2) =
        F (matsumotoYorShift (exp (p.1-x)) (exp_pos _).le (matsumotoYorHalfPath p.2),
          (oyRankTwoCarrierStep T x p.1 p.2).2) := by
    rw [oyRankTwoCarrierStep_eq_transport]
    rfl
  simp_rw [hStep]
  exact lintegral_oyRankTwoCarrierShift_feynmanKac hT x F mF hStop

/-- Integrating out the terminal hidden coordinate leaves the Doob
ground-state ratio and the stopped Brownian Feynman–Kac weight. -/
theorem lintegral_oyRankTwoCarrierShift_visible_feynmanKac {T : ℝ≥0} (hT : 0 < T) (x : ℝ)
    (f : C(ℝ≥0,ℝ) → ℝ≥0∞) (mf : Measurable f)
    (hStop : ∀ p, f (matsumotoYorStop T p) = f p) :
    (∫⁻ z, f (matsumotoYorShift (exp (z.1-x)) (exp_pos _).le (matsumotoYorHalfPath z.2))
      ∂(oyRankTwoHiddenKernel x).prod brownianPathLaw) =
      (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹ *
        ∫⁻ p, ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) *
          ENNReal.ofReal (oyRankTwoHiddenGroundState (x-p T)) * f p ∂matsumotoYorBrownianLaw := by
  let F (z : C(ℝ≥0,ℝ) × ℝ) := f z.1
  change (∫⁻ z, F (matsumotoYorShift (exp (z.1-x)) (exp_pos _).le (matsumotoYorHalfPath z.2),
    (oyRankTwoCarrierStep T x z.1 z.2).2) ∂(oyRankTwoHiddenKernel x).prod brownianPathLaw) = _
  rw [lintegral_oyRankTwoCarrierShift_feynmanKac hT x F (mf.comp measurable_fst) (fun p _ ↦ hStop p)]
  congr 1
  apply lintegral_congr
  intro p
  let A := ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T)))
  let V (w : ℝ) := ENNReal.ofReal (oyRankTwoHiddenWeight (x-p T) w)
  have mV : Measurable V := (measurable_oyRankTwoHiddenWeight.comp measurable_prodMk_left).ennreal_ofReal
  change (∫⁻ w, A*V w*f p) = A*ENNReal.ofReal (oyRankTwoHiddenGroundState (x-p T))*f p
  have hV : (∫⁻ w, V w) = ENNReal.ofReal (oyRankTwoHiddenGroundState (x-p T)) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_oyRankTwoHiddenWeight (x-p T))
      (ae_of_all _ fun _ ↦ (exp_pos _).le)).symm
  simp_rw [mul_right_comm A (V _) (f p)]
  rw [lintegral_const_mul (A*f p) mV,hV]
  ac_rfl

end HalfSpaceKPZ.Polymer
