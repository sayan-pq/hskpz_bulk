module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCarrierMarkov

/-! # The visible Markov continuation from the full hidden-coordinate filter -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

theorem measurable_oyRankTwoCarrierStep_joint (T : ℝ≥0) :
    Measurable (fun z : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦ oyRankTwoCarrierStep T z.1.1 z.1.2 z.2) := by
  let A (p : C(ℝ≥0,ℝ)) := matsumotoYorPrimitive (matsumotoYorHalfPath p) T
  let B (p : C(ℝ≥0,ℝ)) := matsumotoYorHalfPath p T
  have mA : Measurable A := (measurable_matsumotoYorPrimitive T).comp measurable_matsumotoYorHalfPath
  have mB : Measurable B := (ContinuousMap.measurable_eval T).comp measurable_matsumotoYorHalfPath
  have hEq (x v : ℝ) (p : C(ℝ≥0,ℝ)) :
      oyRankTwoCarrierStep T x v p = (log (exp (x+v)+exp (2*v)*A p)-(v+B p),v+B p) := by
    have hA : (∫ t in (0:ℝ)..(T:ℝ), exp (2*(v+p t.toNNReal/√2))) = exp (2*v)*A p := by
      unfold A matsumotoYorPrimitive
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      change exp (2*(v+p t.toNNReal/√2)) = exp (2*v)*exp (2*matsumotoYorHalfPath p t.toNNReal)
      simp only [matsumotoYorHalfPath,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
      rw [mul_add,exp_add]
      rw [mul_comm v (2:ℝ)]
    have hB : B p = p T/√2 := by
      simp only [B,matsumotoYorHalfPath,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    unfold oyRankTwoCarrierStep
    change (log (exp (x+v)+(∫ t in (0:ℝ)..(T:ℝ), exp (2*(v+p t.toNNReal/√2))))-
        (v+p (T:ℝ).toNNReal/√2),v+p (T:ℝ).toNNReal/√2) = _
    rw [hA,hB,Real.toNNReal_coe]
  simp_rw [hEq]
  have mX : Measurable (fun z : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦ z.1.1) := measurable_fst.comp measurable_fst
  have mV : Measurable (fun z : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦ z.1.2) := measurable_snd.comp measurable_fst
  have mP : Measurable (fun z : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦ z.2) := measurable_snd
  have mNewV := mV.add (mB.comp mP)
  exact ((((mX.add mV).exp.add ((mV.const_mul 2).exp.mul (mA.comp mP))).log).sub mNewV).prodMk mNewV

/-- The full visible history of the scalar Brownian carrier. -/
@[expose] def oyRankTwoCarrierHistory (t : ℝ) (p : C(ℝ≥0,ℝ)) : Ioc (0:ℝ) t → ℝ :=
  matsumotoYorVisiblePast (t := t) (matsumotoYorHalfPath p)

/-- Reverse filtering at a positive time, now for the scalar standard
Brownian driver that appears in the continuation law. -/
theorem map_oyRankTwoCarrierHistory_hidden (t : ℝ) (ht : 0 < t) :
    let V := oyRankTwoCarrierHistory t
    let H (p : C(ℝ≥0,ℝ)) := matsumotoYorHalfPath p t.toNNReal
    let e (x : Ioc (0:ℝ) t → ℝ) := x ⟨t,ht,le_rfl⟩
    brownianPathLaw.map (fun p ↦ (V p,H p)) =
      (brownianPathLaw.map V).compProd (oyRankTwoHiddenKernel.comap e (measurable_pi_apply _)) := by
  intro V H e
  let M := matsumotoYorBrownianLaw
  let P := matsumotoYorHalfPath
  let A := matsumotoYorVisiblePast (t := t)
  let B (p : C(ℝ≥0,ℝ)) := p t.toNNReal
  have mA : Measurable A := measurable_matsumotoYorVisiblePast t
  have mB : Measurable B := ContinuousMap.measurable_eval _
  have mP := measurable_matsumotoYorHalfPath
  change brownianPathLaw.map ((fun p ↦ (A p,B p)) ∘ P) =
    (brownianPathLaw.map (A ∘ P)).compProd (oyRankTwoHiddenKernel.comap e (measurable_pi_apply _))
  rw [←Measure.map_map (mA.prodMk mB) mP,←Measure.map_map mA mP]
  exact matsumotoYorFullPastFilterLaw_of_adaptedQuasiInvariance matsumotoYorAdaptedQuasiInvariance t ht

theorem oyRankTwoCarrierHistory_time (T : ℝ≥0) (hT : 0 < T) (p : C(ℝ≥0,ℝ)) :
    (oyRankTwoCarrierHistory (T:ℝ) p ⟨T,show (0:ℝ) < T from hT,le_rfl⟩,
      matsumotoYorHalfPath p T) = oyRankTwoCarrierEntrance T p := by
  unfold oyRankTwoCarrierHistory matsumotoYorVisiblePast matsumotoYorVisible oyRankTwoCarrierEntrance matsumotoYorPrimitive
  simp only [matsumotoYorHalfPath,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm,Real.toNNReal_coe]

private theorem oyRankTwoCarrierHistory_hidden_stop (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    (oyRankTwoCarrierHistory T (matsumotoYorStop T p), matsumotoYorHalfPath (matsumotoYorStop T p) T) =
      (oyRankTwoCarrierHistory T p,matsumotoYorHalfPath p T) := by
  have hHalf : matsumotoYorHalfPath (matsumotoYorStop T p) = matsumotoYorStop T (matsumotoYorHalfPath p) := by
    ext s
    rfl
  unfold oyRankTwoCarrierHistory
  rw [hHalf]
  apply Prod.ext
  · have h := congrArg (fun z : (Ioc (0:ℝ) (T:ℝ) → ℝ) × ℝ ↦ z.1)
      (matsumotoYorJointReciprocal_stop (T:ℝ) (matsumotoYorHalfPath p))
    simpa only [matsumotoYorJointReciprocal,Real.toNNReal_coe] using h
  · change matsumotoYorHalfPath p (min T T) = _
    rw [min_self]

/-- The next visible observation is distributed by the initialized
carrier transition conditional on the complete visible history. -/
theorem map_oyRankTwoCarrierHistory_next {T U : ℝ≥0} (hT : 0 < T)
    (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (hK : ∀ x, ((oyRankTwoHiddenKernel x).prod brownianPathLaw).map
      (fun p ↦ (oyRankTwoCarrierStep U x p.1 p.2).1) = K x) :
    let V := oyRankTwoCarrierHistory (T:ℝ)
    let e (x : Ioc (0:ℝ) (T:ℝ) → ℝ) := x ⟨T,show (0:ℝ) < T from hT,le_rfl⟩
    brownianPathLaw.map (fun p ↦ (V p,(oyRankTwoCarrierEntrance (T+U) p).1)) =
      (brownianPathLaw.map V).compProd (K.comap e (measurable_pi_apply _)) := by
  intro V e
  let P := brownianPathLaw
  let X := Ioc (0:ℝ) (T:ℝ) → ℝ
  let J (p : C(ℝ≥0,ℝ)) : X × ℝ := (V p,matsumotoYorHalfPath p T)
  let R (z : (X × ℝ) × C(ℝ≥0,ℝ)) : X × ℝ :=
    (z.1.1,(oyRankTwoCarrierStep U (e z.1.1) z.1.2 z.2).1)
  let H := oyRankTwoHiddenKernel.comap e (measurable_pi_apply _)
  let C := K.comap e (measurable_pi_apply _)
  have me : Measurable e := measurable_pi_apply _
  have mV : Measurable V := (measurable_matsumotoYorVisiblePast (T:ℝ)).comp measurable_matsumotoYorHalfPath
  have mJ : Measurable J := mV.prodMk ((ContinuousMap.measurable_eval T).comp measurable_matsumotoYorHalfPath)
  have mR : Measurable R := by
    have mFirst : Measurable (fun z : (X × ℝ) × C(ℝ≥0,ℝ) ↦ z.1.1) := measurable_fst.comp measurable_fst
    have mHidden : Measurable (fun z : (X × ℝ) × C(ℝ≥0,ℝ) ↦ z.1.2) := measurable_snd.comp measurable_fst
    have mPath : Measurable (fun z : (X × ℝ) × C(ℝ≥0,ℝ) ↦ z.2) := measurable_snd
    have mH := ((me.comp mFirst).prodMk mHidden).prodMk mPath
    exact mFirst.prodMk
      (measurable_fst.comp ((measurable_oyRankTwoCarrierStep_joint U).comp mH))
  have mT := measurable_matsumotoYorStop T
  have mU := measurable_shiftedBrownianPath T
  have hJ (p : C(ℝ≥0,ℝ)) : J (matsumotoYorStop T p) = J p := oyRankTwoCarrierHistory_hidden_stop T p
  have hProd : P.map (fun p ↦ (J p,shiftedBrownianPath T p)) = (P.map J).prod P := by
    have h := congrArg (Measure.map (Prod.map J (id : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ))))
      (map_brownianPathLaw_stop_shift T)
    rw [Measure.map_map (mJ.prodMap measurable_id) (mT.prodMk mU),
      ←Measure.map_prod_map _ _ mJ measurable_id,Measure.map_map mJ mT,Measure.map_id] at h
    simpa only [Function.comp_def,Prod.map_apply,id_eq,hJ] using h
  have hFilter : P.map J = (P.map V).compProd H := by
    simpa only [Real.toNNReal_coe] using map_oyRankTwoCarrierHistory_hidden (T:ℝ) (show (0:ℝ)<T from hT)
  have hR (p : C(ℝ≥0,ℝ)) : (V p,(oyRankTwoCarrierEntrance (T+U) p).1) = R (J p,shiftedBrownianPath T p) := by
    rw [oyRankTwoCarrierEntrance_add hT]
    unfold R J
    rw [←oyRankTwoCarrierHistory_time T hT p]
  change P.map (fun p ↦ (V p,(oyRankTwoCarrierEntrance (T+U) p).1)) = (P.map V).compProd C
  simp_rw [hR]
  change P.map (R ∘ fun p ↦ (J p,shiftedBrownianPath T p)) = _
  rw [←Measure.map_map mR (mJ.prodMk mU),hProd,hFilter]
  let _ : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  apply Measure.ext
  intro s hs
  let f : ((X × ℝ) × C(ℝ≥0,ℝ)) → ℝ≥0∞ := (R ⁻¹' s).indicator 1
  have mf : Measurable f := measurable_const.indicator (mR hs)
  rw [Measure.map_apply mR hs,←lintegral_indicator_one (mR hs)]
  change (∫⁻ z, f z ∂((P.map V).compProd H).prod P) = _
  rw [lintegral_prod _ mf.aemeasurable,Measure.lintegral_compProd mf.lintegral_prod_right',
    Measure.compProd_apply hs]
  apply lintegral_congr
  intro y
  let A (z : ℝ × C(ℝ≥0,ℝ)) := (oyRankTwoCarrierStep U (e y) z.1 z.2).1
  have mA : Measurable A := measurable_fst.comp (measurable_oyRankTwoCarrierStep U (e y))
  have mRA : Measurable (fun z : ℝ × C(ℝ≥0,ℝ) ↦ f ((y,z.1),z.2)) :=
    mf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  change (∫⁻ v, ∫⁻ p, f ((y,v),p) ∂P ∂H y) = _
  rw [Kernel.comap_apply]
  rw [←lintegral_prod _ mRA.aemeasurable]
  have hF : (fun z : ℝ × C(ℝ≥0,ℝ) ↦ f ((y,z.1),z.2)) = (A ⁻¹' (Prod.mk y ⁻¹' s)).indicator 1 := by
    funext z
    by_cases hz : (y,A z) ∈ s <;> simp [f,R,A,hz]
  rw [hF,lintegral_indicator_one (mA (measurable_prodMk_left hs)),
    ←Measure.map_apply mA (measurable_prodMk_left hs),hK,Kernel.comap_apply]

end HalfSpaceKPZ.Polymer
