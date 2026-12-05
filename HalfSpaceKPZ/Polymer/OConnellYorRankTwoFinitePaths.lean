module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoWhittakerTransition

/-! # The continuous two-line carrier from finite and entrance states -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Interval

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

theorem continuous_oyRankTwoCarrierStep_time (x v : ℝ) (p : C(ℝ≥0,ℝ)) :
    Continuous (fun T : ℝ≥0 ↦ oyRankTwoCarrierStep T x v p) := by
  let q : C(ℝ≥0,ℝ) := ⟨fun s ↦ v+p s/√2,continuous_const.add (p.continuous.div_const _)⟩
  have hA : Continuous (fun T : ℝ≥0 ↦ exp (x+v)+matsumotoYorPrimitive q T) :=
    continuous_const.add ((continuous_matsumotoYorPrimitive q).comp continuous_subtypeVal)
  have hP (T : ℝ≥0) : 0 < exp (x+v)+matsumotoYorPrimitive q T :=
    add_pos_of_pos_of_nonneg (exp_pos _) (matsumotoYorPrimitive_nonneg _ T.coe_nonneg)
  have hQ : Continuous (fun T : ℝ≥0 ↦ q T) := q.continuous
  have hEq : (fun T : ℝ≥0 ↦ oyRankTwoCarrierStep T x v p) =
      fun T : ℝ≥0 ↦ (log (exp (x+v)+matsumotoYorPrimitive q T)-q T,q T) := by
    funext T
    simp only [oyRankTwoCarrierStep,matsumotoYorPrimitive,q,ContinuousMap.coe_mk,Real.toNNReal_coe]
  rw [hEq]
  exact ((hA.log fun T ↦ (hP T).ne').sub hQ).prodMk hQ

private theorem continuous_oyRankTwoCarrierEntrance_time (p : C(ℝ≥0,ℝ)) :
    Continuous (fun T : Ioi (0:ℝ) ↦ (oyRankTwoCarrierEntrance T.val.toNNReal p).1) := by
  let q : C(ℝ≥0,ℝ) := ⟨fun s ↦ p s/√2,p.continuous.div_const _⟩
  have hA : Continuous (fun T : Ioi (0:ℝ) ↦ matsumotoYorPrimitive q (T.val.toNNReal:ℝ)) :=
    (continuous_matsumotoYorPrimitive q).comp
      (continuous_subtypeVal.comp (continuous_real_toNNReal.comp continuous_subtypeVal))
  have hP (T : Ioi (0:ℝ)) : 0 < matsumotoYorPrimitive q (T.val.toNNReal:ℝ) := by
    rw [Real.coe_toNNReal _ T.property.le]
    exact matsumotoYorPrimitive_pos _ T.property
  have hQ : Continuous (fun T : Ioi (0:ℝ) ↦ q T.val.toNNReal) :=
    q.continuous.comp (continuous_real_toNNReal.comp continuous_subtypeVal)
  have hEq : (fun T : Ioi (0:ℝ) ↦ (oyRankTwoCarrierEntrance T.val.toNNReal p).1) =
      fun T ↦ log (matsumotoYorPrimitive q (T.val.toNNReal:ℝ))-q T.val.toNNReal := by
    funext T
    simp only [oyRankTwoCarrierEntrance,matsumotoYorPrimitive,q,ContinuousMap.coe_mk,Real.toNNReal_coe]
  rw [hEq]
  exact (hA.log fun T ↦ (hP T).ne').sub hQ

/-- The ranked two-line path started from a finite centre and half-gap
and an initial hidden half-gap. Negative times are held at time zero. -/
@[expose] def oyRankTwoFinitePaths (c x v : ℝ) (p q : C(ℝ≥0,ℝ)) : Fin 2 → C(ℝ,ℝ) :=
  fun i ↦ ⟨fun s ↦ oyRankTwoRow (c+(√2)⁻¹*p s.toNNReal)
      (oyRankTwoCarrierStep s.toNNReal x v q).1 i, by
    have hC : Continuous (fun s : ℝ ↦ c+(√2)⁻¹*p s.toNNReal) :=
      continuous_const.add ((p.continuous.comp continuous_real_toNNReal).const_mul _)
    have hX := ((continuous_oyRankTwoCarrierStep_time x v q).comp continuous_real_toNNReal).fst
    fin_cases i
    · exact hC.add hX
    · exact hC.sub hX⟩

theorem measurable_oyRankTwoFinitePaths :
    Measurable (fun z : (ℝ × ℝ × ℝ) × C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦
      oyRankTwoFinitePaths z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  let D := (ℝ × ℝ × ℝ) × C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
  let C (z : D) := z.1.1+(√2)⁻¹*z.2.1 s.toNNReal
  let X (z : D) := (oyRankTwoCarrierStep s.toNNReal z.1.2.1 z.1.2.2 z.2.2).1
  have mC : Measurable C := measurable_fst.fst.add
    (((ContinuousMap.measurable_eval s.toNNReal).comp measurable_snd.fst).const_mul _)
  have mH : Measurable (fun z : D ↦ ((z.1.2.1,z.1.2.2),z.2.2)) :=
    measurable_fst.snd.prodMk measurable_snd.snd
  have mX : Measurable X := ((measurable_oyRankTwoCarrierStep_joint _).comp mH).fst
  fin_cases i
  · exact mC.add mX
  · exact mC.sub mX

/-- The two-line trajectory driven from an observed row and a lower
branching sample by two independent standard Brownian paths. -/
@[expose] def oyRankTwoFinitePathFromRows (z : (Fin 2 → ℝ) × (Fin 1 → ℝ))
    (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : Fin 2 → C(ℝ,ℝ) :=
  let c := brownianTodaRankTwoCenter z.1
  oyRankTwoFinitePaths c (brownianTodaRankTwoRelative z.1) (z.2 0-c) p.1 p.2

theorem measurable_oyRankTwoFinitePathFromRows :
    Measurable (fun p : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) × (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) ↦
      oyRankTwoFinitePathFromRows p.1 p.2) := by
  have mC : Measurable brownianTodaRankTwoCenter :=
    ((measurable_pi_apply 0).add (measurable_pi_apply 1)).div_const 2
  have mX : Measurable brownianTodaRankTwoRelative :=
    ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).div_const 2
  let D := ((Fin 2 → ℝ) × (Fin 1 → ℝ)) × (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ))
  have mF : Measurable (fun p : D ↦
      ((brownianTodaRankTwoCenter p.1.1,(brownianTodaRankTwoRelative p.1.1,
        p.1.2 0-brownianTodaRankTwoCenter p.1.1)),p.2)) :=
    ((mC.comp measurable_fst.fst).prodMk ((mX.comp measurable_fst.fst).prodMk
      (((measurable_pi_apply 0).comp measurable_fst.snd).sub (mC.comp measurable_fst.fst)))).prodMk
      measurable_snd
  exact measurable_oyRankTwoFinitePaths.comp mF

/-- Restart a finite two-line state by sampling the lower Whittaker
link and supplying independent fresh Brownian paths. -/
@[expose] def oyRankTwoFinitePathKernel : Kernel (Fin 2 → ℝ) (Fin 2 → C(ℝ,ℝ)) :=
  ((Kernel.id.prod (oyGiventalRankHiddenKernel 0)).prod
    (Kernel.const _ (brownianPathLaw.prod brownianPathLaw))).map
      (fun p ↦ oyRankTwoFinitePathFromRows p.1 p.2)

theorem isMarkovKernel_oyRankTwoFinitePathKernel : IsMarkovKernel oyRankTwoFinitePathKernel := by
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel 0) := isMarkovKernel_oyGiventalRankHiddenKernel 0
  unfold oyRankTwoFinitePathKernel
  exact Kernel.IsMarkovKernel.map _ measurable_oyRankTwoFinitePathFromRows

theorem oyRankTwoFinitePathKernel_apply (z : Fin 2 → ℝ) :
    oyRankTwoFinitePathKernel z = ((oyGiventalRankHiddenKernel 0 z).prod
      (brownianPathLaw.prod brownianPathLaw)).map (fun p ↦ oyRankTwoFinitePathFromRows (z,p.1) p.2) := by
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel 0) := isMarkovKernel_oyGiventalRankHiddenKernel 0
  let R (p : (Fin 1 → ℝ) × C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := ((z,p.1),p.2)
  have mR : Measurable R := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  unfold oyRankTwoFinitePathKernel
  rw [Kernel.map_apply _ measurable_oyRankTwoFinitePathFromRows,Kernel.prod_apply,Kernel.prod_apply,
    Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod]
  have h := Measure.map_prod_map (oyGiventalRankHiddenKernel 0 z) (brownianPathLaw.prod brownianPathLaw)
    (measurable_prodMk_left : Measurable (Prod.mk z : (Fin 1 → ℝ) → (Fin 2 → ℝ) × (Fin 1 → ℝ)))
    (measurable_id : Measurable (id : (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) → _))
  rw [Measure.map_id] at h
  rw [h]
  change Measure.map _ (Measure.map R _) = _
  rw [Measure.map_map measurable_oyRankTwoFinitePathFromRows mR]
  rfl

/-- The finite kernel in centre and half-gap coordinates has an
independent centre driver and a hidden-linked relative driver. -/
theorem oyRankTwoFinitePathKernel_eq_relative_drivers (c x : ℝ) :
    oyRankTwoFinitePathKernel (oyRankTwoRow c x) =
      (brownianPathLaw.prod ((oyRankTwoHiddenKernel x).prod brownianPathLaw)).map
        (fun p ↦ oyRankTwoFinitePaths c x p.2.1 p.1 p.2.2) := by
  let P := brownianPathLaw
  let V := oyRankTwoHiddenKernel x
  let Ω := C(ℝ≥0,ℝ)
  let q (v : ℝ) (_ : Fin 1) := c+v
  let R (p : ℝ × Ω × Ω) := (p.2.1,p.1,p.2.2)
  let G (p : Ω × ℝ × Ω) := oyRankTwoFinitePaths c x p.2.1 p.1 p.2.2
  let E (p : (Fin 1 → ℝ) × Ω × Ω) := oyRankTwoFinitePathFromRows (oyRankTwoRow c x,p.1) p.2
  have mq : Measurable q := Measurable.of_eval fun _ ↦ measurable_id.const_add _
  have mE : Measurable E := measurable_oyRankTwoFinitePathFromRows.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have mG : Measurable G := measurable_oyRankTwoFinitePaths.comp
    ((measurable_const.prodMk (measurable_const.prodMk measurable_snd.fst)).prodMk
      (measurable_fst.prodMk measurable_snd.snd))
  have hC : brownianTodaRankTwoCenter (oyRankTwoRow c x) = c :=
    congrArg Prod.fst (oyRankTwoRowEquiv.symm_apply_apply (c,x))
  have hX : brownianTodaRankTwoRelative (oyRankTwoRow c x) = x :=
    congrArg Prod.snd (oyRankTwoRowEquiv.symm_apply_apply (c,x))
  have hER : E ∘ Prod.map q (id : Ω × Ω → Ω × Ω) = G ∘ R := by
    funext p
    change oyRankTwoFinitePathFromRows (oyRankTwoRow c x,q p.1) p.2 = _
    unfold oyRankTwoFinitePathFromRows
    rw [hC,hX]
    change oyRankTwoFinitePaths c x (c+p.1-c) p.2.1 p.2.2 = _
    rw [add_sub_cancel_left]
    rfl
  let _ := isMarkovKernel_oyRankTwoHiddenKernel
  have hR : MeasurePreserving R (V.prod (P.prod P)) (P.prod (V.prod P)) := by
    have h₁ := (measurePreserving_prodAssoc V P P).symm (MeasurableEquiv.prodAssoc :
      (ℝ × Ω) × Ω ≃ᵐ ℝ × (Ω × Ω))
    have h₂ : MeasurePreserving (Prod.map (Prod.swap : ℝ × Ω → Ω × ℝ) (id : Ω → Ω))
        ((V.prod P).prod P) ((P.prod V).prod P) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id P)
    exact (measurePreserving_prodAssoc P V P).comp (h₂.comp h₁)
  rw [oyRankTwoFinitePathKernel_apply,
    ←show V.map q = oyGiventalRankHiddenKernel 0 (oyRankTwoRow c x) from map_oyRankTwoHiddenKernel_eq_givental c x]
  have hProd := Measure.map_prod_map V (P.prod P) mq (measurable_id : Measurable (id : Ω × Ω → Ω × Ω))
  rw [Measure.map_id] at hProd
  change ((V.map q).prod (P.prod P)).map E = (P.prod (V.prod P)).map G
  rw [hProd,Measure.map_map mE (mq.prodMap measurable_id),hER,←Measure.map_map mG hR.measurable,hR.map_eq]

/-- The ranked narrow-wedge entrance path represented by its independent
standard centre and gap drivers. -/
@[expose] def oyRankTwoEntrancePaths (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :
    Fin 2 → C(Ioi (0:ℝ),ℝ) :=
  fun i ↦ ⟨fun s ↦ oyRankTwoRow ((√2)⁻¹*p.1 s.val.toNNReal)
      (oyRankTwoCarrierEntrance s.val.toNNReal p.2).1 i, by
    have hC : Continuous (fun s : Ioi (0:ℝ) ↦ (√2)⁻¹*p.1 s.val.toNNReal) :=
      (p.1.continuous.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).const_mul _
    have hX := continuous_oyRankTwoCarrierEntrance_time p.2
    fin_cases i
    · exact hC.add hX
    · exact hC.sub hX⟩

theorem measurable_oyRankTwoEntrancePaths : Measurable oyRankTwoEntrancePaths := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  let C (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := (√2)⁻¹*p.1 s.val.toNNReal
  let X (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := oyRankTwoRelativeState s.val.toNNReal p.2
  have mC : Measurable C := ((ContinuousMap.measurable_eval s.val.toNNReal).comp measurable_fst).const_mul _
  have mX : Measurable X := (measurable_oyRankTwoRelativeState _).comp measurable_snd
  fin_cases i
  · exact mC.add mX
  · exact mC.sub mX

/-- Pathwise positive-time representation of the actual two-line OY path. -/
theorem ae_oyRankTwoEntrancePaths_eq :
    oyRankedPath 1 1 ∘ oyBrownianLines =ᵐ[oyBrownianLaw] oyRankTwoEntrancePaths ∘ oyRankTwoDriverPaths := by
  filter_upwards [ae_oyRankTwoCarrierEntrance_eq_coordinates,ae_oyRankTwoDriverPaths_eq_coordinates] with ω hX hC
  funext i
  ext s
  let T := s.val.toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr s.property
  have hTime : (T:ℝ) = s.val := Real.coe_toNNReal _ s.property.le
  have hCenter := (oyRankedLogPartition_rankTwo_centre_gap (oyBrownianLines ω)
    (twoSidedBrownianPath_zero _) (twoSidedBrownianPath_zero _) s.property).1
  have hC' := (hC T).1
  rw [hTime] at hC'
  have hC'' : ((oyBrownianLines ω 0) s.val + (oyBrownianLines ω 1) s.val)/2 =
      (√2)⁻¹*(oyRankTwoDriverPaths ω).1 T := by
    simpa only [div_eq_mul_inv,mul_comm] using hC'
  have hGap := congrArg Prod.fst (hX T hT)
  change (oyRankedLogPartition 1 1 (oyBrownianLines ω) 0 T-
    oyRankedLogPartition 1 1 (oyBrownianLines ω) 1 T)/2 =
    (oyRankTwoCarrierEntrance T (oyRankTwoDriverPaths ω).2).1 at hGap
  rw [hTime] at hGap
  fin_cases i
  · change oyRankedLogPartition 1 1 (oyBrownianLines ω) 0 s.val =
      (√2)⁻¹*(oyRankTwoDriverPaths ω).1 T+(oyRankTwoCarrierEntrance T (oyRankTwoDriverPaths ω).2).1
    linarith
  · change oyRankedLogPartition 1 1 (oyBrownianLines ω) 1 s.val =
      (√2)⁻¹*(oyRankTwoDriverPaths ω).1 T-(oyRankTwoCarrierEntrance T (oyRankTwoDriverPaths ω).2).1
    linarith

theorem oyRankedPathLaw_rankTwo_eq_entrancePaths :
    oyRankedPathLaw 1 1 = (brownianPathLaw.prod brownianPathLaw).map oyRankTwoEntrancePaths := by
  rw [oyRankedPathLaw,Measure.map_congr ae_oyRankTwoEntrancePaths_eq,
    ←Measure.map_map measurable_oyRankTwoEntrancePaths measurable_oyRankTwoDriverPaths,
    map_oyBrownianLaw_rankTwoDriverPaths]

end HalfSpaceKPZ.Polymer
