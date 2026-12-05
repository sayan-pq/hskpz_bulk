module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFinitePaths
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFiniteHiddenFilter

/-! # Stopped path Feynman–Kac law of the finite-start two-line kernel -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- Hold a real-time path at time zero before the window and at time
`T` after it. -/
@[expose] def oyPathWindowStop (T : ℝ≥0) (p : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  p.comp ⟨fun s ↦ min (max 0 s) (T:ℝ),
    (continuous_const.max continuous_id).min continuous_const⟩

theorem measurable_oyPathWindowStop (T : ℝ≥0) : Measurable (oyPathWindowStop T) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ ↦ ContinuousMap.measurable_eval _

/-- Extend a Brownian driver from the nonnegative half-line with a
specified additive initial position. -/
@[expose] def oyBrownianStartedPath (a : ℝ) (p : C(ℝ≥0,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun t ↦ a+p t.toNNReal,continuous_const.add (p.continuous.comp continuous_real_toNNReal)⟩

theorem measurable_oyBrownianStartedPath (a : ℝ) : Measurable (oyBrownianStartedPath a) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ (ContinuousMap.measurable_eval t.toNNReal).const_add a

@[expose] def oyRankTwoFreeRows (z : Fin 2 → ℝ) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : Fin 2 → C(ℝ,ℝ) :=
  ![oyBrownianStartedPath (z 0) p.1,oyBrownianStartedPath (z 1) p.2]

@[expose] def oyRankTwoFreeCenteredRows (c x : ℝ) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :
    Fin 2 → C(ℝ,ℝ) :=
  fun i ↦ ⟨fun t ↦ oyRankTwoRow (c+(√2)⁻¹*p.1 t.toNNReal) (x-p.2 t.toNNReal) i, by
    have hC : Continuous (fun t : ℝ ↦ c+(√2)⁻¹*p.1 t.toNNReal) :=
      (p.1.continuous.comp continuous_real_toNNReal).const_mul _ |>.const_add _
    have hX : Continuous (fun t : ℝ ↦ x-p.2 t.toNNReal) :=
      continuous_const.sub (p.2.continuous.comp continuous_real_toNNReal)
    fin_cases i
    · exact hC.add hX
    · exact hC.sub hX⟩

theorem measurable_oyRankTwoFreeCenteredRows (c x : ℝ) :
    Measurable (oyRankTwoFreeCenteredRows c x) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let Ω := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
  have mC : Measurable (fun p : Ω ↦ c+(√2)⁻¹*p.1 t.toNNReal) :=
    (((ContinuousMap.measurable_eval _).comp measurable_fst).const_mul _).const_add _
  have mX : Measurable (fun p : Ω ↦ x-p.2 t.toNNReal) :=
    ((ContinuousMap.measurable_eval _).comp measurable_snd).const_sub _
  fin_cases i
  · exact mC.add mX
  · exact mC.sub mX

theorem normalizedBrownianCenter_difference_half_apply (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    (√2)⁻¹*normalizedBrownianCenter p t = (p.1 t+p.2 t)/2 ∧
      matsumotoYorHalfPath (normalizedBrownianDifference p) t = (p.2 t-p.1 t)/2 := by
  have h : (√(2:ℝ))⁻¹*(√2)⁻¹ = 2⁻¹ := by
    rw [←mul_inv,←sq,sq_sqrt (by norm_num)]
  simp only [normalizedBrownianCenter,normalizedBrownianDifference,matsumotoYorHalfPath,
    smul_apply,smul_eq_mul,add_apply,sub_apply,←mul_assoc,h,div_eq_mul_inv]
  exact ⟨mul_comm _ _,mul_comm _ _⟩

theorem oyRankTwoFreeCenteredRows_rotate (c x : ℝ) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :
    oyRankTwoFreeCenteredRows c x
      (normalizedBrownianCenter p,matsumotoYorHalfPath (normalizedBrownianDifference p)) =
      oyRankTwoFreeRows (oyRankTwoRow c x) p := by
  funext i
  ext t
  obtain ⟨hC,hD⟩ := normalizedBrownianCenter_difference_half_apply p t.toNNReal
  fin_cases i
  · change c+(√2)⁻¹*normalizedBrownianCenter p t.toNNReal+
      (x-matsumotoYorHalfPath (normalizedBrownianDifference p) t.toNNReal) =
        c+x+p.1 t.toNNReal
    rw [hC,hD]
    ring
  · change c+(√2)⁻¹*normalizedBrownianCenter p t.toNNReal-
      (x-matsumotoYorHalfPath (normalizedBrownianDifference p) t.toNNReal) =
        c-x+p.2 t.toNNReal
    rw [hC,hD]
    ring

theorem map_normalizedBrownianCenter_difference_half :
    (brownianPathLaw.prod brownianPathLaw).map
      (fun p ↦ (normalizedBrownianCenter p,matsumotoYorHalfPath (normalizedBrownianDifference p))) =
      brownianPathLaw.prod matsumotoYorBrownianLaw := by
  let P := brownianPathLaw
  let R (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := (normalizedBrownianCenter p,normalizedBrownianDifference p)
  let D := Prod.map (id : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)) matsumotoYorHalfPath
  have mR : Measurable R := measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference
  have mD : Measurable D := measurable_id.prodMap measurable_matsumotoYorHalfPath
  change (P.prod P).map (D ∘ R) = _
  rw [←Measure.map_map mD mR,show (P.prod P).map R = _ from map_normalizedBrownianCenter_difference]
  change (P.prod P).map (Prod.map id matsumotoYorHalfPath) = _
  rw [←Measure.map_prod_map _ _ measurable_id measurable_matsumotoYorHalfPath,Measure.map_id,
    ←matsumotoYorBrownianLaw]

/-- The exact finite-start stopped path density of the two-line
Whittaker Doob transform relative to independently started Brownian paths. -/
theorem lintegral_oyRankTwoFinitePathKernel_feynmanKac {T : ℝ≥0} (hT : 0 < T) (z : Fin 2 → ℝ)
    (f : (Fin 2 → C(ℝ,ℝ)) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ w, f (fun i ↦ oyPathWindowStop T (w i)) ∂oyRankTwoFinitePathKernel z) =
      (ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹ *
        ∫⁻ p, ENNReal.ofReal (exp (-(∫ s in (0:ℝ)..(T:ℝ),
            exp ((z 1+p.2 s.toNNReal)-(z 0+p.1 s.toNNReal))))) *
          ENNReal.ofReal (oyTodaWhittakerGroundState ![z 0+p.1 T,z 1+p.2 T]) *
            f (fun i ↦ oyPathWindowStop T (oyRankTwoFreeRows z p i)) ∂brownianPathLaw.prod brownianPathLaw := by
  let Ω := C(ℝ≥0,ℝ)
  let c := brownianTodaRankTwoCenter z
  let x := brownianTodaRankTwoRelative z
  let P := brownianPathLaw
  let V := (oyRankTwoHiddenKernel x).prod P
  let M := matsumotoYorBrownianLaw
  let C := (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹
  let G (p : Ω × ℝ × Ω) := oyRankTwoFinitePaths c x p.2.1 p.1 p.2.2
  let F (w : Fin 2 → C(ℝ,ℝ)) := f (fun i ↦ oyPathWindowStop T (w i))
  let R := oyRankTwoFreeCenteredRows c x
  let W (p : Ω) := ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) *
    ENNReal.ofReal (oyRankTwoHiddenGroundState (x-p T))
  have hz : oyRankTwoRow c x = z := oyRankTwoRowEquiv.apply_symm_apply z
  have hΨ : oyTodaWhittakerGroundState z = oyRankTwoHiddenGroundState x := by
    rw [←hz]
    exact oyTodaWhittakerGroundState_twoLineRow c x
  have mG : Measurable G := measurable_oyRankTwoFinitePaths.comp
    ((measurable_const.prodMk (measurable_const.prodMk measurable_snd.fst)).prodMk
      (measurable_fst.prodMk measurable_snd.snd))
  have mF : Measurable F := mf.comp (Measurable.of_eval fun i ↦
    (measurable_oyPathWindowStop T).comp (measurable_pi_apply i))
  have mR : Measurable R := measurable_oyRankTwoFreeCenteredRows c x
  have mW : Measurable W := (((measurable_matsumotoYorPrimitive T).const_mul _).neg.exp.ennreal_ofReal).mul
    ((measurable_oyRankTwoHiddenGroundState.comp
      ((ContinuousMap.measurable_eval T).const_sub x)).ennreal_ofReal)
  let _ := isMarkovKernel_oyRankTwoHiddenKernel
  have hKernel : oyRankTwoFinitePathKernel z = (P.prod V).map G :=
    hz ▸ oyRankTwoFinitePathKernel_eq_relative_drivers c x
  change (∫⁻ w, F w ∂oyRankTwoFinitePathKernel z) = _
  rw [hKernel,lintegral_map mF mG]
  have mObs : Measurable (fun p : Ω × ℝ × Ω ↦ F (G p)) := mF.comp mG
  rw [lintegral_prod _ mObs.aemeasurable]
  have hStep (p : Ω) : (∫⁻ q, F (G (p,q)) ∂V) =
      C * ∫⁻ q, W q * F (R (p,q)) ∂M := by
    let f' (q : Ω) := F (R (p,q))
    have m' : Measurable f' := (mF.comp mR).comp measurable_prodMk_left
    have h' (q : Ω) : f' (matsumotoYorStop T q) = f' q := by
      apply congrArg f
      funext i
      ext s
      let u := min (max 0 s) (T:ℝ)
      have hu : u.toNNReal ≤ T := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_mono (min_le_right (max 0 s) (T:ℝ))
      change oyRankTwoRow _ (x-q (min u.toNNReal T)) i = oyRankTwoRow _ (x-q u.toNNReal) i
      rw [min_eq_left hu]
    have hEq (q : ℝ × Ω) : F (G (p,q)) = f' (oyRankTwoFiniteShift x q) := by
      apply congrArg f
      funext i
      ext s
      let u := (min (max 0 s) (T:ℝ)).toNNReal
      change oyRankTwoRow _ (oyRankTwoCarrierStep u x q.1 q.2).1 i =
        oyRankTwoRow _ (x-oyRankTwoFiniteShift x q u) i
      exact congrArg (fun y ↦ oyRankTwoRow _ y i)
        (congrArg Prod.fst (oyRankTwoCarrierStep_eq_transport u x q.1 q.2))
    simp_rw [hEq]
    exact lintegral_oyRankTwoCarrierShift_visible_feynmanKac hT x f' m' h'
  change (∫⁻ p, ∫⁻ q, F (G (p,q)) ∂V ∂P) = _
  simp_rw [hStep]
  have mNew : Measurable (fun p : Ω × Ω ↦ W p.2 * F (R p)) :=
    (mW.comp measurable_snd).mul (mF.comp mR)
  have mInt : Measurable (fun p : Ω ↦ ∫⁻ q, W q*F (R (p,q)) ∂M) :=
    mNew.lintegral_prod_right'
  rw [lintegral_const_mul _ mInt,←lintegral_prod _ mNew.aemeasurable,←map_normalizedBrownianCenter_difference_half]
  let D (p : Ω × Ω) := (normalizedBrownianCenter p,matsumotoYorHalfPath (normalizedBrownianDifference p))
  have mD : Measurable D := measurable_normalizedBrownianCenter.prodMk
    (measurable_matsumotoYorHalfPath.comp measurable_normalizedBrownianDifference)
  rw [lintegral_map mNew mD,hΨ]
  change C * (∫⁻ p, W (D p).2 * F (R (D p)) ∂P.prod P) = _
  congr 1
  apply lintegral_congr
  intro p
  rw [show R (D p) = oyRankTwoFreeRows (oyRankTwoRow c x) p from oyRankTwoFreeCenteredRows_rotate c x p,hz]
  have h01 : z 0 = c+x := congrFun hz.symm 0
  have h02 : z 1 = c-x := congrFun hz.symm 1
  have hA : exp (-2*x)*matsumotoYorPrimitive (D p).2 T =
      ∫ s in (0:ℝ)..(T:ℝ), exp ((z 1+p.2 s.toNNReal)-(z 0+p.1 s.toNNReal)) := by
    unfold matsumotoYorPrimitive
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change exp (-2*x)*exp (2*((D p).2 s.toNNReal)) = _
    rw [(normalizedBrownianCenter_difference_half_apply p s.toNNReal).2,←exp_add,h01,h02]
    congr 1
    ring
  have hH : oyRankTwoHiddenGroundState (x-(D p).2 T) =
      oyTodaWhittakerGroundState ![z 0+p.1 T,z 1+p.2 T] := by
    rw [←oyRankTwoTodaGroundState_eq_whittaker]
    unfold oyRankTwoTodaGroundState
    congr 1
    change x-(D p).2 T = ((z 0+p.1 T)-(z 1+p.2 T))/2
    rw [(normalizedBrownianCenter_difference_half_apply p T).2,h01,h02]
    ring
  simp only [W,hA,hH,F]

end HalfSpaceKPZ.Polymer
