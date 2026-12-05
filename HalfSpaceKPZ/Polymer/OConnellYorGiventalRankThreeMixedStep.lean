module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeWeighted
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridInduction

/-! # The finite-start mixed Toda transition from two to three lines -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

private theorem oyGiventalFiniteInsertionEndpoint_stop (T : ℝ≥0) (x : Fin 3 → ℝ)
    (y : Fin 2 → Path) (p : Driver) :
    oyGiventalFiniteInsertionEndpoint 1 T x ((fun i ↦ oyPathWindowStop T (y i)),p) =
      let Q := oyGiventalThreeWindow T x (oyBrownianStartedPath (x 0) p) y
      (fun i ↦ Q.1 i T,Q.2) := by
  rw [oyGiventalThreeWindow_eq_insertion]
  have hT : (T:ℝ) ∈ Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  apply Prod.ext
  · funext i
    change oyGiventalFiniteInsertion 2 x (fun i ↦ oyPathWindowStop T (y i))
      (p.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩) i T =
        oyPathWindowStop T (oyGiventalFiniteInsertion 2 x y (oyBrownianStartedPath (x 0) p) i) T
    rw [oyPathWindowStop_apply_of_mem T _ hT]
    refine oyGiventalFiniteInsertion_eq_of_inputs 2 x _ _ _ _
      (fun j s hs ↦ oyPathWindowStop_apply_of_mem T (y j) hs) (fun s _ ↦ ?_) T hT i
    change p s.toNNReal-p ((0:ℝ).toNNReal) =
      x 0+p s.toNNReal-(x 0+p ((0:ℝ).toNNReal))
    ring
  · funext i
    exact oyPathWindowStop_apply_of_mem T (y i) hT

set_option maxHeartbeats 900000 in
private theorem lintegral_mixedStep_rankThree_input {T : ℝ≥0} (hT : 0 < T) (x : Fin 3 → ℝ)
    (f : OYGiventalRows 1 → ℝ≥0∞) (mf : Measurable f) :
    let μ := Measure.pi (fun _ : Fin 3 ↦ brownianPathLaw)
    let Y (z : Fin 2 → ℝ) (p : Fin 3 → Driver) (i : Fin 2) := oyBrownianStartedPath (z i) (p i.succ)
    let Q (z : Fin 2 → ℝ) (p : Fin 3 → Driver) :=
      oyGiventalThreeWindow T x (oyBrownianStartedPath (x 0) (p 0)) (Y z p)
    let c := (ENNReal.ofReal (oyTodaWhittakerGroundState x))⁻¹
    (∫⁻ q, f q ∂oyGiventalMixedStep 1 oyRankTwoFinitePathKernel T x) =
      c*(∫⁻ z : Fin 2 → ℝ, ∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (exp (-oyGiventalPairAction T (Y z p 0) (Y z p 1))) *
        (ENNReal.ofReal (oyTodaWhittakerGroundState (Q z p).2) *
          f ((fun i ↦ (Q z p).1 i T),(Q z p).2))) ∂μ) := by
  intro μ Y Q c
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  let A := oyGiventalFiniteInsertionEndpoint 1 T x
  let K := oyRankTwoFinitePathKernel
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 1
  let B := oyGiventalRankHiddenKernel 1 x
  let F (w : Fin 2 → Path) := ∫⁻ p : Driver, f (A (w,p)) ∂P
  have mA : Measurable A := measurable_oyGiventalInsertionEndpoint 1 T x
  have mF : Measurable F := (mf.comp mA).lintegral_prod_right'
  rw [oyGiventalMixedStep_apply_eq_map 1 K T x, lintegral_map mf mA]
  have mAI : Measurable (fun q : (Fin 2 → Path) × Driver ↦ f (A q)) := mf.comp mA
  rw [lintegral_prod _ mAI.aemeasurable]
  change (∫⁻ w, F w ∂(B.compProd K).snd) = _
  rw [Measure.snd,lintegral_map mF measurable_snd]
  have mFs : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → Path) ↦ F q.2) :=
    mF.comp measurable_snd
  rw [Measure.lintegral_compProd mFs]
  let W (z : Fin 2 → ℝ) := ENNReal.ofReal (oyGiventalRankLink x z *
    oyTodaWhittakerGroundState z / oyTodaWhittakerGroundState x)
  have mW : Measurable W :=
    (((measurable_oyGiventalRankLink_joint.comp (measurable_const.prodMk measurable_id)).mul
      measurable_oyTodaWhittakerGroundState).div_const _).ennreal_ofReal
  have mB : Measurable (fun z : Fin 2 → ℝ ↦ ∫⁻ w, F w ∂K z) :=
    mF.lintegral_kernel
  change (∫⁻ z, (∫⁻ w, F w ∂K z) ∂B) = _
  rw [show B = volume.withDensity W from oyGiventalRankHiddenKernel_apply x,
    lintegral_withDensity_eq_lintegral_mul _ mW mB]
  let V (z : Fin 2 → ℝ) (p : Driver × Driver) := oyRankTwoFreeRows z p
  let L (z : Fin 2 → ℝ) (p : Driver × Driver) :=
    ENNReal.ofReal (exp (-oyGiventalPairAction T (V z p 0) (V z p 1)))
  let H (z : Fin 2 → ℝ) (p : Driver × Driver) :=
    ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ V z p i T))
  let J (z : Fin 2 → ℝ) (q : Driver × (Driver × Driver)) :=
    L z q.2 * H z q.2 * f (A ((fun i ↦ oyPathWindowStop T (V z q.2 i)),q.1))
  have mV : Measurable (fun q : (Fin 2 → ℝ) × (Driver × Driver) ↦ V q.1 q.2) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · have m : Measurable (fun q : (Fin 2 → ℝ) × (Driver × Driver) ↦ (q.1 0,q.2.1)) :=
        ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd.fst
      exact measurable_oyBrownianStartedPath_joint.comp m
    · have m : Measurable (fun q : (Fin 2 → ℝ) × (Driver × Driver) ↦ (q.1 1,q.2.2)) :=
        ((measurable_pi_apply 1).comp measurable_fst).prodMk measurable_snd.snd
      exact measurable_oyBrownianStartedPath_joint.comp m
  have mL : Measurable (fun q : (Fin 2 → ℝ) × (Driver × Driver) ↦ L q.1 q.2) :=
    ((continuous_oyGiventalPairAction T).measurable.comp
      (((measurable_pi_apply 0).comp mV).prodMk
        ((measurable_pi_apply 1).comp mV))).neg.exp.ennreal_ofReal
  have mH : Measurable (fun q : (Fin 2 → ℝ) × (Driver × Driver) ↦ H q.1 q.2) :=
    (measurable_oyTodaWhittakerGroundState.comp (Measurable.of_eval fun i ↦
      (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp mV))).ennreal_ofReal
  have mJ : Measurable (fun q : (Fin 2 → ℝ) × (Driver × (Driver × Driver)) ↦ J q.1 q.2) := by
    have mB : Measurable (fun q : (Fin 2 → ℝ) × (Driver × (Driver × Driver)) ↦ (q.1,q.2.2)) :=
      measurable_fst.prodMk measurable_snd.snd
    have mS : Measurable (fun q : (Fin 2 → ℝ) × (Driver × (Driver × Driver)) ↦
        (fun i ↦ oyPathWindowStop T (V q.1 q.2.2 i))) :=
      Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp
        ((measurable_pi_apply i).comp (mV.comp mB))
    exact ((mL.comp mB).mul (mH.comp mB)).mul (mAI.comp (mS.prodMk measurable_snd.fst))
  let JI (z : Fin 2 → ℝ) := ∫⁻ q, J z q ∂P.prod (P.prod P)
  have mJI : Measurable JI := mJ.lintegral_prod_right'
  have hKF (z : Fin 2 → ℝ) :
      (∫⁻ w, F w ∂K z) = (ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹ * JI z := by
    have mO : Measurable (fun q : Fin 2 → Path ↦ F q) := mF
    have hK := lintegral_oyRankTwoFinitePathKernel_feynmanKac hT z F mO
    have hL (p : Driver × Driver) : ENNReal.ofReal (exp (-(∫ s in (0:ℝ)..(T:ℝ),
        exp ((z 1+p.2 s.toNNReal)-(z 0+p.1 s.toNNReal))))) = L z p := rfl
    have hH (p : Driver × Driver) : ENNReal.ofReal (oyTodaWhittakerGroundState
        ![z 0+p.1 T,z 1+p.2 T]) = H z p := by
      unfold H
      congr 2
      funext i
      fin_cases i
      · change z 0+p.1 T = z 0+p.1 (T:ℝ).toNNReal
        rw [Real.toNNReal_coe]
      · change z 1+p.2 T = z 1+p.2 (T:ℝ).toNNReal
        rw [Real.toNNReal_coe]
    have hStopF (w : Fin 2 → Path) : F (fun i ↦ oyPathWindowStop T (w i)) = F w := by
      apply lintegral_congr
      intro p
      apply congrArg f
      change oyGiventalFiniteInsertionEndpoint 1 T x ((fun i ↦ oyPathWindowStop T (w i)),p) =
        oyGiventalFiniteInsertionEndpoint 1 T x (w,p)
      let d := p.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
      have hT' : (T:ℝ) ∈ Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
      apply Prod.ext
      · funext i
        exact oyGiventalFiniteInsertion_eq_of_inputs 2 x _ _ d d
          (fun j _ hs ↦ oyPathWindowStop_apply_of_mem T (w j) hs) (fun _ _ ↦ rfl) T hT' i
      · funext i
        exact oyPathWindowStop_apply_of_mem T (w i) hT'
    simp_rw [hL,hH,hStopF] at hK
    have mJz : Measurable (J z) :=
      Measurable.of_uncurry_left (f := J) mJ
    have hJ (p : Driver × Driver) :
        L z p * H z p * F (V z p) =
          ∫⁻ p₀ : Driver, J z (p₀,p) ∂P := by
      rw [←hStopF (V z p)]
      have m : Measurable (fun p₀ : Driver ↦ f (A ((fun i ↦ oyPathWindowStop T (V z p i)),p₀))) :=
        mAI.comp (measurable_prodMk_left (x := (fun i ↦ oyPathWindowStop T (V z p i))))
      exact (lintegral_const_mul _ m).symm
    have hInner :
        (∫⁻ p, L z p*H z p*F (V z p) ∂P.prod P) = JI z := by
      simp_rw [hJ]
      exact (lintegral_prod_symm _ mJz.aemeasurable).symm
    exact hK.trans (congrArg (fun v ↦ (ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹*v) hInner)
  simp_rw [hKF]
  have hW (z : Fin 2 → ℝ) :
      W z*((ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹ * JI z) =
      c*(ENNReal.ofReal (oyGiventalRankLink x z)*JI z) := by
    let ψ := ENNReal.ofReal (oyTodaWhittakerGroundState z)
    have hψ : ψ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (oyTodaWhittakerGroundState_pos _))
    have hψ' : ψ ≠ ⊤ := ENNReal.ofReal_ne_top
    unfold W c
    rw [ENNReal.ofReal_div_of_pos (oyTodaWhittakerGroundState_pos x),
      ENNReal.ofReal_mul (show 0 ≤ oyGiventalRankLink x z from (exp_pos _).le),div_eq_mul_inv]
    change ENNReal.ofReal (oyGiventalRankLink x z)*ψ*c*(ψ⁻¹*JI z) = _
    calc
      _ = (ψ*ψ⁻¹)*(c*(ENNReal.ofReal (oyGiventalRankLink x z)*JI z)) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hψ hψ',one_mul]
  have hW' : (∫⁻ z, W z*((ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹ * JI z)) =
      ∫⁻ z, c*(ENNReal.ofReal (oyGiventalRankLink x z)*JI z) := lintegral_congr hW
  change (∫⁻ z, W z*((ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹ * JI z)) = _
  rw [hW']
  have mLink : Measurable (fun z : Fin 2 → ℝ ↦ ENNReal.ofReal (oyGiventalRankLink x z)) :=
    (measurable_oyGiventalRankLink_joint.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have mLJI : Measurable (fun z : Fin 2 → ℝ ↦ ENNReal.ofReal (oyGiventalRankLink x z)*JI z) :=
    mLink.mul mJI
  rw [lintegral_const_mul _ mLJI]
  apply congrArg (fun v ↦ c*v)
  apply lintegral_congr
  intro z
  have mJz : Measurable (J z) := Measurable.of_uncurry_left (f := J) mJ
  have mE : Measurable (fun p : Fin 3 → Driver ↦ (p 0,(p 1,p 2))) := (measurable_pi_apply 0).prodMk
    ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  have hV (p : Fin 3 → Driver) : Y z p = V z (p 1,p 2) := by
    funext i
    fin_cases i <;> rfl
  have hR (p : Fin 3 → Driver) :
      ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (exp (-oyGiventalPairAction T (Y z p 0) (Y z p 1))) *
        (ENNReal.ofReal (oyTodaWhittakerGroundState (Q z p).2) *
          f ((fun i ↦ (Q z p).1 i T),(Q z p).2))) =
      ENNReal.ofReal (oyGiventalRankLink x z) * J z (p 0,(p 1,p 2)) := by
    have hEndpoint : A ((fun i ↦ oyPathWindowStop T (Y z p i)),p 0) =
        ((fun i ↦ (Q z p).1 i T),(Q z p).2) :=
      oyGiventalFiniteInsertionEndpoint_stop T x (Y z p) (p 0)
    unfold J L H
    rw [←hV,hEndpoint]
    have hQ : (Q z p).2 = (fun i ↦ Y z p i T) := by
      change (oyGiventalThreeWindow T x (oyBrownianStartedPath (x 0) (p 0)) (Y z p)).2 = _
      rw [oyGiventalThreeWindow_eq_insertion]
    rw [←hQ]
    ac_rfl
  simp_rw [hR]
  have mR : Measurable (fun p : Fin 3 → Driver ↦ ENNReal.ofReal (oyGiventalRankLink x z) *
      J z (p 0,(p 1,p 2))) := measurable_const.mul (mJz.comp mE)
  rw [←lintegral_const_mul _ mJz]
  have hPack (q : Driver × (Driver × Driver)) :
      let p : Fin 3 → Driver := ![q.1,q.2.1,q.2.2]
      (p 0,(p 1,p 2)) = q := by
    rcases q with ⟨q₀,q₁,q₂⟩
    rfl
  symm
  simpa only [hPack] using lintegral_finThree_constant P _ mR

/-- The exact finite-start mixed transition from the two-line Toda path
kernel to the three-line Whittaker upper transition. -/
theorem oyGiventalMixedStepLaw_rankThree : OYGiventalMixedStepLaw 1 oyRankTwoFinitePathKernel := by
  intro T hT x
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 1
  rw [oyGiventalUpperTransition_apply 1 hT]
  apply Measure.ext_of_lintegral
  intro f mf
  let c := (ENNReal.ofReal (oyTodaWhittakerGroundState x))⁻¹
  let F (q : OYGiventalRows 1) := ENNReal.ofReal (oyTodaWhittakerGroundState q.2) * f q
  have mF : Measurable F :=
    (measurable_oyTodaWhittakerGroundState.comp measurable_snd).ennreal_ofReal.mul mf
  let L (q : OYGiventalRows 1) := ENNReal.ofReal (oyGiventalRankLink q.1 q.2) * F q
  have mL : Measurable L := measurable_oyGiventalRankLink_joint.ennreal_ofReal.mul mF
  let G (y : Fin 3 → ℝ) := ∫⁻ z : Fin 2 → ℝ, L (y,z)
  have mG : Measurable G := mL.lintegral_prod_right'
  rw [lintegral_mixedStep_rankThree_input hT x f mf]
  have h := lintegral_oyGiventalRankThree_weighted hT x F mF
  rw [h]
  let μ := Measure.pi (fun _ : Fin 3 ↦ brownianPathLaw)
  let w (p : Fin 3 → Driver) (i : Fin 3) := brownianScaledTranslated (x i) 1 (p i)
  let E (p : Fin 3 → Driver) (i : Fin 3) := w p i T
  let V (p : Fin 3 → Driver) := ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (w p))
  have hInt (p : Fin 3 → Driver) : (∫⁻ z : Fin 2 → ℝ, V p*L (E p,z)) = V p*G (E p) :=
    lintegral_const_mul _ (mL.comp (measurable_prodMk_left (x := E p)))
  change c*(∫⁻ p, (∫⁻ z : Fin 2 → ℝ, V p*L (E p,z)) ∂μ) = _
  simp_rw [hInt]
  have hH : ∀ q : ℝ, 0 ≤ oyTodaHamiltonian q := fun _ ↦ exp_nonneg _
  have hEnd := lintegral_brownianTodaWeighted_endpoint hT oyTodaHamiltonian hH x G mG
  change (∫⁻ p, V p*G (E p) ∂μ) = _ at hEnd
  rw [hEnd,Measure.lintegral_compProd mf]
  let D (y : Fin 3 → ℝ) := ENNReal.ofReal (brownianTodaTransitionDensity T oyTodaHamiltonian x y)
  let U (y : Fin 3 → ℝ) :=
    ENNReal.ofReal (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T x y)
  have mD : Measurable D :=
    ((measurable_brownianTodaTransitionDensity hT oyTodaHamiltonian).comp
      (measurable_prodMk_left (x := x))).ennreal_ofReal
  have mU : Measurable U :=
    ((measurable_oyGiventalUpperTransitionDensity 1 hT).comp
      (measurable_prodMk_left (x := x))).ennreal_ofReal
  have mK : Measurable (fun y : Fin 3 → ℝ ↦ ∫⁻ z, f (y,z) ∂oyGiventalRankHiddenKernel 1 y) :=
    mf.lintegral_kernel_prod_right'
  change c*(∫⁻ y, D y*G y) =
    ∫⁻ y, (∫⁻ z, f (y,z) ∂oyGiventalRankHiddenKernel 1 y) ∂volume.withDensity U
  rw [lintegral_withDensity_eq_lintegral_mul _ mU mK]
  have mDG : Measurable (fun y : Fin 3 → ℝ ↦ D y*G y) := mD.mul mG
  rw [←lintegral_const_mul _ mDG]
  apply lintegral_congr
  intro y
  let Ψ := ENNReal.ofReal (oyTodaWhittakerGroundState y)
  have hΨ : Ψ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (oyTodaWhittakerGroundState_pos _))
  have hΨ' : Ψ ≠ ⊤ := ENNReal.ofReal_ne_top
  let W (z : Fin 2 → ℝ) :=
    ENNReal.ofReal (oyGiventalRankLink y z * oyTodaWhittakerGroundState z / oyTodaWhittakerGroundState y)
  have mW : Measurable W :=
    (((measurable_oyGiventalRankLink_joint.comp (measurable_const.prodMk measurable_id)).mul
      measurable_oyTodaWhittakerGroundState).div_const _).ennreal_ofReal
  have hW (z : Fin 2 → ℝ) : W z * f (y,z) = Ψ⁻¹ * L (y,z) := by
    unfold W L F Ψ
    rw [ENNReal.ofReal_div_of_pos (oyTodaWhittakerGroundState_pos y),div_eq_mul_inv,
      ENNReal.ofReal_mul (show 0 ≤ oyGiventalRankLink y z from (exp_pos _).le)]
    ac_rfl
  have hU : U y = (Ψ*c)*D y := by
    unfold U D Ψ c brownianTodaHTransition
    rw [ENNReal.ofReal_mul (div_nonneg (oyTodaWhittakerGroundState_pos y).le
      (oyTodaWhittakerGroundState_pos x).le),
      ENNReal.ofReal_div_of_pos (oyTodaWhittakerGroundState_pos x),div_eq_mul_inv]
  change c*(D y*G y) =
    U y*(∫⁻ z, f (y,z) ∂oyGiventalRankHiddenKernel 1 y)
  have mFy : Measurable (fun z : Fin 2 → ℝ ↦ f (y,z)) := mf.comp measurable_prodMk_left
  rw [oyGiventalRankHiddenKernel_apply,lintegral_withDensity_eq_lintegral_mul _ mW mFy]
  change c*(D y*G y) = U y*(∫⁻ z : Fin 2 → ℝ, W z*f (y,z))
  simp_rw [hW]
  have mLy : Measurable (fun z : Fin 2 → ℝ ↦ L (y,z)) := mL.comp measurable_prodMk_left
  rw [lintegral_const_mul _ mLy,hU]
  change c*(D y*G y) = (Ψ*c)*D y*(Ψ⁻¹*G y)
  calc
    _ = (Ψ*Ψ⁻¹)*(c*(D y*G y)) := by rw [ENNReal.mul_inv_cancel hΨ hΨ',one_mul]
    _ = _ := by ac_rfl

end HalfSpaceKPZ.Polymer
