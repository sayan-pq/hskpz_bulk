module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeProduct
public import HalfSpaceKPZ.Polymer.BrownianTodaEndpointDisintegration
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridStep

/-! # The weighted three-line Brownian transport at finite starting rows -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

theorem measurable_oyGiventalRankLink_joint {n : ℕ} :
    Measurable (fun q : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ oyGiventalRankLink q.1 q.2) := by
  apply Continuous.measurable
  unfold oyGiventalRankLink whittakerGiventalLogEnergy
  fun_prop

theorem oyGiventalRankLink_rankThree (x : Fin 3 → ℝ) (z : Fin 2 → ℝ) :
    ENNReal.ofReal (oyGiventalRankLink x z) =
      oyGiventalRightLink (x 0) (z 0) * (oyGiventalRightLink (x 1) (z 1) *
        ENNReal.ofReal (exp (-(exp (x 1-z 0)+exp (x 2-z 1))))) := by
  unfold oyGiventalRankLink whittakerGiventalLogEnergy oyGiventalRightLink
  simp only [Fin.sum_univ_two,Fin.castSucc_zero,show (0 : Fin 2).succ = 1 from rfl,
    show (1 : Fin 2).castSucc = 1 from rfl,show (1 : Fin 2).succ = 2 from rfl]
  rw [←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_mul (exp_pos _).le,←exp_add,←exp_add]
  congr 2
  ring

theorem brownianTodaRealWeight_rankThree_action (T : ℝ≥0) (p : Fin 3 → C(ℝ≥0,ℝ)) :
    brownianTodaRealWeight T oyTodaHamiltonian p =
      exp (-(oyGiventalPairAction T (oyBrownianStartedPath 0 (p 0)) (oyBrownianStartedPath 0 (p 1)) +
        oyGiventalPairAction T (oyBrownianStartedPath 0 (p 1)) (oyBrownianStartedPath 0 (p 2)))) := by
  unfold brownianTodaRealWeight
  rw [Fin.prod_univ_two]
  unfold bridgeSoftWeight oyTodaHamiltonian oyGiventalPairAction
  rw [←exp_add]
  simp only [oyBrownianStartedPath,ContinuousMap.coe_mk,zero_add]
  rw [intervalIntegral.integral_of_le T.coe_nonneg,intervalIntegral.integral_of_le T.coe_nonneg,
    restrict_Ioc_eq_restrict_Icc]
  simp only [show (0 : Fin 2).succ = 1 from rfl,show (0 : Fin 2).castSucc = 0 from rfl,
    show (1 : Fin 2).castSucc = 1 from rfl,show (1 : Fin 2).succ = 2 from rfl]
  congr 1
  ring

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

private def endpointRead (T : ℝ≥0) (q : (Fin 3 → Path) × (Fin 2 → ℝ)) : OYGiventalRows 1 :=
  (fun i ↦ q.1 i T,q.2)

private theorem measurable_endpointRead (T : ℝ≥0) : Measurable (endpointRead T) := by
  have m (i : Fin 3) : Measurable (fun q : (Fin 3 → Path) × (Fin 2 → ℝ) ↦ q.1 i T) :=
    (ContinuousMap.measurable_eval (T:ℝ)).comp ((measurable_pi_apply i).comp measurable_fst)
  exact (Measurable.of_eval m).prodMk measurable_snd

private def rawThree (x : Fin 3 → ℝ) (p : Fin 3 → Driver) (i : Fin 3) : Driver :=
  brownianScaledTranslated (x i) 1 (p i)

private theorem measurable_rawThree (x : Fin 3 → ℝ) : Measurable (rawThree x) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  change Measurable (fun p : Fin 3 → Driver ↦ x i+1*p i t)
  exact (((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).const_mul 1).const_add _

private theorem rawThree_apply (x : Fin 3 → ℝ) (p : Fin 3 → Driver) (i : Fin 3) (t : ℝ≥0) :
    rawThree x p i t = x i+p i t := by
  change x i+1*p i t = _
  rw [one_mul]

private def lowerTwo (z : Fin 2 → ℝ) (p : Fin 3 → Driver) : Fin 2 → Path :=
  fun i ↦ oyBrownianStartedPath (z i) (p i.succ)

private theorem measurable_lowerTwo :
    Measurable (fun q : (Fin 2 → ℝ) × (Fin 3 → Driver) ↦ lowerTwo q.1 q.2) := by
  apply Measurable.of_eval
  intro i
  have m : Measurable (fun q : (Fin 2 → ℝ) × (Fin 3 → Driver) ↦ (q.1 i,q.2 i.succ)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i.succ).comp measurable_snd)
  exact measurable_oyBrownianStartedPath_joint.comp m

private def startedThreeWindow (T : ℝ≥0) (x : Fin 3 → ℝ) (z : Fin 2 → ℝ) (p : Fin 3 → Driver) :
    (Fin 3 → Path) × (Fin 2 → ℝ) :=
  oyGiventalThreeWindow T x (oyBrownianStartedPath (x 0) (p 0)) (lowerTwo z p)

private theorem measurable_startedThreeWindow (T : ℝ≥0) (x : Fin 3 → ℝ) :
    Measurable (fun q : (Fin 2 → ℝ) × (Fin 3 → Driver) ↦ startedThreeWindow T x q.1 q.2) := by
  have mD : Measurable (fun q : (Fin 2 → ℝ) × (Fin 3 → Driver) ↦
      oyBrownianStartedPath (x 0) (q.2 0)) :=
    (measurable_oyBrownianStartedPath _).comp ((measurable_pi_apply 0).comp measurable_snd)
  have mW : Measurable (fun q : (Fin 2 → ℝ) × (Fin 3 → Driver) ↦ oyGiventalFiniteInsertion
      2 x (lowerTwo q.1 q.2) (oyBrownianStartedPath (x 0) (q.2 0))) :=
    (continuous_oyGiventalFiniteInsertion 2).measurable.comp
      (measurable_const.prodMk (measurable_lowerTwo.prodMk mD))
  have mL : Measurable (fun q : (Fin 2 → ℝ) × (Fin 3 → Driver) ↦
      (fun i ↦ lowerTwo q.1 q.2 i T)) := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_lowerTwo)
  have h (q : (Fin 2 → ℝ) × (Fin 3 → Driver)) :
      startedThreeWindow T x q.1 q.2 =
        ((fun i ↦ oyPathWindowStop T (oyGiventalFiniteInsertion
          2 x (lowerTwo q.1 q.2) (oyBrownianStartedPath (x 0) (q.2 0)) i)),
          (fun i ↦ lowerTwo q.1 q.2 i T)) := oyGiventalThreeWindow_eq_insertion _ _ _ _
  simp_rw [h]
  exact (Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp
    ((measurable_pi_apply i).comp mW)).prodMk mL

set_option maxHeartbeats 700000 in
/-- The logarithmic insertion sends the initial branching factor and the
lower Toda weight to the terminal branching factor and upper Toda weight. -/
theorem lintegral_oyGiventalRankThree_weighted {T : ℝ≥0} (hT : 0 < T) (x : Fin 3 → ℝ)
    (f : OYGiventalRows 1 → ℝ≥0∞) (mf : Measurable f) :
    let μ := Measure.pi (fun _ : Fin 3 ↦ brownianPathLaw)
    let Y (z : Fin 2 → ℝ) (p : Fin 3 → C(ℝ≥0,ℝ)) (i : Fin 2) := oyBrownianStartedPath (z i) (p i.succ)
    let Q (z : Fin 2 → ℝ) (p : Fin 3 → C(ℝ≥0,ℝ)) :=
      oyGiventalThreeWindow T x (oyBrownianStartedPath (x 0) (p 0)) (Y z p)
    let U (p : Fin 3 → C(ℝ≥0,ℝ)) (i : Fin 3) := brownianScaledTranslated (x i) 1 (p i)
    (∫⁻ z : Fin 2 → ℝ, ∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (exp (-oyGiventalPairAction T (Y z p 0) (Y z p 1))) *
        f ((fun i ↦ (Q z p).1 i T),(Q z p).2)) ∂μ) =
      ∫⁻ p, (∫⁻ z : Fin 2 → ℝ, ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (U p)) *
        (ENNReal.ofReal (oyGiventalRankLink (fun i ↦ U p i T) z) *
          f ((fun i ↦ U p i T),z))) ∂μ := by
  intro μ Y Q U
  let F (q : (Fin 3 → Path) × (Fin 2 → ℝ)) :=
    ENNReal.ofReal (exp (-oyGiventalThreeLeftAction T q.1 q.2)) * f (endpointRead T q)
  have mF : Measurable F :=
    (measurable_oyGiventalThreeLeftAction T).neg.exp.ennreal_ofReal.mul (mf.comp (measurable_endpointRead T))
  have mI : Measurable (fun q : (Fin 2 → ℝ) × (Fin 3 → Driver) ↦
      ENNReal.ofReal (oyGiventalRankLink x q.1) *
        (ENNReal.ofReal (exp (-oyGiventalPairAction T (Y q.1 q.2 0) (Y q.1 q.2 1))) *
          f (endpointRead T (Q q.1 q.2)))) := by
    have mY (i : Fin 2) : Measurable (fun q : (Fin 2 → ℝ) × (Fin 3 → Driver) ↦ Y q.1 q.2 i) :=
      (measurable_pi_apply i).comp measurable_lowerTwo
    exact (measurable_oyGiventalRankLink_joint.comp (measurable_const.prodMk measurable_fst)).ennreal_ofReal.mul
      (((continuous_oyGiventalPairAction T).measurable.comp ((mY 0).prodMk (mY 1))).neg.exp.ennreal_ofReal.mul
        (mf.comp ((measurable_endpointRead T).comp (measurable_startedThreeWindow T x))))
  have mU : Measurable (fun p : Fin 3 → Driver ↦ (fun i ↦ U p i T)) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval _).comp
      ((measurable_pi_apply i).comp (measurable_rawThree x))
  have mO : Measurable (fun q : (Fin 3 → Driver) × (Fin 2 → ℝ) ↦
      ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (U q.1)) *
        (ENNReal.ofReal (oyGiventalRankLink (fun i ↦ U q.1 i T) q.2) *
          f ((fun i ↦ U q.1 i T),q.2))) :=
    ((measurable_brownianTodaRealWeight T oyTodaHamiltonian).comp ((measurable_rawThree x).comp
      measurable_fst)).ennreal_ofReal.mul
      ((measurable_oyGiventalRankLink_joint.comp ((mU.comp measurable_fst).prodMk
        measurable_snd)).ennreal_ofReal.mul (mf.comp ((mU.comp measurable_fst).prodMk measurable_snd)))
  change (∫⁻ z : Fin 2 → ℝ, ∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (exp (-oyGiventalPairAction T (Y z p 0) (Y z p 1))) *
        f (endpointRead T (Q z p))) ∂μ) = _
  rw [lintegral_oyRankThree_input _ mI,lintegral_oyRankThree_output _ mO]
  have h := lintegral_oyGiventalThreeWindow_right hT x F mF
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr
    intro b
    let G (q : Driver × ℝ × (Driver × Driver)) :=
      oyGiventalRightLink (x 0) q.2.1 *
        F (Q ![q.2.1,b] ![q.2.2.1,q.2.2.2,q.1])
    have mZ : Measurable (fun q : Driver × ℝ × (Driver × Driver) ↦ (![q.2.1,b] : Fin 2 → ℝ)) := by
      apply Measurable.of_eval
      intro i
      fin_cases i
      · exact measurable_snd.fst
      · exact measurable_const
    have mB : Measurable (fun q : Driver × ℝ × (Driver × Driver) ↦
        (![q.2.2.1,q.2.2.2,q.1] : Fin 3 → Driver)) := by
      apply Measurable.of_eval
      intro i
      fin_cases i
      · exact measurable_snd.snd.fst
      · exact measurable_snd.snd.snd
      · exact measurable_fst
    have mG : Measurable G :=
      (measurable_oyGiventalRightLink.comp (measurable_const.prodMk measurable_snd.fst)).mul
        (mF.comp ((measurable_startedThreeWindow T x).comp (mZ.prodMk mB)))
    have mG' : Measurable (fun q : (Driver × ℝ) × (Driver × Driver) ↦
        G (q.1.1,q.1.2,q.2)) := mG.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have h₀ : Measurable (fun p₂ : Driver ↦ ∫⁻ a : ℝ,
        (∫⁻ p : Driver × Driver, G (p₂,a,p) ∂P.prod P)) :=
      mG'.lintegral_prod_right'.lintegral_prod_right'
    change _ = oyGiventalRightLink (x 1) b *
      (∫⁻ p₂ : Driver, ∫⁻ a : ℝ, oyGiventalRightLink (x 0) a *
        ∫⁻ p : Driver × Driver, F (Q ![a,b] ![p.1,p.2,p₂]) ∂P.prod P ∂volume ∂P)
    have hPull (p₂ : Driver) (a : ℝ) :
        (oyGiventalRightLink (x 0) a * ∫⁻ p : Driver × Driver, F (Q ![a,b] ![p.1,p.2,p₂]) ∂P.prod P) =
          ∫⁻ p : Driver × Driver, G (p₂,a,p) ∂P.prod P := by
      have mP : Measurable (fun p : Driver × Driver ↦ (![p.1,p.2,p₂] : Fin 3 → Driver)) := by
        apply Measurable.of_eval
        intro i
        fin_cases i
        · exact measurable_fst
        · exact measurable_snd
        · exact measurable_const
      have m : Measurable (fun p : Driver × Driver ↦ F (Q ![a,b] ![p.1,p.2,p₂])) :=
        mF.comp ((measurable_startedThreeWindow T x).comp
          ((measurable_const (a := (![a,b] : Fin 2 → ℝ))).prodMk mP))
      exact (lintegral_const_mul _ m).symm
    simp_rw [hPull]
    rw [←lintegral_const_mul _ h₀]
    apply lintegral_congr_ae
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p₂ hp₂
    have h₁ : Measurable (fun a : ℝ ↦ ∫⁻ p : Driver × Driver, G (p₂,a,p) ∂P.prod P) :=
      (show Measurable (fun q : ℝ × (Driver × Driver) ↦ G (p₂,q.1,q.2)) from
        mG.comp (measurable_prodMk_left (x := p₂))).lintegral_prod_right'
    rw [←lintegral_const_mul _ h₁]
    apply lintegral_congr
    intro a
    have h₂ : Measurable (fun p : Driver × Driver ↦ G (p₂,a,p)) :=
      mG'.comp (measurable_prodMk_left (x := (p₂,a)))
    rw [←lintegral_const_mul _ h₂]
    apply lintegral_congr_ae
    have m : Measurable (fun p : Driver × Driver ↦ p.2 0) :=
      (ContinuousMap.measurable_eval _).comp measurable_snd
    have ha : ∀ᵐ p : Driver × Driver ∂P.prod P, p.2 0 = 0 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun m measurable_const)).2
      exact ae_of_all _ fun _ ↦ isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
    filter_upwards [ha] with p hp
    let z : Fin 2 → ℝ := ![a,b]
    let B : Fin 3 → Driver := ![p.1,p.2,p₂]
    have hA := oyGiventalThreeWindow_leftAction T x (oyBrownianStartedPath (x 0) p.1)
      (Y z B)
    have hz₀ : Y z B 0 0 = a := by
      change a+p.2 ((0:ℝ).toNNReal) = a
      rw [Real.toNNReal_zero,hp,add_zero]
    have hz₁ : Y z B 1 0 = b := by
      change b+p₂ ((0:ℝ).toNNReal) = b
      rw [Real.toNNReal_zero,hp₂,add_zero]
    change oyGiventalThreeLeftAction T (Q z B).1 (Q z B).2 =
      exp (x 1-Y z B 0 0)+exp (x 2-Y z B 1 0)+
        oyGiventalPairAction T (Y z B 0) (Y z B 1) at hA
    rw [hz₀,hz₁] at hA
    change ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (exp (-oyGiventalPairAction T (Y z B 0) (Y z B 1))) *
        f (endpointRead T (Q z B))) =
      oyGiventalRightLink (x 1) b * (oyGiventalRightLink (x 0) a *
        (ENNReal.ofReal (exp (-oyGiventalThreeLeftAction T (Q z B).1 (Q z B).2)) *
          f (endpointRead T (Q z B))))
    rw [oyGiventalRankLink_rankThree,hA]
    let r := exp (x 1-a)+exp (x 2-b)
    let E := oyGiventalPairAction T (Y z B 0) (Y z B 1)
    have hSplit : ENNReal.ofReal (exp (-(r+E))) =
        ENNReal.ofReal (exp (-r))*ENNReal.ofReal (exp (-E)) := by
      rw [neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
    change (oyGiventalRightLink (x 0) a * (oyGiventalRightLink (x 1) b *
      ENNReal.ofReal (exp (-r)))) * (ENNReal.ofReal (exp (-E)) * _) =
      oyGiventalRightLink (x 1) b * (oyGiventalRightLink (x 0) a *
        (ENNReal.ofReal (exp (-(r+E))) * _))
    rw [hSplit]
    ac_rfl
  · apply lintegral_congr
    intro p₀
    apply lintegral_congr
    intro y₀
    let W (q : (Driver × Driver) × ℝ) :=
      oyGiventalRightLink (oyPathWindowStop T (oyBrownianStartedPath (x 1) q.1.1) T) q.2 *
        F (![oyPathWindowStop T (oyBrownianStartedPath (x 0) p₀),
          oyPathWindowStop T (oyBrownianStartedPath (x 1) q.1.1),
          oyPathWindowStop T (oyBrownianStartedPath (x 2) q.1.2)],![y₀,q.2])
    have mB : Measurable (fun q : (Driver × Driver) × ℝ ↦ (![p₀,q.1.1,q.1.2] : Fin 3 → Driver)) :=
      Measurable.of_eval fun i ↦ by
        fin_cases i
        · exact measurable_const
        · exact measurable_fst.fst
        · exact measurable_fst.snd
    have mW : Measurable W := by
      have mS (i : Fin 3) : Measurable (fun q : (Driver × Driver) × ℝ ↦ oyPathWindowStop T
          (oyBrownianStartedPath (x i) (![p₀,q.1.1,q.1.2] i))) :=
        (measurable_oyPathWindowStop T).comp ((measurable_oyBrownianStartedPath _).comp
          ((measurable_pi_apply i).comp mB))
      have mS' : Measurable (fun q : (Driver × Driver) × ℝ ↦
          (![oyPathWindowStop T (oyBrownianStartedPath (x 0) p₀),
            oyPathWindowStop T (oyBrownianStartedPath (x 1) q.1.1),
            oyPathWindowStop T (oyBrownianStartedPath (x 2) q.1.2)] : Fin 3 → Path)) := by
        apply Measurable.of_eval
        intro i
        fin_cases i
        · exact mS 0
        · exact mS 1
        · exact mS 2
      exact (measurable_oyGiventalRightLink.comp
        (((ContinuousMap.measurable_eval _).comp (mS 1)).prodMk measurable_snd)).mul
        (mF.comp (mS'.prodMk
          (Measurable.of_eval fun i ↦ by
            fin_cases i
            · exact measurable_const
            · exact measurable_snd)))
    change oyGiventalRightLink (oyPathWindowStop T (oyBrownianStartedPath (x 0) p₀) T) y₀ *
      (∫⁻ p : Driver × Driver, (∫⁻ y₁ : ℝ, W (p,y₁)) ∂P.prod P) = _
    have h₀ : Measurable (fun p : Driver × Driver ↦ ∫⁻ y₁ : ℝ, W (p,y₁)) :=
      mW.lintegral_prod_right'
    rw [←lintegral_const_mul _ h₀]
    apply lintegral_congr
    intro p
    have h₁ : Measurable (fun y₁ : ℝ ↦ W (p,y₁)) :=
      mW.comp measurable_prodMk_left
    rw [←lintegral_const_mul _ h₁]
    apply lintegral_congr
    intro y₁
    let z : Fin 2 → ℝ := ![y₀,y₁]
    let B : Fin 3 → Driver := ![p₀,p.1,p.2]
    let A (i : Fin 3) := oyBrownianStartedPath (x i) (B i)
    let E (i : Fin 3) := U B i T
    have hTmem : (T:ℝ) ∈ Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
    have hE (i : Fin 3) : oyPathWindowStop T (A i) T = E i := by
      rw [oyPathWindowStop_apply_of_mem T _ hTmem]
      change x i+B i (T:ℝ).toNNReal = rawThree x B i T
      rw [Real.toNNReal_coe,rawThree_apply]
    have hEnd : endpointRead T ((fun i ↦ oyPathWindowStop T (A i)),z) = (E,z) :=
      Prod.ext (funext hE) rfl
    have hA (i : Fin 3) : oyBrownianStartedPath 0 (U B i) = A i := by
      ext s
      change 0+rawThree x B i s.toNNReal = x i+B i s.toNNReal
      rw [zero_add,rawThree_apply]
    have hVec : (![oyPathWindowStop T (oyBrownianStartedPath (x 0) p₀),
          oyPathWindowStop T (oyBrownianStartedPath (x 1) p.1),
          oyPathWindowStop T (oyBrownianStartedPath (x 2) p.2)] : Fin 3 → Path) =
        fun i ↦ oyPathWindowStop T (A i) := by
      funext i
      fin_cases i <;> rfl
    unfold W
    rw [hVec]
    change oyGiventalRightLink (oyPathWindowStop T (A 0) T) y₀ *
      (oyGiventalRightLink (oyPathWindowStop T (A 1) T) y₁ *
        F ((fun i ↦ oyPathWindowStop T (A i)),z)) = _
    unfold F
    rw [hE 0,hE 1,hEnd,oyGiventalThreeLeftAction_stopped]
    change _ = ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (U B)) *
      (ENNReal.ofReal (oyGiventalRankLink E z) * f (E,z))
    rw [brownianTodaRealWeight_rankThree_action,oyGiventalRankLink_rankThree]
    simp_rw [hA]
    unfold oyGiventalThreeLeftAction
    rw [show -(exp (A 1 T-z 0)+exp (A 2 T-z 1)+oyGiventalPairAction T (A 0) (A 1)+
          oyGiventalPairAction T (A 1) (A 2)) =
        -(exp (A 1 T-z 0)+exp (A 2 T-z 1))-
          (oyGiventalPairAction T (A 0) (A 1)+oyGiventalPairAction T (A 1) (A 2)) by ring,
      sub_eq_add_neg,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
    have hEnd' (i : Fin 3) : A i T = E i := (oyPathWindowStop_apply_of_mem T _ hTmem).symm.trans (hE i)
    rw [hEnd' 1,hEnd' 2]
    ac_rfl

end HalfSpaceKPZ.Polymer
