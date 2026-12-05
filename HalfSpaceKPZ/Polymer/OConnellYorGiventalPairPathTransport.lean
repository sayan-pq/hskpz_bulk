module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalOneSidedTransport
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFiniteFeynmanKac
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoInsertionCoordinates

/-! # One adjacent insertion as a stopped Brownian pair transformation -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The stopped rank-two observation after inserting one fresh Brownian
path into a specified lower Brownian path. -/
@[expose] def oyGiventalStoppedPair (T : ℝ≥0) (c x v : ℝ)
    (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : (Fin 2 → C(ℝ,ℝ)) × ℝ :=
  let w := oyGiventalFiniteInsertion 1 (oyRankTwoRow c x) (oyRankOneFiniteDriver (c+v) p.2)
    (oyBrownianStartedPath 0 p.1)
  (fun i ↦ oyPathWindowStop T (w i),c+v+p.2 T)

theorem measurable_oyGiventalStoppedPair (T : ℝ≥0) (c x : ℝ) :
    Measurable (fun q : ℝ × C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦ oyGiventalStoppedPair T c x q.1 q.2) := by
  let D := ℝ × C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
  let w (q : D) := oyGiventalFiniteInsertion 1 (oyRankTwoRow c x) (oyRankOneFiniteDriver (c+q.1) q.2.2)
    (oyBrownianStartedPath 0 q.2.1)
  have mL : Measurable (fun q : D ↦ oyRankOneFiniteDriver (c+q.1) q.2.2) :=
    measurable_oyRankOneFiniteDriver.comp ((measurable_fst.const_add _).prodMk measurable_snd.snd)
  have mW : Measurable w := (continuous_oyGiventalFiniteInsertion 1).measurable.comp
    (measurable_const.prodMk (mL.prodMk ((measurable_oyBrownianStartedPath 0).comp measurable_snd.fst)))
  have mS : Measurable (fun (q : D) i ↦ oyPathWindowStop T (w q i)) := Measurable.of_eval fun i ↦
    (measurable_oyPathWindowStop T).comp ((measurable_pi_apply i).comp mW)
  exact mS.prodMk ((measurable_fst.const_add _).add ((ContinuousMap.measurable_eval T).comp measurable_snd.snd))

private theorem oyGiventalStoppedPair_eq_shifted {T : ℝ≥0} (c x v : ℝ)
    (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) (hp : p.1 0 = 0) (hq : p.2 0 = 0) :
    let C := normalizedBrownianCenter p
    let D := normalizedBrownianDifference p
    let Q := oyRankTwoFiniteShift x (v,D)
    oyGiventalStoppedPair T c x v p =
      (fun i ↦ oyPathWindowStop T (oyRankTwoFreeCenteredRows c x (C,Q) i),
        c+(√2)⁻¹*C T+(oyRankTwoCarrierStep T x v D).2) := by
  intro C D Q
  apply Prod.ext
  · funext i
    ext s
    let u := min (max 0 s) (T:ℝ)
    have hu : 0 ≤ u := le_min (le_max_left _ _) T.coe_nonneg
    let U := u.toNNReal
    have hU : (U:ℝ) = u := Real.coe_toNNReal _ hu
    have hp' := oyGiventalFiniteInsertionEndpoint_rankTwo (T := U) c x v p.1 p.2 hp hq
    have hh := congrFun (congrArg Prod.fst hp') i
    change oyGiventalFiniteInsertion 1 (oyRankTwoRow c x) (oyRankOneFiniteDriver (c+v) p.2)
        (p.1.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩) i U =
      oyRankTwoRow (c+(√2)⁻¹*C U) (oyRankTwoCarrierStep U x v D).1 i at hh
    rw [hU] at hh
    change oyGiventalFiniteInsertion 1 (oyRankTwoRow c x) (oyRankOneFiniteDriver (c+v) p.2)
      (oyBrownianStartedPath 0 p.1) i u = oyRankTwoRow (c+(√2)⁻¹*C U) (x-Q U) i
    have hP : oyBrownianStartedPath 0 p.1 = p.1.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩ := by
      ext t
      exact zero_add _
    rw [hP,hh]
    exact congrArg (fun r ↦ oyRankTwoRow (c+(√2)⁻¹*C U) r i)
      (congrArg Prod.fst (oyRankTwoCarrierStep_eq_transport U x v D))
  · change c+v+p.2 T = c+(√2)⁻¹*C T+(oyRankTwoCarrierStep T x v D).2
    have hCenter := (normalizedBrownianCenter_difference_half_apply p T).1
    have hDiff := (normalizedBrownianCenter_difference_half_apply p T).2
    change (√2)⁻¹*C T = _ at hCenter
    change (√2)⁻¹*D T = _ at hDiff
    have hDiff' : D T/√2 = (p.2 T-p.1 T)/2 := by
      simpa only [div_eq_mul_inv,mul_comm] using hDiff
    simp only [oyRankTwoCarrierStep,Real.toNNReal_coe]
    rw [hCenter,hDiff']
    ring

/-- In the one-sided stopped pair law, two fresh Brownian paths enter
the insertion and two fresh Brownian paths are recovered in the
observed coordinates, weighted only by the terminal right link. -/
theorem lintegral_oyGiventalStoppedPair_right {T : ℝ≥0} (hT : 0 < T) (c x : ℝ)
    (f : (Fin 2 → C(ℝ,ℝ)) × ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ v : ℝ, ENNReal.ofReal (exp (-exp (v-x))) *
      ∫⁻ p, f (oyGiventalStoppedPair T c x v p) ∂brownianPathLaw.prod brownianPathLaw) =
      ∫⁻ p, (∫⁻ y : ℝ, ENNReal.ofReal (exp (-exp (y-(c+x+p.1 T)))) *
        f ((fun i ↦ oyPathWindowStop T (oyRankTwoFreeRows (oyRankTwoRow c x) p i)),y))
        ∂brownianPathLaw.prod brownianPathLaw := by
  let Ω := C(ℝ≥0,ℝ)
  let P := brownianPathLaw
  let M := matsumotoYorBrownianLaw
  let W (v : ℝ) := ENNReal.ofReal (exp (-exp (v-x)))
  let R := oyRankTwoFreeCenteredRows c x
  let cT (r : Ω) := c+(√2)⁻¹*r T
  let F (r : Ω) (p : Ω) (w : ℝ) := f ((fun i ↦ oyPathWindowStop T (R (r,p) i)),cT r+w)
  let G (q : (ℝ × Ω) × Ω) :=
    W q.1.1 * F q.1.2 (oyRankTwoFiniteShift x (q.1.1,q.2)) (oyRankTwoCarrierStep T x q.1.1 q.2).2
  let D (p : Ω × Ω) := (normalizedBrownianCenter p,normalizedBrownianDifference p)
  let E (p : Ω × Ω) := (normalizedBrownianCenter p,matsumotoYorHalfPath (normalizedBrownianDifference p))
  have mW : Measurable W := (measurable_id.sub_const x).exp.neg.exp.ennreal_ofReal
  have mR : Measurable R := measurable_oyRankTwoFreeCenteredRows c x
  have mc : Measurable cT := ((ContinuousMap.measurable_eval T).const_mul _).const_add _
  have mF : Measurable (fun q : (Ω × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2) := mf.comp
    ((Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp
      ((measurable_pi_apply i).comp (mR.comp measurable_fst))).prodMk
      ((mc.comp measurable_fst.fst).add measurable_snd))
  have mG : Measurable G := by
    have m' : Measurable (fun q : (ℝ × Ω) × Ω ↦ (q.1.1,q.2)) := measurable_fst.fst.prodMk measurable_snd
    exact (mW.comp measurable_fst.fst).mul (mF.comp
      ((measurable_fst.snd.prodMk ((measurable_oyRankTwoFiniteShift x).comp m')).prodMk
        ((measurable_oyRankTwoCarrierStep T x).comp m').snd))
  have mD : Measurable D := measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference
  have hD : (P.prod P).map D = P.prod P := map_normalizedBrownianCenter_difference
  have hZero : ∀ᵐ p : Ω × Ω ∂P.prod P, p.1 0 = 0 ∧ p.2 0 = 0 := by
    have m₁ : Measurable (fun p : Ω × Ω ↦ p.1 0) := (ContinuousMap.measurable_eval _).comp measurable_fst
    have m₂ : Measurable (fun p : Ω × Ω ↦ p.2 0) := (ContinuousMap.measurable_eval _).comp measurable_snd
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun m₁ measurable_const).inter (measurableSet_eq_fun m₂ measurable_const))).2
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with q hq
    exact ⟨hp,hq⟩
  have hRead (v : ℝ) :
      W v*(∫⁻ p, f (oyGiventalStoppedPair T c x v p) ∂P.prod P) =
        ∫⁻ r, ∫⁻ q, G ((v,r),q) ∂P ∂P := by
    have mΦ : Measurable (fun p : Ω × Ω ↦ G ((v,p.1),p.2)) :=
      mG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have h := lintegral_map mΦ mD (μ := P.prod P)
    rw [hD,lintegral_prod _ mΦ.aemeasurable] at h
    change (∫⁻ r, ∫⁻ q, G ((v,r),q) ∂P ∂P) = ∫⁻ p, G ((v,(D p).1),(D p).2) ∂P.prod P at h
    have mV : Measurable (fun p : Ω × Ω ↦ f (oyGiventalStoppedPair T c x v p)) :=
      (mf.comp (measurable_oyGiventalStoppedPair T c x)).comp measurable_prodMk_left
    rw [h,←lintegral_const_mul (W v) mV]
    apply lintegral_congr_ae
    filter_upwards [hZero] with p hp
    have h' := oyGiventalStoppedPair_eq_shifted (T := T) c x v p hp.1 hp.2
    exact congrArg (fun z ↦ W v*f z) h'
  change (∫⁻ v, W v*(∫⁻ p, f (oyGiventalStoppedPair T c x v p) ∂P.prod P)) = _
  simp_rw [hRead]
  have mJ : Measurable (fun p : ℝ × Ω ↦ ∫⁻ q, G (p,q) ∂P) := mG.lintegral_prod_right'
  rw [lintegral_lintegral_swap mJ.aemeasurable]
  let H (q : Ω × Ω) (w : ℝ) := ENNReal.ofReal (exp (-exp (w-(x-q.2 T)))) * F q.1 q.2 w
  have mH : Measurable (fun q : (Ω × Ω) × ℝ ↦ H q.1 q.2) := by
    have mB : Measurable (fun q : (Ω × Ω) × ℝ ↦ x-q.1.2 T) :=
      ((ContinuousMap.measurable_eval T).comp measurable_fst.snd).const_sub _
    exact ((measurable_snd.sub mB).exp.neg.exp.ennreal_ofReal).mul mF
  have hShift (r : Ω) : (∫⁻ v, ∫⁻ q, G ((v,r),q) ∂P) =
      ∫⁻ p, (∫⁻ w : ℝ, H (r,p) w) ∂M := by
    let f' (p : Ω × ℝ × ℝ) := F r p.1 p.2.2
    have m' : Measurable f' := mF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd.snd)
    have hStop (p : Ω) (v w : ℝ) : f' (matsumotoYorStop T p,v,w) = f' (p,v,w) := by
      change F r (matsumotoYorStop T p) w = F r p w
      apply congrArg f
      apply Prod.ext
      · funext i
        ext s
        let u := (min (max 0 s) (T:ℝ)).toNNReal
        have hu : u ≤ T := by
          simpa only [u,Real.toNNReal_coe] using Real.toNNReal_mono (min_le_right (max 0 s) (T:ℝ))
        change oyRankTwoRow (c+(√2)⁻¹*r u) (x-p (min u T)) i =
          oyRankTwoRow (c+(√2)⁻¹*r u) (x-p u) i
        rw [min_eq_left hu]
      · rfl
    have hOut (v : ℝ) : (∫⁻ q, G ((v,r),q) ∂P) =
        W v * (∫⁻ q, f' (oyRankTwoFiniteShift x (v,q),v,(oyRankTwoCarrierStep T x v q).2) ∂P) := by
      have mQ : Measurable (fun q : Ω ↦ (oyRankTwoFiniteShift x (v,q),v,(oyRankTwoCarrierStep T x v q).2)) :=
        ((measurable_oyRankTwoFiniteShift x).comp measurable_prodMk_left).prodMk
          (measurable_const.prodMk ((measurable_oyRankTwoCarrierStep T x).comp measurable_prodMk_left).snd)
      have mZ : Measurable (fun q : Ω ↦
          f' (oyRankTwoFiniteShift x (v,q),v,(oyRankTwoCarrierStep T x v q).2)) := m'.comp mQ
      exact lintegral_const_mul (W v) mZ
    simp_rw [hOut]
    exact lintegral_oyRankTwoCarrierShift_right hT x f' m' hStop
  simp_rw [hShift]
  have mInt : Measurable (fun q : Ω × Ω ↦ ∫⁻ w, H q w) := mH.lintegral_prod_right'
  rw [←lintegral_prod _ mInt.aemeasurable,←map_normalizedBrownianCenter_difference_half]
  have mE : Measurable E := measurable_normalizedBrownianCenter.prodMk
    (measurable_matsumotoYorHalfPath.comp measurable_normalizedBrownianDifference)
  rw [lintegral_map mInt mE]
  apply lintegral_congr
  intro p
  let a := cT (E p).1
  let z := oyRankTwoRow c x
  let g (y : ℝ) := ENNReal.ofReal (exp (-exp (y-(c+x+p.1 T)))) *
    f ((fun i ↦ oyPathWindowStop T (oyRankTwoFreeRows z p i)),y)
  have ma : Measurable (fun y ↦ a+y) := measurable_id.const_add _
  have mg : Measurable g :=
    ((measurable_id.sub_const _).exp.neg.exp.ennreal_ofReal).mul (mf.comp measurable_prodMk_left)
  have hA : c+x+p.1 T = a+(x-(E p).2 T) := by
    unfold a cT E
    obtain ⟨hC,hD⟩ := normalizedBrownianCenter_difference_half_apply p T
    rw [hC,hD]
    ring
  have hMap : (volume : Measure ℝ).map (fun y ↦ a+y) = volume :=
    (measurePreserving_add_left (volume : Measure ℝ) a).map_eq
  change (∫⁻ w, H (E p) w) = ∫⁻ y, g y
  conv_rhs => rw [←hMap,lintegral_map mg ma]
  apply lintegral_congr
  intro w
  change ENNReal.ofReal (exp (-exp (w-(x-(E p).2 T)))) *
      f ((fun i ↦ oyPathWindowStop T (R (E p) i)),a+w) = _
  unfold g
  rw [show R (E p) = oyRankTwoFreeRows z p from oyRankTwoFreeCenteredRows_rotate c x p,hA]
  congr 3
  ring_nf

end HalfSpaceKPZ.Polymer
