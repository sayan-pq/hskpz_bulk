module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankWeightedTransport
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridInduction

/-! # The lower Feynman–Kac law under the initial Whittaker link -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

private theorem measurable_oyGiventalRankLink_joint {n : ℕ} :
    Measurable (fun q : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ oyGiventalRankLink q.1 q.2) := by
  apply Continuous.measurable
  unfold oyGiventalRankLink whittakerGiventalLogEnergy
  fun_prop

private abbrev InputData (n : ℕ) := (Fin (n+1) → ℝ) × (Fin (n+1) → Driver)

private def lowerFree {n : ℕ} (q : InputData n) (i : Fin (n+1)) : Driver :=
  brownianScaledTranslated (q.1 i) 1 (q.2 i)

private theorem measurable_lowerFree {n : ℕ} : Measurable (lowerFree (n := n)) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  change Measurable (fun q : InputData n ↦ q.1 i+1*q.2 i t)
  exact ((measurable_pi_apply i).comp measurable_fst).add
    (((ContinuousMap.measurable_eval t).comp ((measurable_pi_apply i).comp measurable_snd)).const_mul 1)

private def lowerStarted {n : ℕ} (q : InputData n) (i : Fin (n+1)) : Path :=
  oyBrownianStartedPath (q.1 i) (q.2 i)

private theorem measurable_lowerStarted {n : ℕ} : Measurable (lowerStarted (n := n)) := by
  apply Measurable.of_eval
  intro i
  have m : Measurable (fun q : InputData n ↦ (q.1 i,q.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact measurable_oyBrownianStartedPath_joint.comp m

private theorem lowerFree_terminal {n : ℕ} (T : ℝ≥0) (q : InputData n) :
    (fun i ↦ lowerFree q i T) = (fun i ↦ q.1 i+q.2 i T) := by
  funext i
  change q.1 i+1*q.2 i T = _
  rw [one_mul]

/-- A finite-start lower path law on a stopped window, relative to
independent Brownian paths with the exact Toda killing weight. -/
@[expose] def OYFiniteStartStoppedFeynmanKac (n : ℕ)
    (K : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) : Prop :=
  ∀ (T : ℝ≥0), 0 < T → ∀ z : Fin (n+1) → ℝ, ∀ f : (Fin (n+1) → C(ℝ,ℝ)) → ℝ≥0∞,
    Measurable f →
    (∫⁻ w, f (fun i ↦ oyPathWindowStop T (w i)) ∂K z) =
      (ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹ *
        ∫⁻ p, ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian
          (fun i ↦ brownianScaledTranslated (z i) 1 (p i))) *
          (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+p i T)) *
            f (fun i ↦ oyPathWindowStop T (oyBrownianStartedPath (z i) (p i))))
          ∂Measure.pi (fun _ : Fin (n+1) ↦ brownianPathLaw)

set_option maxHeartbeats 700000 in
theorem lintegral_oyGivental_rank_finiteInput {n : ℕ}
    (K : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel K]
    (hK : OYFiniteStartStoppedFeynmanKac n K) {T : ℝ≥0} (hT : 0 < T) (x : Fin (n+2) → ℝ)
    (f : (Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ) → ℝ≥0∞) (mf : Measurable f)
    (hStop : ∀ (w : Fin (n+1) → C(ℝ,ℝ)) (p : C(ℝ≥0,ℝ)),
      f ((fun i ↦ oyPathWindowStop T (w i)),p) = f (w,p)) :
    let μ := Measure.pi (fun _ : Fin (n+2) ↦ brownianPathLaw)
    let B (p : Fin (n+2) → C(ℝ≥0,ℝ)) := Fin.tail p
    let c := (ENNReal.ofReal (oyTodaWhittakerGroundState x))⁻¹
    (∫⁻ q, f q ∂(((oyGiventalRankHiddenKernel n x).compProd K).snd.prod brownianPathLaw)) =
      c*(∫⁻ z : Fin (n+1) → ℝ, (∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
        (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian
          (fun i ↦ brownianScaledTranslated (z i) 1 (B p i))) *
          (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+B p i T)) *
            f ((fun i ↦ oyBrownianStartedPath (z i) (B p i)),p 0))) ∂μ)) := by
  intro μ B c
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
  let V := oyGiventalRankHiddenKernel n x
  let F (w : Fin (n+1) → Path) := ∫⁻ p : Driver, f (w,p) ∂P
  have mF : Measurable F := mf.lintegral_prod_right'
  rw [lintegral_prod _ mf.aemeasurable]
  change (∫⁻ w, F w ∂(V.compProd K).snd) = _
  rw [Measure.snd,lintegral_map mF measurable_snd]
  have mFs : Measurable (fun q : (Fin (n+1) → ℝ) × (Fin (n+1) → Path) ↦ F q.2) :=
    mF.comp measurable_snd
  rw [Measure.lintegral_compProd mFs]
  let W (z : Fin (n+1) → ℝ) := ENNReal.ofReal (oyGiventalRankLink x z *
    oyTodaWhittakerGroundState z / oyTodaWhittakerGroundState x)
  have mLink : Measurable (fun z : Fin (n+1) → ℝ ↦ ENNReal.ofReal (oyGiventalRankLink x z)) :=
    (measurable_oyGiventalRankLink_joint.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have mW : Measurable W :=
    (((measurable_oyGiventalRankLink_joint.comp (measurable_const.prodMk measurable_id)).mul
      measurable_oyTodaWhittakerGroundState).div_const _).ennreal_ofReal
  have mV : Measurable (fun z : Fin (n+1) → ℝ ↦ ∫⁻ w, F w ∂K z) :=
    mF.lintegral_kernel
  change (∫⁻ z, (∫⁻ w, F w ∂K z) ∂V) = _
  rw [show V = volume.withDensity W from oyGiventalRankHiddenKernel_apply x,
    lintegral_withDensity_eq_lintegral_mul _ mW mV]
  let Pn := Measure.pi (fun _ : Fin (n+1) ↦ P)
  let Θ (q : InputData n) := ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree q)) *
    ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ lowerFree q i T))
  have mE : Measurable (fun q : InputData n ↦ (fun i ↦ lowerFree q i T)) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval T).comp
      ((measurable_pi_apply i).comp measurable_lowerFree)
  have mΘ : Measurable Θ :=
    ((measurable_brownianTodaRealWeight T oyTodaHamiltonian).comp measurable_lowerFree).ennreal_ofReal.mul
      (measurable_oyTodaWhittakerGroundState.comp mE).ennreal_ofReal
  let J (z : Fin (n+1) → ℝ) (q : Driver × (Fin (n+1) → Driver)) :=
    Θ (z,q.2)*f (lowerStarted (z,q.2),q.1)
  have mJ : Measurable (Function.uncurry J) := by
    have mQ : Measurable (fun q : (Fin (n+1) → ℝ) × (Driver × (Fin (n+1) → Driver)) ↦
      (q.1,q.2.2)) := measurable_fst.prodMk measurable_snd.snd
    exact (mΘ.comp mQ).mul
      (mf.comp ((measurable_lowerStarted.comp mQ).prodMk measurable_snd.fst))
  let JI (z : Fin (n+1) → ℝ) := ∫⁻ q, J z q ∂P.prod Pn
  have mJI : Measurable JI := mJ.lintegral_prod_right'
  have hF (z : Fin (n+1) → ℝ) :
      (∫⁻ w, F w ∂K z) = (ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹*JI z := by
    have h := hK T hT z F mF
    have hStopF (w : Fin (n+1) → Path) : F (fun i ↦ oyPathWindowStop T (w i)) = F w := by
      apply lintegral_congr
      intro p
      exact hStop w p
    simp_rw [hStopF] at h
    have hJ (q : Fin (n+1) → Driver) :
        ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree (z,q))) *
          (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+q i T)) * F (lowerStarted (z,q))) =
          ∫⁻ p : Driver, J z (p,q) ∂P := by
      have m : Measurable (fun p : Driver ↦ f (lowerStarted (z,q),p)) :=
        mf.comp (measurable_prodMk_left (x := lowerStarted (z,q)))
      rw [←lowerFree_terminal T (z,q)]
      unfold J Θ F
      rw [←mul_assoc]
      exact (lintegral_const_mul _ m).symm
    have hI :
        (∫⁻ q, ∫⁻ p : Driver, J z (p,q) ∂P ∂Pn) = JI z :=
      (lintegral_prod_symm _ (Measurable.of_uncurry_left (f := J) mJ (x := z)).aemeasurable).symm
    change (∫⁻ w, F w ∂K z) =
      (ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹ *
        ∫⁻ q, ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree (z,q))) *
          (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+q i T)) * F (lowerStarted (z,q))) ∂Pn at h
    simp_rw [hJ,hI] at h
    exact h
  simp_rw [hF]
  have hW (z : Fin (n+1) → ℝ) :
      W z*((ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹*JI z) =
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
  have hW' : (∫⁻ z, W z*((ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹*JI z)) =
      ∫⁻ z, c*(ENNReal.ofReal (oyGiventalRankLink x z)*JI z) := lintegral_congr hW
  change (∫⁻ z, W z*((ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹*JI z)) = _
  rw [hW']
  have mLJI : Measurable (fun z : Fin (n+1) → ℝ ↦ ENNReal.ofReal (oyGiventalRankLink x z)*JI z) :=
    mLink.mul mJI
  rw [lintegral_const_mul _ mLJI]
  apply congrArg (fun v ↦ c*v)
  apply lintegral_congr
  intro z
  have mJz : Measurable (J z) := Measurable.of_uncurry_left (f := J) mJ
  have mB : Measurable (fun p : Fin (n+2) → Driver ↦ (p 0,B p)) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply i.succ)
  have hR (p : Fin (n+2) → Driver) :
      ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree (z,B p))) *
        (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+B p i T)) *
          f (lowerStarted (z,B p),p 0))) =
      ENNReal.ofReal (oyGiventalRankLink x z) * J z (p 0,B p) := by
    unfold J Θ
    rw [lowerFree_terminal]
    ac_rfl
  change _ = ∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree (z,B p))) *
        (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+B p i T)) *
          f (lowerStarted (z,B p),p 0))) ∂μ
  simp_rw [hR]
  have mR : Measurable (fun p : Fin (n+2) → Driver ↦ ENNReal.ofReal (oyGiventalRankLink x z) *
      J z (p 0,B p)) := measurable_const.mul (mJz.comp mB)
  have mLJ : Measurable (fun q : Driver × (Fin (n+1) → Driver) ↦
      ENNReal.ofReal (oyGiventalRankLink x z)*J z q) := measurable_const.mul mJz
  rw [←lintegral_const_mul _ mJz,lintegral_prod _ mLJ.aemeasurable]
  symm
  simpa only [B,Fin.cons_zero,Fin.tail_cons] using lintegral_finCons P (n+1) _ mR

end HalfSpaceKPZ.Polymer
