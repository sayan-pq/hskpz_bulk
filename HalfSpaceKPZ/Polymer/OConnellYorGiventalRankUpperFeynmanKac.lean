module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankFiniteInput
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankWeightedPathTransport
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteKernel

/-! # Direct propagation of the stopped Feynman–Kac path law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)

private theorem measurable_linkJoint {n : ℕ} :
    Measurable (fun q : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ oyGiventalRankLink q.1 q.2) := by
  apply Continuous.measurable
  unfold oyGiventalRankLink whittakerGiventalLogEnergy
  fun_prop

private theorem lintegral_oyGiventalRankLink_groundState {n : ℕ} (x : Fin (n+2) → ℝ) :
    (∫⁻ z : Fin (n+1) → ℝ, ENNReal.ofReal (oyGiventalRankLink x z) *
      ENNReal.ofReal (oyTodaWhittakerGroundState z)) =
      ENNReal.ofReal (oyTodaWhittakerGroundState x) := by
  let ψ := ENNReal.ofReal (oyTodaWhittakerGroundState x)
  let W (z : Fin (n+1) → ℝ) := ENNReal.ofReal (oyGiventalRankLink x z) *
    ENNReal.ofReal (oyTodaWhittakerGroundState z)
  have mW : Measurable W :=
    ((measurable_linkJoint.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
      measurable_oyTodaWhittakerGroundState.ennreal_ofReal
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
  have h := measure_univ (μ := oyGiventalRankHiddenKernel n x)
  rw [oyGiventalRankHiddenKernel_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hNorm (z : Fin (n+1) → ℝ) :
      ENNReal.ofReal (oyGiventalRankLink x z*oyTodaWhittakerGroundState z/oyTodaWhittakerGroundState x) =
      ψ⁻¹*W z := by
    unfold W ψ
    rw [ENNReal.ofReal_div_of_pos (oyTodaWhittakerGroundState_pos x),div_eq_mul_inv,
      ENNReal.ofReal_mul (show 0 ≤ oyGiventalRankLink x z from (exp_pos _).le),mul_comm]
  simp_rw [hNorm] at h
  rw [lintegral_const_mul _ mW] at h
  change (∫⁻ z, W z) = ψ
  have hψ : ψ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (oyTodaWhittakerGroundState_pos _))
  have hψ' : ψ ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    _ = (ψ*ψ⁻¹)*(∫⁻ z, W z) := by rw [ENNReal.mul_inv_cancel hψ hψ',one_mul]
    _ = ψ := by rw [mul_assoc,h,mul_one]

private theorem oyGiventalFiniteInsertionPath_stop {n : ℕ} (T : ℝ≥0) (x : Fin (n+2) → ℝ)
    (y : Fin (n+1) → Path) (p : Driver) :
    (fun i ↦ oyPathWindowStop T (oyGiventalFiniteInsertionPath n x (y,p) i)) =
      (oyGiventalStoppedInsertion T (n+1) x (oyBrownianStartedPath (x 0) p) y).1 := by
  funext i
  apply oyPathWindowStop_eq
  intro s hs
  refine oyGiventalFiniteInsertion_eq_of_inputs (n+1) x _ _
    (p.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩) _ (fun _ _ _ ↦ rfl)
    (fun t _ ↦ ?_) s hs i
  change p t.toNNReal-p ((0:ℝ).toNNReal) =
    x 0+p t.toNNReal-(x 0+p ((0:ℝ).toNNReal))
  ring

private theorem oyGiventalFiniteInsertionPath_stop_lower {n : ℕ} (T : ℝ≥0) (x : Fin (n+2) → ℝ)
    (y : Fin (n+1) → Path) (p : Driver) :
    (fun i ↦ oyPathWindowStop T (oyGiventalFiniteInsertionPath n x
      ((fun j ↦ oyPathWindowStop T (y j)),p) i)) =
    (fun i ↦ oyPathWindowStop T (oyGiventalFiniteInsertionPath n x (y,p) i)) := by
  funext i
  apply oyPathWindowStop_eq
  intro s hs
  exact oyGiventalFiniteInsertion_eq_of_inputs (n+1) x _ _ _ _
    (fun j _ ht ↦ oyPathWindowStop_apply_of_mem T (y j) ht) (fun _ _ ↦ rfl) s hs i

/-- The canonical finite upper path kernel inherits the full stopped
Toda path density from the lower kernel by geometric insertion. -/
theorem oyGiventalFiniteUpperKernel_stoppedFeynmanKac {n : ℕ}
    (K : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel K]
    (hK : OYFiniteStartStoppedFeynmanKac n K) :
    OYFiniteStartStoppedFeynmanKac (n+1) (oyGiventalFiniteUpperKernel n K) := by
  intro T hT x f mf
  let A := oyGiventalFiniteInsertionPath n x
  let F (q : (Fin (n+1) → Path) × Driver) := f (fun i ↦ oyPathWindowStop T (A q i))
  have mA : Measurable A := (measurable_oyGiventalFiniteInsertionPath n).comp measurable_prodMk_left
  have mfS : Measurable (fun w : Fin (n+2) → Path ↦ f (fun i ↦ oyPathWindowStop T (w i))) :=
    mf.comp (Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp (measurable_pi_apply i))
  have mF : Measurable F := mfS.comp mA
  have hStop (w : Fin (n+1) → Path) (p : Driver) :
      F ((fun i ↦ oyPathWindowStop T (w i)),p) = F (w,p) :=
    congrArg f (oyGiventalFiniteInsertionPath_stop_lower T x w p)
  rw [oyGiventalFiniteUpperKernel_apply,lintegral_map mfS mA]
  change (∫⁻ q, F q ∂(((oyGiventalRankHiddenKernel n x).compProd K).snd.prod brownianPathLaw)) = _
  rw [lintegral_oyGivental_rank_finiteInput K hK hT x F mF hStop]
  let c := (ENNReal.ofReal (oyTodaWhittakerGroundState x))⁻¹
  let μ := Measure.pi (fun _ : Fin (n+2) ↦ brownianPathLaw)
  let D (z : Fin (n+1) → ℝ) (p : Fin (n+2) → Driver) :=
    ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (fun i ↦ brownianScaledTranslated (z i) 1 (p i.succ)))
  let Y (z : Fin (n+1) → ℝ) (p : Fin (n+2) → Driver) (i : Fin (n+1)) :=
    oyBrownianStartedPath (z i) (p i.succ)
  let Q (z : Fin (n+1) → ℝ) (p : Fin (n+2) → Driver) :=
    oyGiventalStoppedInsertion T (n+1) x (oyBrownianStartedPath (x 0) (p 0)) (Y z p)
  let F' (q : (Fin (n+2) → Path) × (Fin (n+1) → ℝ)) :=
    ENNReal.ofReal (oyTodaWhittakerGroundState q.2) * f q.1
  have mF' : Measurable F' :=
    (measurable_oyTodaWhittakerGroundState.comp measurable_snd).ennreal_ofReal.mul
      (mf.comp measurable_fst)
  have hF (z : Fin (n+1) → ℝ) (p : Fin (n+2) → Driver) :
      ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+p i.succ T)) *
        F (Y z p,p 0) = F' (Q z p) := by
    have hQ : (Q z p).2 = (fun i ↦ z i+p i.succ T) := by
      funext i
      change z i+p i.succ (T:ℝ).toNNReal = _
      rw [Real.toNNReal_coe]
    unfold F F'
    rw [hQ]
    exact congrArg (fun q ↦ ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+p i.succ T)) *
      f q) (oyGiventalFiniteInsertionPath_stop T x (Y z p) (p 0))
  change c*(∫⁻ z : Fin (n+1) → ℝ, (∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
    (D z p*(ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+p i.succ T))*F (Y z p,p 0))) ∂μ)) = _
  simp_rw [hF]
  have h := lintegral_oyGiventalRank_weighted_paths hT n x F' mF'
  change (∫⁻ z : Fin (n+1) → ℝ, (∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
    (D z p*F' (Q z p)) ∂μ)) = _ at h
  rw [h]
  apply congrArg (fun v ↦ c*v)
  apply lintegral_congr
  intro p
  let U (i : Fin (n+2)) := brownianScaledTranslated (x i) 1 (p i)
  let E (i : Fin (n+2)) := U i T
  let R (i : Fin (n+2)) := oyPathWindowStop T (oyBrownianStartedPath (x i) (p i))
  let W (z : Fin (n+1) → ℝ) := ENNReal.ofReal (oyGiventalRankLink E z) *
    ENNReal.ofReal (oyTodaWhittakerGroundState z)
  have mW : Measurable W :=
    ((measurable_linkJoint.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
      measurable_oyTodaWhittakerGroundState.ennreal_ofReal
  have hE : (fun i ↦ x i+p i T) = E := by
    funext i
    change x i + p i T = x i+1*p i T
    rw [one_mul]
  have hp (z : Fin (n+1) → ℝ) :
      ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian U) *
        (ENNReal.ofReal (oyGiventalRankLink E z) * F' (R,z)) =
      W z*(ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian U)*f R) := by
    unfold F' W
    ac_rfl
  change (∫⁻ z, ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian U) *
    (ENNReal.ofReal (oyGiventalRankLink E z) * F' (R,z))) =
    ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian U) *
      (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ x i+p i T))*f R)
  simp_rw [hp]
  rw [lintegral_mul_const _ mW,lintegral_oyGiventalRankLink_groundState E,hE]
  ac_rfl

end HalfSpaceKPZ.Polymer
