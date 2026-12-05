module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankTransport
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankWeightedEnergy
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTransportCoordinates
public import HalfSpaceKPZ.Polymer.BrownianTodaEndpointDisintegration
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridStep

/-! # Full weighted Brownian transport under finite-start geometric insertion -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

private def readEndpoint {n : ℕ} (T : ℝ≥0)
    (q : (Fin (n+2) → Path) × (Fin (n+1) → ℝ)) : OYGiventalRows n :=
  (fun i ↦ q.1 i T,q.2)

private theorem measurable_readEndpoint {n : ℕ} (T : ℝ≥0) :
    Measurable (readEndpoint (n := n) T) := by
  have m (i : Fin (n+2)) : Measurable (fun q : (Fin (n+2) → Path) × (Fin (n+1) → ℝ) ↦ q.1 i T) :=
    (ContinuousMap.measurable_eval (T:ℝ)).comp ((measurable_pi_apply i).comp measurable_fst)
  exact (Measurable.of_eval m).prodMk measurable_snd

private theorem oyBrownianStartedPath_zero_scaled (a : ℝ) (p : Driver) :
    oyBrownianStartedPath 0 (brownianScaledTranslated a 1 p) = oyBrownianStartedPath a p := by
  ext t
  change 0+(a+1*p t.toNNReal) = a+p t.toNNReal
  rw [zero_add,one_mul]

private theorem oyBrownianStartedPath_scaled_terminal (T : ℝ≥0) (a : ℝ) (p : Driver) :
    oyBrownianStartedPath a p T = brownianScaledTranslated a 1 p T := by
  change a+p (T:ℝ).toNNReal = a+1*p T
  rw [Real.toNNReal_coe,one_mul]

private theorem ae_all_brownian_zero (n : ℕ) :
    ∀ᵐ p : Fin n → Driver ∂Measure.pi (fun _ ↦ P), ∀ i, p i 0 = 0 := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P) i).ae
    isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero

private theorem ofReal_exp_neg_add_mul (a b : ℝ) :
    ENNReal.ofReal (exp (-(a+b))) =
      ENNReal.ofReal (exp (-a))*ENNReal.ofReal (exp (-b)) := by
  rw [neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

/-- The full initial branching factor and lower path killing weight
become the terminal branching factor and upper path killing weight. -/
theorem lintegral_oyGiventalRank_weighted_paths {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (x : Fin (n+2) → ℝ)
    (f : (Fin (n+2) → C(ℝ,ℝ)) × (Fin (n+1) → ℝ) → ℝ≥0∞) (mf : Measurable f) :
    let μ := Measure.pi (fun _ : Fin (n+2) ↦ brownianPathLaw)
    let Y (z : Fin (n+1) → ℝ) (p : Fin (n+2) → C(ℝ≥0,ℝ)) (i : Fin (n+1)) :=
      oyBrownianStartedPath (z i) (p i.succ)
    let W (z : Fin (n+1) → ℝ) (p : Fin (n+2) → C(ℝ≥0,ℝ)) (i : Fin (n+1)) :=
      brownianScaledTranslated (z i) 1 (p i.succ)
    let Q (z : Fin (n+1) → ℝ) (p : Fin (n+2) → C(ℝ≥0,ℝ)) :=
      oyGiventalStoppedInsertion T (n+1) x (oyBrownianStartedPath (x 0) (p 0)) (Y z p)
    let U (p : Fin (n+2) → C(ℝ≥0,ℝ)) (i : Fin (n+2)) := brownianScaledTranslated (x i) 1 (p i)
    (∫⁻ z : Fin (n+1) → ℝ, (∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (W z p)) *
        f (Q z p)) ∂μ)) =
      ∫⁻ p, (∫⁻ z : Fin (n+1) → ℝ, ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (U p)) *
        (ENNReal.ofReal (oyGiventalRankLink (fun i ↦ U p i T) z) *
          f ((fun i ↦ oyPathWindowStop T (oyBrownianStartedPath (x i) (p i))),z))) ∂μ := by
  intro μ Y W Q U
  let F (q : (Fin (n+2) → Path) × (Fin (n+1) → ℝ)) :=
    ENNReal.ofReal (exp (-(oyGiventalLeftLinkEnergy (readEndpoint T q).1 q.2+
      oyGiventalTodaPathEnergy T q.1))) * f q
  have mF : Measurable F := (((measurable_oyGiventalLeftLinkEnergy.comp (measurable_readEndpoint T)).add
    ((measurable_oyGiventalTodaPathEnergy T).comp measurable_fst)).neg.exp.ennreal_ofReal).mul
      mf
  let I (q : Driver × (Fin (n+1) → ℝ × Driver)) :=
    oyGiventalInitialRightLinks x q.2 *
      F (oyGiventalStoppedInsertion T (n+1) x (oyBrownianStartedPath (x 0) q.1) (oyGiventalLowerBrownian q.2))
  have mI : Measurable I :=
    ((measurable_oyGiventalInitialRightLinks x).comp measurable_snd).mul
      (mF.comp ((measurable_oyGiventalStoppedInsertion T (n+1) x).comp
        (((measurable_oyBrownianStartedPath _).comp measurable_fst).prodMk
          ((measurable_oyGiventalLowerBrownian _).comp measurable_snd))))
  let O (q : (Fin (n+1) → Driver × ℝ) × Driver) :=
    oyGiventalTerminalRightLinks T x q.1 * F (oyGiventalRawObservation T x q.1 q.2)
  have mO : Measurable O :=
    ((measurable_oyGiventalTerminalRightLinks T x).comp measurable_fst).mul
      (mF.comp (measurable_oyGiventalRawObservation T x))
  have h := lintegral_oyGiventalStoppedInsertion_right hT (n+1) x F mF
  change (∫⁻ p, (∫⁻ q, I (p,q) ∂Measure.pi (fun _ ↦ (volume : Measure ℝ).prod P)) ∂P) =
    ∫⁻ q, (∫⁻ p, O (q,p) ∂P) ∂Measure.pi (fun _ ↦ P.prod (volume : Measure ℝ)) at h
  rw [lintegral_oyGivental_unpair_initial _ I mI,lintegral_oyGivental_unpair_terminal _ O mO] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr
    intro z
    apply lintegral_congr_ae
    filter_upwards [ae_all_brownian_zero (n+2)] with p hp
    have h0 : (fun i ↦ Y z p i 0) = z := by
      funext i
      change z i+p i.succ ((0:ℝ).toNNReal) = z i
      rw [Real.toNNReal_zero,hp,add_zero]
    have hA := oyGiventalStoppedInsertion_leftEnergy T x (oyBrownianStartedPath (x 0) (p 0)) (Y z p)
    change oyGiventalLeftLinkEnergy x (fun i ↦ Y z p i 0)+oyGiventalTodaPathEnergy T (Y z p) =
      oyGiventalLeftLinkEnergy (readEndpoint T (Q z p)).1 (Q z p).2+
        oyGiventalTodaPathEnergy T (Q z p).1 at hA
    rw [h0] at hA
    have hE : (fun i ↦ oyBrownianStartedPath 0 (W z p i)) = Y z p :=
      funext fun i ↦ oyBrownianStartedPath_zero_scaled (z i) (p i.succ)
    change ENNReal.ofReal (oyGiventalRankLink x z) *
        (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (W z p)) *
          f (Q z p)) =
      (∏ i : Fin (n+1), oyGiventalRightLink (x i.castSucc) (z i)) * F (Q z p)
    unfold F
    rw [brownianTodaRealWeight_eq_exp_pathEnergy,hE,oyGiventalRankLink_right_left,←hA,
      ofReal_exp_neg_add_mul]
    ac_rfl
  · apply lintegral_congr
    intro p
    apply lintegral_congr
    intro z
    let R (i : Fin (n+2)) := oyBrownianStartedPath (x i) (p i)
    let E (i : Fin (n+2)) := U p i T
    have hR : (fun i ↦ oyBrownianStartedPath 0 (U p i)) = R :=
      funext fun i ↦ oyBrownianStartedPath_zero_scaled (x i) (p i)
    have hEnd : readEndpoint T ((fun i ↦ oyPathWindowStop T (R i)),z) = (E,z) := by
      apply Prod.ext
      · funext i
        change oyPathWindowStop T (R i) T = E i
        rw [oyPathWindowStop_apply_of_mem T _ ⟨T.coe_nonneg,le_rfl⟩]
        exact oyBrownianStartedPath_scaled_terminal T (x i) (p i)
      · rfl
    have hObs : oyGiventalRawObservation T x (fun i ↦ (p i.castSucc,z i)) (p (Fin.last (n+1))) =
        ((fun i ↦ oyPathWindowStop T (R i)),z) := by
      have hP : Fin.snoc (fun i : Fin (n+1) ↦ p i.castSucc) (p (Fin.last (n+1))) = p :=
        Fin.snoc_init_self p
      unfold oyGiventalRawObservation
      dsimp only
      rw [hP]
    unfold O
    rw [hObs]
    unfold F
    rw [hEnd,oyGiventalTodaPathEnergy_stopped,ofReal_exp_neg_add_mul,
      brownianTodaRealWeight_eq_exp_pathEnergy,hR,oyGiventalRankLink_right_left]
    have hTerm : oyGiventalTerminalRightLinks T x (fun i ↦ (p i.castSucc,z i)) =
        ∏ i : Fin (n+1), oyGiventalRightLink (E i.castSucc) (z i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [oyBrownianStartedPath_scaled_terminal]
    rw [hTerm]
    ac_rfl

end HalfSpaceKPZ.Polymer
