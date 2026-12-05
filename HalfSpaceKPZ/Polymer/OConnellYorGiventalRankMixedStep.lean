module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankFiniteInput

/-! # The arbitrary-width mixed Toda transition from the stopped lower law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

private theorem oyGiventalFiniteInsertionEndpoint_eq_stopped (n : ℕ) (T : ℝ≥0) (x : Fin (n+2) → ℝ)
    (y : Fin (n+1) → Path) (p : Driver) :
    oyGiventalFiniteInsertionEndpoint n T x (y,p) =
      let Q := oyGiventalStoppedInsertion T (n+1) x (oyBrownianStartedPath (x 0) p) y
      (fun i ↦ Q.1 i T,Q.2) := by
  have hT : (T:ℝ) ∈ Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  apply Prod.ext
  · funext i
    change oyGiventalFiniteInsertion (n+1) x y (p.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩) i T =
      oyPathWindowStop T (oyGiventalFiniteInsertion (n+1) x y (oyBrownianStartedPath (x 0) p) i) T
    rw [oyPathWindowStop_apply_of_mem T _ hT]
    refine oyGiventalFiniteInsertion_eq_of_inputs (n+1) x _ _ _ _
      (fun _ _ _ ↦ rfl) (fun s _ ↦ ?_) T hT i
    change p s.toNNReal-p ((0:ℝ).toNNReal) =
      x 0+p s.toNNReal-(x 0+p ((0:ℝ).toNNReal))
    ring
  · rfl

private theorem oyGiventalFiniteInsertionEndpoint_stop_lower (n : ℕ) (T : ℝ≥0) (x : Fin (n+2) → ℝ)
    (y : Fin (n+1) → Path) (p : Driver) :
    oyGiventalFiniteInsertionEndpoint n T x ((fun i ↦ oyPathWindowStop T (y i)),p) =
      oyGiventalFiniteInsertionEndpoint n T x (y,p) := by
  let d := p.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
  have hT : (T:ℝ) ∈ Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  apply Prod.ext
  · funext i
    exact oyGiventalFiniteInsertion_eq_of_inputs (n+1) x _ _ d d
      (fun j _ hs ↦ oyPathWindowStop_apply_of_mem T (y j) hs) (fun _ _ ↦ rfl) T hT i
  · funext i
    exact oyPathWindowStop_apply_of_mem T (y i) hT

private theorem measurable_oyGiventalRankLink_joint {n : ℕ} :
    Measurable (fun q : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ oyGiventalRankLink q.1 q.2) := by
  apply Continuous.measurable
  unfold oyGiventalRankLink whittakerGiventalLogEnergy
  fun_prop

private abbrev InputData (n : ℕ) := (Fin (n+1) → ℝ) × (Fin (n+1) → Driver)

private def lowerFree {n : ℕ} (q : InputData n) (i : Fin (n+1)) : Driver :=
  brownianScaledTranslated (q.1 i) 1 (q.2 i)

private def lowerStarted {n : ℕ} (q : InputData n) (i : Fin (n+1)) : Path :=
  oyBrownianStartedPath (q.1 i) (q.2 i)

private theorem lintegral_mixedStep_input {n : ℕ}
    (K : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → Path)) [IsMarkovKernel K]
    (hK : OYFiniteStartStoppedFeynmanKac n K) {T : ℝ≥0} (hT : 0 < T) (x : Fin (n+2) → ℝ)
    (f : OYGiventalRows n → ℝ≥0∞) (mf : Measurable f) :
    let μ := Measure.pi (fun _ : Fin (n+2) ↦ P)
    let B (p : Fin (n+2) → Driver) := Fin.tail p
    let Q (z : Fin (n+1) → ℝ) (p : Fin (n+2) → Driver) :=
      oyGiventalStoppedInsertion T (n+1) x (oyBrownianStartedPath (x 0) (p 0)) (lowerStarted (z,B p))
    let c := (ENNReal.ofReal (oyTodaWhittakerGroundState x))⁻¹
    (∫⁻ q, f q ∂oyGiventalMixedStep n K T x) =
      c*(∫⁻ z : Fin (n+1) → ℝ, (∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
        (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree (z,B p))) *
          (ENNReal.ofReal (oyTodaWhittakerGroundState (Q z p).2) *
            f ((fun i ↦ (Q z p).1 i T),(Q z p).2))) ∂μ)) := by
  intro μ B Q c
  let A := oyGiventalFiniteInsertionEndpoint n T x
  let F (p : (Fin (n+1) → Path) × Driver) := f (A p)
  have mA : Measurable A := measurable_oyGiventalInsertionEndpoint n T x
  have mF : Measurable F := mf.comp mA
  have hStop (w : Fin (n+1) → Path) (p : Driver) :
      F ((fun i ↦ oyPathWindowStop T (w i)),p) = F (w,p) :=
    congrArg f (oyGiventalFiniteInsertionEndpoint_stop_lower n T x w p)
  rw [oyGiventalMixedStep_apply_eq_map,lintegral_map mf mA]
  change (∫⁻ q, F q ∂(((oyGiventalRankHiddenKernel n x).compProd K).snd.prod P)) = _
  rw [lintegral_oyGivental_rank_finiteInput K hK hT x F mF hStop]
  apply congrArg (fun v ↦ c*v)
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro p
  have hQ : A (lowerStarted (z,B p),p 0) = ((fun i ↦ (Q z p).1 i T),(Q z p).2) :=
    oyGiventalFiniteInsertionEndpoint_eq_stopped n T x (lowerStarted (z,B p)) (p 0)
  have hEnd : (Q z p).2 = (fun i ↦ z i+B p i T) := by
    funext i
    change z i+B p i (T:ℝ).toNNReal = _
    rw [Real.toNNReal_coe]
  change ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree (z,B p))) *
        (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+B p i T)) *
          F (lowerStarted (z,B p),p 0))) = _
  unfold F
  rw [hQ,←hEnd]

/-- The adjacent-rank mixed transition follows from the exact stopped
Feynman–Kac law of the lower path kernel. -/
theorem oyGiventalMixedStepLaw_of_stoppedFeynmanKac {n : ℕ}
    (K : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel K]
    (hK : OYFiniteStartStoppedFeynmanKac n K) : OYGiventalMixedStepLaw n K := by
  intro T hT x
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
  rw [oyGiventalUpperTransition_apply n hT]
  apply Measure.ext_of_lintegral
  intro f mf
  let c := (ENNReal.ofReal (oyTodaWhittakerGroundState x))⁻¹
  let F (q : OYGiventalRows n) := ENNReal.ofReal (oyTodaWhittakerGroundState q.2) * f q
  have mF : Measurable F :=
    (measurable_oyTodaWhittakerGroundState.comp measurable_snd).ennreal_ofReal.mul mf
  let L (q : OYGiventalRows n) := ENNReal.ofReal (oyGiventalRankLink q.1 q.2) * F q
  have mL : Measurable L := measurable_oyGiventalRankLink_joint.ennreal_ofReal.mul mF
  let G (y : Fin (n+2) → ℝ) := ∫⁻ z : Fin (n+1) → ℝ, L (y,z)
  have mG : Measurable G := mL.lintegral_prod_right'
  rw [lintegral_mixedStep_input K hK hT x f mf]
  let μ := Measure.pi (fun _ : Fin (n+2) ↦ brownianPathLaw)
  let w (p : Fin (n+2) → Driver) (i : Fin (n+2)) := brownianScaledTranslated (x i) 1 (p i)
  let Q (z : Fin (n+1) → ℝ) (p : Fin (n+2) → Driver) :=
    oyGiventalStoppedInsertion T (n+1) x (oyBrownianStartedPath (x 0) (p 0)) (lowerStarted (z,Fin.tail p))
  have h := lintegral_oyGiventalRank_weighted hT n x F mF
  change (∫⁻ z : Fin (n+1) → ℝ, (∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree (z,Fin.tail p))) *
        F ((fun i ↦ (Q z p).1 i T),(Q z p).2)) ∂μ)) = _ at h
  change c*(∫⁻ z : Fin (n+1) → ℝ, (∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (lowerFree (z,Fin.tail p))) *
        F ((fun i ↦ (Q z p).1 i T),(Q z p).2)) ∂μ)) = _
  rw [h]
  let E (p : Fin (n+2) → Driver) (i : Fin (n+2)) := w p i T
  let V (p : Fin (n+2) → Driver) := ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (w p))
  have hInt (p : Fin (n+2) → Driver) : (∫⁻ z : Fin (n+1) → ℝ, V p*L (E p,z)) = V p*G (E p) :=
    lintegral_const_mul _ (mL.comp (measurable_prodMk_left (x := E p)))
  change c*(∫⁻ p, (∫⁻ z : Fin (n+1) → ℝ, V p*L (E p,z)) ∂μ) = _
  simp_rw [hInt]
  have hH : ∀ q : ℝ, 0 ≤ oyTodaHamiltonian q := fun _ ↦ exp_nonneg _
  have hEnd := lintegral_brownianTodaWeighted_endpoint hT oyTodaHamiltonian hH x G mG
  change (∫⁻ p, V p*G (E p) ∂μ) = _ at hEnd
  rw [hEnd,Measure.lintegral_compProd mf]
  let D (y : Fin (n+2) → ℝ) := ENNReal.ofReal (brownianTodaTransitionDensity T oyTodaHamiltonian x y)
  let U (y : Fin (n+2) → ℝ) :=
    ENNReal.ofReal (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T x y)
  have mD : Measurable D :=
    ((measurable_brownianTodaTransitionDensity hT oyTodaHamiltonian).comp
      (measurable_prodMk_left (x := x))).ennreal_ofReal
  have mU : Measurable U :=
    ((measurable_oyGiventalUpperTransitionDensity n hT).comp
      (measurable_prodMk_left (x := x))).ennreal_ofReal
  have mK : Measurable (fun y : Fin (n+2) → ℝ ↦ ∫⁻ z, f (y,z) ∂oyGiventalRankHiddenKernel n y) :=
    mf.lintegral_kernel_prod_right'
  change c*(∫⁻ y, D y*G y) =
    ∫⁻ y, (∫⁻ z, f (y,z) ∂oyGiventalRankHiddenKernel n y) ∂volume.withDensity U
  rw [lintegral_withDensity_eq_lintegral_mul _ mU mK]
  have mDG : Measurable (fun y : Fin (n+2) → ℝ ↦ D y*G y) := mD.mul mG
  rw [←lintegral_const_mul _ mDG]
  apply lintegral_congr
  intro y
  let Ψ := ENNReal.ofReal (oyTodaWhittakerGroundState y)
  have hΨ : Ψ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (oyTodaWhittakerGroundState_pos _))
  have hΨ' : Ψ ≠ ⊤ := ENNReal.ofReal_ne_top
  let W (z : Fin (n+1) → ℝ) :=
    ENNReal.ofReal (oyGiventalRankLink y z * oyTodaWhittakerGroundState z / oyTodaWhittakerGroundState y)
  have mW : Measurable W :=
    (((measurable_oyGiventalRankLink_joint.comp (measurable_const.prodMk measurable_id)).mul
      measurable_oyTodaWhittakerGroundState).div_const _).ennreal_ofReal
  have hW (z : Fin (n+1) → ℝ) : W z * f (y,z) = Ψ⁻¹ * L (y,z) := by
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
    U y*(∫⁻ z, f (y,z) ∂oyGiventalRankHiddenKernel n y)
  have mFy : Measurable (fun z : Fin (n+1) → ℝ ↦ f (y,z)) := mf.comp measurable_prodMk_left
  rw [oyGiventalRankHiddenKernel_apply,lintegral_withDensity_eq_lintegral_mul _ mW mFy]
  change c*(D y*G y) = U y*(∫⁻ z : Fin (n+1) → ℝ, W z*f (y,z))
  simp_rw [hW]
  have mLy : Measurable (fun z : Fin (n+1) → ℝ ↦ L (y,z)) := mL.comp measurable_prodMk_left
  rw [lintegral_const_mul _ mLy,hU]
  change c*(D y*G y) = (Ψ*c)*D y*(Ψ⁻¹*G y)
  calc
    _ = (Ψ*Ψ⁻¹)*(c*(D y*G y)) := by rw [ENNReal.mul_inv_cancel hΨ hΨ',one_mul]
    _ = _ := by ac_rfl

end HalfSpaceKPZ.Polymer
