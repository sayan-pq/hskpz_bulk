module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankUpperFeynmanKac
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankMixedStep
public import HalfSpaceKPZ.Polymer.OConnellYorRankThreeFiniteTodaLaw
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeProduct

/-! # Canonical finite-start Toda path kernels at all widths from two onward -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

theorem OYFiniteStartStoppedFeynmanKac.clampFuture {n : ℕ}
    {K : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))}
    (hK : OYFiniteStartStoppedFeynmanKac n K) :
    OYFiniteStartStoppedFeynmanKac n (K.map oyGiventalClampFuture) := by
  intro T hT z f mf
  have mk := measurable_oyGiventalClampFuture n
  have m : Measurable (fun w : Fin (n+1) → C(ℝ,ℝ) ↦ f (fun i ↦ oyPathWindowStop T (w i))) :=
    mf.comp (Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp (measurable_pi_apply i))
  rw [Kernel.map_apply _ mk,lintegral_map m mk]
  have h (w : Fin (n+1) → C(ℝ,ℝ)) :
      (fun i ↦ oyPathWindowStop T (oyGiventalClampFuture w i)) =
        fun i ↦ oyPathWindowStop T (w i) := by
    funext i
    apply oyPathWindowStop_eq
    exact fun _ hs ↦ oyGiventalClampFuture_of_nonneg w i hs.1
  simp_rw [h]
  exact hK T hT z f mf

private abbrev Driver := C(ℝ≥0,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

/-- The two-line kernel exposes the equivalent generic stopped Feynman–Kac law. -/
theorem oyRankTwoFinitePathKernel_stoppedFeynmanKac :
    OYFiniteStartStoppedFeynmanKac 1 oyRankTwoFinitePathKernel := by
  intro T hT z f mf
  let U (p : Fin 2 → Driver) (i : Fin 2) := brownianScaledTranslated (z i) 1 (p i)
  let F (p : Fin 2 → Driver) :=
    ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (U p)) *
      (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ z i+p i T)) *
        f (fun i ↦ oyPathWindowStop T (oyBrownianStartedPath (z i) (p i))))
  have mU : Measurable U := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    change Measurable (fun p : Fin 2 → Driver ↦ z i+1*p i t)
    exact (((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).const_mul 1).const_add _
  have mE : Measurable (fun p : Fin 2 → Driver ↦ (fun i ↦ z i+p i T)) :=
    Measurable.of_eval fun i ↦
      ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add _
  have mF : Measurable F :=
    ((measurable_brownianTodaRealWeight T oyTodaHamiltonian).comp mU).ennreal_ofReal.mul
      ((measurable_oyTodaWhittakerGroundState.comp mE).ennreal_ofReal.mul
        (mf.comp (Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp
          ((measurable_oyBrownianStartedPath _).comp (measurable_pi_apply i)))))
  change (∫⁻ w, f (fun i ↦ oyPathWindowStop T (w i)) ∂oyRankTwoFinitePathKernel z) =
    (ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹*(∫⁻ p, F p ∂Measure.pi (fun _ : Fin 2 ↦ P))
  rw [lintegral_finTwo_constant P F mF,lintegral_oyRankTwoFinitePathKernel_feynmanKac hT z f mf]
  apply congrArg (fun v ↦ (ENNReal.ofReal (oyTodaWhittakerGroundState z))⁻¹*v)
  apply lintegral_congr
  intro q
  have hE : (fun i : Fin 2 ↦ z i+(![q.1,q.2] : Fin 2 → Driver) i T) = ![z 0+q.1 T,z 1+q.2 T] := by
    funext i
    fin_cases i <;> rfl
  have hR : (fun i : Fin 2 ↦ oyPathWindowStop T (oyBrownianStartedPath (z i) (![q.1,q.2] i))) =
      fun i ↦ oyPathWindowStop T (oyRankTwoFreeRows z q i) := by
    funext i
    fin_cases i <;> rfl
  have hA : (fun i ↦ oyBrownianStartedPath 0 (U ![q.1,q.2] i)) = oyRankTwoFreeRows z q := by
    funext i
    ext s
    fin_cases i
    · change 0+(z 0+1*q.1 s.toNNReal) = z 0+q.1 s.toNNReal
      rw [zero_add,one_mul]
    · change 0+(z 1+1*q.2 s.toNNReal) = z 1+q.2 s.toNNReal
      rw [zero_add,one_mul]
  have hW : brownianTodaRealWeight T oyTodaHamiltonian (U ![q.1,q.2]) =
      exp (-(∫ s in (0:ℝ)..(T:ℝ), exp ((z 1+q.2 s.toNNReal)-(z 0+q.1 s.toNNReal)))) := by
    rw [brownianTodaRealWeight_eq_exp_pathEnergy,hA]
    unfold oyGiventalTodaPathEnergy
    have h := Fin.sum_univ_one (fun i : Fin 1 ↦ oyGiventalPairAction T
      (oyRankTwoFreeRows z q i.castSucc) (oyRankTwoFreeRows z q i.succ))
    rw [h]
    rfl
  unfold F
  rw [hE,hR,hW]
  exact mul_assoc _ _ _

/-- A width is obtained by adding independent Brownian drivers to the
checked two-line kernel, holding the past at the initial row. -/
@[expose] def oyFiniteRankedTodaKernel : (n : ℕ) →
    Kernel (Fin (n+2) → ℝ) (Fin (n+2) → C(ℝ,ℝ))
  | 0 => oyRankTwoFinitePathKernel
  | n+1 => (oyGiventalFiniteUpperKernel (n+1) (oyFiniteRankedTodaKernel n)).map oyGiventalClampFuture

instance isMarkovKernel_oyFiniteRankedTodaKernel (n : ℕ) :
    IsMarkovKernel (oyFiniteRankedTodaKernel n) := by
  induction n with
  | zero => exact isMarkovKernel_oyRankTwoFinitePathKernel
  | succ n ih =>
    let _ := ih
    let _ := isMarkovKernel_oyGiventalFiniteUpperKernel (n+1) (oyFiniteRankedTodaKernel n)
    exact Kernel.IsMarkovKernel.map _ (measurable_oyGiventalClampFuture (n+2))

theorem map_oyFiniteRankedTodaKernel_clampFuture (n : ℕ) :
    (oyFiniteRankedTodaKernel n).map oyGiventalClampFuture = oyFiniteRankedTodaKernel n := by
  cases n with
  | zero => exact map_oyRankTwoFinitePathKernel_clampFuture
  | succ n =>
    let F := oyGiventalClampFuture (n := n+2)
    have hF : F ∘ F = F := by
      funext p i
      ext t
      change p i (max 0 (max 0 t)) = p i (max 0 t)
      rw [max_eq_right (le_max_left _ _)]
    unfold oyFiniteRankedTodaKernel
    rw [←Kernel.map_comp_right _ (measurable_oyGiventalClampFuture (n+2))
      (measurable_oyGiventalClampFuture (n+2))]
    change (_ : Kernel (Fin (n+1+2) → ℝ) (Fin (n+1+2) → C(ℝ,ℝ))).map (F ∘ F) = _
    rw [hF]

theorem oyFiniteRankedTodaKernel_stoppedFeynmanKac (n : ℕ) :
    OYFiniteStartStoppedFeynmanKac (n+1) (oyFiniteRankedTodaKernel n) := by
  induction n with
  | zero => exact oyRankTwoFinitePathKernel_stoppedFeynmanKac
  | succ n ih => exact (oyGiventalFiniteUpperKernel_stoppedFeynmanKac _ ih).clampFuture

theorem oyFiniteRankedTodaKernel_mixedStepLaw (n : ℕ) :
    OYGiventalMixedStepLaw (n+1) (oyFiniteRankedTodaKernel n) :=
  oyGiventalMixedStepLaw_of_stoppedFeynmanKac _ (oyFiniteRankedTodaKernel_stoppedFeynmanKac n)

theorem oyFiniteRankedTodaKernel_finiteStartTodaLaw (n : ℕ) :
    OYFiniteStartTodaLaw (n+1) (oyFiniteRankedTodaKernel n) := by
  induction n with
  | zero => exact oyRankTwoFiniteStartTodaLaw
  | succ n ih => exact (oyFiniteStartTodaLaw_succ_of_mixedStep ih
      (map_oyFiniteRankedTodaKernel_clampFuture n) (oyFiniteRankedTodaKernel_mixedStepLaw n)).clampFuture

end HalfSpaceKPZ.Polymer
