module

public import HalfSpaceKPZ.Polymer.AvoidingPhaseFromCrossover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Killed-kernel approximation on moving time slabs -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- For equal moving endpoints at many bridge fluctuation scales above zero,
the centered full and killed log kernels differ by (o_P(1)) after division
by any diverging inverse temperature. The noise may be reindexed by a
different measure-preserving transformation on each slab. -/
theorem tendstoInMeasure_log_dirichlet_sub_full_of_crossoverLaw
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (x s t β : ℕ → ℝ)
    (hx : ∀ N, 0 < x N) (hst : ∀ N, s N < t N)
    (hT : Tendsto (fun N ↦ t N - s N) atTop atTop)
    (hβ : Tendsto β atTop atTop)
    (hRatio : Tendsto (fun N ↦ x N / (t N - s N)^(2/3:ℝ)) atTop atTop)
    (η : ℕ → (NoiseTests → ℝ) → (NoiseTests → ℝ))
    (hη : ∀ N, MeasurePreserving (η N) whiteNoiseLaw whiteNoiseLaw) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦
      (log (D.kernel ⟨((x N,s N),(x N,t N)),(hx N).le,(hx N).le,hst N⟩ (η N ω)) -
        log (F.kernel ⟨((x N,s N),(x N,t N)),mem_univ _,mem_univ _,hst N⟩ (η N ω))) / β N)
      atTop (fun _ ↦ 0) := by
  let a (N : ℕ) : SpaceTime := (x N,s N)
  let b (N : ℕ) : SpaceTime := (x N,t N)
  choose P hMarkov hP hS using fun N ↦ exists_quenchedContinuousBridge F mF (a N) (b N) (hst N)
  let _ (N : ℕ) := hMarkov N
  have hTight := isTightMeasureSet_bridgeSupDisplacement_of_crossoverLaw F mF hLaw x s t hst hT
    P hP hS
  let p (N : ℕ) (ω : NoiseTests → ℝ) := (P N ω (bridgeStrictlyPositive (a N) (b N))).toReal
  have hConf : TendstoInMeasure whiteNoiseLaw p atTop (fun _ ↦ 1) :=
    tendstoInMeasure_bridge_positive_of_sup_tight a b hst P x (fun N ↦ (t N-s N)^(2/3:ℝ))
      (fun N ↦ rpow_pos_of_pos (sub_pos.mpr (hst N)) _) hRatio hTight
  have mp N : Measurable (p N) := ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe (measurableSet_bridgeStrictlyPositive _ _ (hst N))).comp (P N).measurable)
  have hConf' : TendstoInMeasure whiteNoiseLaw (fun N ↦ p N ∘ η N) atTop (fun _ ↦ 1) := by
    intro ε hε
    convert hConf ε hε using 1
    funext N
    exact (hη N).measure_preimage (measurableSet_le measurable_const
      ((mp N).edist measurable_const)).nullMeasurableSet
  have hpLaw := hConf'.tendstoInDistribution_of_aemeasurable
    (fun N ↦ ((mp N).comp (hη N).measurable).aemeasurable) aemeasurable_const
  have hlog := tendstoInDistribution_comp_of_ae_continuousAt hpLaw measurable_log
    (Eventually.of_forall fun _ ↦ continuousAt_log (by norm_num : (1:ℝ) ≠ 0))
  have hsmall : TendstoInMeasure whiteNoiseLaw (fun N ω ↦ log (p N (η N ω))/β N) atTop
      (fun _ ↦ (0:ℝ)) := by
    apply tendstoInMeasure_of_tendstoInDistribution_real_const (ν := whiteNoiseLaw)
    simpa only [Function.comp_apply, div_eq_mul_inv, one_mul, mul_zero, add_zero] using
      tendstoInDistribution_affine_deterministic hlog (hβ.const_div_atTop 1)
        (tendsto_const_nhds (x := (0:ℝ)))
  apply TendstoInMeasure.congr_left ?_ hsmall
  intro N
  filter_upwards [(hη N).quasiMeasurePreserving.ae
    (ae_log_dirichlet_eq_full_add_log_avoid D F mD mF (a N) (b N) (hx N) (hx N)
      (hst N) (P N) (hP N) (hS N))] with ω hw
  rw [hw, add_sub_cancel_left]

end HalfSpaceKPZ.Polymer
