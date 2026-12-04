module

public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Brownian motion and Brownian bridge coordinates

The canonical Brownian cylinder law constructs the pre-Brownian process. Bridge lemmas
are stated on any realization of that process, with continuity inherited when the
realization has continuous paths.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ

/-- The canonical probability measure on the product space of Brownian coordinates. -/
noncomputable def preBrownianLaw : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure preBrownianLaw :=
  isProbabilityMeasure_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily

/-- Under the canonical cylinder measure, evaluation has Brownian finite-dimensional laws. -/
theorem isPreBrownianReal_eval :
    IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) preBrownianLaw where
  hasLaw s := by
    refine ⟨s.measurable_restrict.aemeasurable, ?_⟩
    exact isProjectiveLimit_projectiveLimit
      BrownianReal.isProjectiveMeasureFamily_projectiveFamily s

/-- Law of a pair of independent Brownian coordinate processes. -/
noncomputable def twoSidedPreBrownianLaw : Measure ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) :=
  preBrownianLaw.prod preBrownianLaw

/-- The two-sided coordinate process obtained by joining independent Brownian halves at zero. -/
@[expose] noncomputable def twoSidedPreBrownian (t : ℝ) (ω : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) : ℝ :=
  if 0 ≤ t then ω.1 t.toNNReal else ω.2 (-t).toNNReal

theorem isPreBrownianReal_twoSided_fst :
    IsPreBrownianReal (fun t (ω : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) ↦ ω.1 t) twoSidedPreBrownianLaw where
  hasLaw s := (isPreBrownianReal_eval.hasLaw s).comp
    (measurePreserving_fst (μ := preBrownianLaw) (ν := preBrownianLaw)).hasLaw

theorem isPreBrownianReal_twoSided_snd :
    IsPreBrownianReal (fun t (ω : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) ↦ ω.2 t) twoSidedPreBrownianLaw where
  hasLaw s := (isPreBrownianReal_eval.hasLaw s).comp
    (measurePreserving_snd (μ := preBrownianLaw) (ν := preBrownianLaw)).hasLaw

/-- The two Brownian coordinate families used for the two-sided process are independent. -/
theorem indepFun_twoSided_halves :
    IndepFun Prod.fst Prod.snd twoSidedPreBrownianLaw :=
  indepFun_prod measurable_id measurable_id

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The centered bridge obtained by removing the Brownian endpoint component. -/
@[expose] noncomputable def centeredBridge (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  B s ω - (s : ℝ) / (T : ℝ) * B T ω

/-- The bridge from `x` to `y` over time `T`, restricted to times between zero and `T`
when used as a bridge. -/
@[expose] noncomputable def bridge (T : ℝ≥0) (x y : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  centeredBridge T B s ω + (x + (s : ℝ) / (T : ℝ) * (y - x))

theorem bridge_zero_ae_eq (hB : IsPreBrownianReal B P) (T : ℝ≥0) (x y : ℝ) :
    bridge T x y B 0 =ᵐ[P] fun _ ↦ x := by
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
  simp only [bridge, centeredBridge, h0, NNReal.coe_zero, zero_div, zero_mul, sub_zero, add_zero,
    zero_add]

omit [MeasurableSpace Ω] in
theorem bridge_at_duration {T : ℝ≥0} (hT : T ≠ 0) (x y : ℝ) (ω : Ω) :
    bridge T x y B T ω = y := by
  have h : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  simp only [bridge, centeredBridge, div_self h, one_mul, sub_self, zero_add]
  ring

theorem ae_continuous_bridge (hB : IsBrownianReal B P) (T : ℝ≥0) (x y : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun s ↦ bridge T x y B s ω) := by
  filter_upwards [hB.cont] with ω hω
  unfold bridge centeredBridge
  fun_prop

theorem integral_centeredBridge (hB : IsPreBrownianReal B P) (T s : ℝ≥0) :
    ∫ ω, centeredBridge T B s ω ∂P = 0 := by
  simp only [centeredBridge]
  rw [integral_sub (hB.integrable_eval s) ((hB.integrable_eval T).const_mul _),
    integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero]

theorem covariance_centeredBridge (hB : IsPreBrownianReal B P) {T : ℝ≥0} (hT : T ≠ 0)
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    cov[centeredBridge T B s, centeredBridge T B t; P] =
      (↑(min s t) : ℝ) - (s : ℝ) * (t : ℝ) / (T : ℝ) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h₂ (r : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hsT : (s : ℝ) ≤ (T : ℝ) := hs
  have htT : (t : ℝ) ≤ (T : ℝ) := ht
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  change cov[fun ω ↦ B s ω - (s : ℝ) / (T : ℝ) * B T ω,
    fun ω ↦ B t ω - (t : ℝ) / (T : ℝ) * B T ω; P] = _
  rw [covariance_fun_sub_fun_sub (h₂ s) ((h₂ T).const_mul _)
    (h₂ t) ((h₂ T).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval,
    min_eq_left hsT, min_eq_right htT, min_self, NNReal.coe_min]
  field_simp
  ring

private theorem isGaussianProcess_bridgeAndEndpoint (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IsGaussianProcess
      (Sum.elim (fun s : Set.Iic T ↦ centeredBridge T B s.val) (fun _ : Unit ↦ B T)) P := by
  classical
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro i
  cases i with
  | inl s =>
    refine ⟨{s.val, T},
      { toFun := fun f ↦ f ⟨s.val, by simp⟩ - (s.val : ℝ) / (T : ℝ) * f ⟨T, by simp⟩
        map_add' := fun x y ↦ by simp [mul_add]; ring
        map_smul' := fun c x ↦ by simp; ring }, ?_⟩
    intro ω
    rfl
  | inr u =>
    refine ⟨{T},
      { toFun := fun f ↦ f ⟨T, by simp⟩
        map_add' := by simp
        map_smul' := by simp }, ?_⟩
    intro ω
    rfl

/-- The centered Brownian bridge, jointly over its whole time interval, is independent of
the Brownian endpoint that was removed. -/
theorem indepFun_centeredBridge_endpoint (hB : IsPreBrownianReal B P) {T : ℝ≥0} (hT : T ≠ 0) :
    IndepFun (fun ω (s : Set.Iic T) ↦ centeredBridge T B s.val ω) (B T) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmeas r := (hB.isGaussianProcess.hasGaussianLaw_eval r).aemeasurable
  have h₂ r := (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  have hi := (isGaussianProcess_bridgeAndEndpoint hB T).indepFun_of_covariance_eq_zero
    (fun s ↦ (hmeas s.val).sub ((hmeas T).const_mul _)) (fun _ ↦ hmeas T) (by
      intro s _
      have hsT : min (s.val : ℝ≥0) T = s.val :=
        min_eq_left (show (s.val : ℝ≥0) ≤ T from s.property)
      change cov[fun ω ↦ B s.val ω - (s.val : ℝ) / (T : ℝ) * B T ω, B T; P] = 0
      rw [covariance_fun_sub_left (h₂ s.val) ((h₂ T).const_mul _) (h₂ T),
        covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval, hsT, min_self]
      field_simp
      ring)
  exact hi.comp measurable_id (measurable_pi_apply ())

end HalfSpaceKPZ
