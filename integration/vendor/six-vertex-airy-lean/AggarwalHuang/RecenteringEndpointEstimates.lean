import AggarwalHuang.AnchoredGapLaw
import AggarwalHuang.GapReduction
import AggarwalHuang.RecenteringBridgeLimit

/-!
# Airy gaps determine the recentered endpoint laws

The first two estimates of (20.6) use only the fixed-time gap equality
and the Airy rigidity estimates for a finite collection of ranks.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def referenceProfileEvent (m : ℕ) (t : ℝ) (tol : ℕ → ℝ) : Set Ensemble :=
  {L | ∀ i : Fin (m + 1), |L i t - airyReferenceHeight i t| ≤ tol i}

theorem measurableSet_referenceProfileEvent (m : ℕ) (t : ℝ) (tol : ℕ → ℝ) :
    MeasurableSet (referenceProfileEvent m t tol) := by
  simp only [referenceProfileEvent, Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    ((measurable_eval i t).sub_const _).abs measurable_const

def recenteredEndpointEvent (m : ℕ) (T t : ℝ) (tol : ℕ → ℝ) : Set Ensemble :=
  boundaryRecenter m T ⁻¹' referenceProfileEvent m t tol

theorem measurableSet_recenteredEndpointEvent (m : ℕ) (T t : ℝ) (tol : ℕ → ℝ) :
    MeasurableSet (recenteredEndpointEvent m T t tol) :=
  measurable_boundaryRecenter m T (measurableSet_referenceProfileEvent m t tol)

private theorem measurable_anchoredProfile (a t : ℝ) (m : ℕ) :
    Measurable (anchoredProfile a t m) := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_eval i t).sub (measurable_eval m t)).const_mul a

/-- The endpoint-profile estimate after pinning the bottom curve. -/
theorem measure_recenteredEndpointEvent_ge_of_gapLaw_eq
    {μ S : Measure Ensemble} {m : ℕ} {T t : ℝ} (hT : 0 < T) (ht : t = -T ∨ t = T)
    (hGap : gapObservationLaw μ 1 t m = gapObservationLaw S 1 t m)
    {tol eps : ℕ → ℝ} (hTol : ∀ i ≤ m, eps i + eps m ≤ tol i) :
    S (referenceProfileEvent m t eps) ≤ μ (recenteredEndpointEvent m T t tol) := by
  let R : Set (Fin (m + 1) → ℝ) := {z | ∀ i, |z i - (airyReferenceHeight i t -
    airyReferenceHeight m t)| ≤ tol i}
  have hR : MeasurableSet R := by
    change MeasurableSet {z : Fin (m + 1) → ℝ | ∀ i, |z i - (airyReferenceHeight i t -
      airyReferenceHeight m t)| ≤ tol i}
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((measurable_pi_apply i).sub_const _).abs measurable_const
  have hPre : anchoredProfile 1 t m ⁻¹' R = recenteredEndpointEvent m T t tol := by
    ext L
    simp only [recenteredEndpointEvent, referenceProfileEvent, R, anchoredProfile,
      mem_preimage, mem_setOf_eq, one_mul]
    simp_rw [boundaryRecenter_endpoint_error m _ hT L t ht]
  have hMap := congrArg (fun Q : Measure (Fin (m + 1) → ℝ) => Q R)
    (map_anchoredProfile_eq_of_gapObservationLaw_eq hGap)
  simp only [Measure.map_apply (measurable_anchoredProfile 1 t m) hR] at hMap
  rw [← hPre, hMap]
  apply measure_mono
  intro L hL
  intro i
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  have hm := hL (Fin.last m)
  have hEq : (L i t - L m t) - (airyReferenceHeight i t - airyReferenceHeight m t) =
      (L i t - airyReferenceHeight i t) - (L m t - airyReferenceHeight m t) := by ring
  change |1 * (L i t - L m t) - (airyReferenceHeight i t - airyReferenceHeight m t)| ≤ tol i
  rw [one_mul, hEq]
  exact (abs_sub _ _).trans ((add_le_add (hL i) hm).trans (hTol i hi))

def prop20AiryEndpointTolerance (n i : ℕ) : ℝ :=
  (Real.log ((n : ℝ) + 1)) ^ 2 * ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))

theorem eventually_prop20AiryEndpointTolerance_le :
    ∀ᶠ n in atTop, ∀ i ≤ prop20Bottom n,
      prop20AiryEndpointTolerance n i + prop20AiryEndpointTolerance n (prop20Bottom n) ≤
        prop20EndpointTolerance n i := by
  have hLog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [hLog.eventually_ge_atTop 4] with n hn i hi
  let l := Real.log ((n : ℝ) + 1)
  have hl : 0 ≤ l := by dsimp [l]; linarith
  have hs : 2 ≤ Real.sqrt l := (Real.le_sqrt (by norm_num) hl).2 (by dsimp [l]; linarith)
  have hL : 2 * l ^ (2 : ℕ) ≤ l ^ (5 / 2 : ℝ) := by
    calc
      2 * l ^ (2 : ℕ) ≤ Real.sqrt l * l ^ (2 : ℕ) := by nlinarith only [hs, sq_nonneg l]
      _ = l ^ (5 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add_of_nonneg hl]
        · norm_num
        · norm_num
        · norm_num
  have hPow : ((prop20Bottom n : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤
      ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hi 1) (by norm_num)
  change l ^ 2 * ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ)) +
      l ^ 2 * ((prop20Bottom n : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤
    l ^ (5 / 2 : ℝ) * ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hPow (sq_nonneg l)) _)
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by positivity) _)

/-- The same-time unit-diffusion gap law of the parabolic Airy ensemble. -/
def HasScaledAiryGapMarginals (μ S : Measure Ensemble) : Prop :=
  ∀ (t : ℝ) (k : ℕ), gapObservationLaw μ 1 t k = gapObservationLaw S 1 t k

theorem hasScaledAiryGapMarginals_of_airyGapMarginals
    {μ : Measure Ensemble} {A : ProbabilityMeasure Ensemble}
    (hGap : HasAiryGapMarginals μ A)
    (hStationary : ∀ (t : ℝ) (k : ℕ),
      gapObservationLaw (A : Measure Ensemble) 1 t k = airyGapLaw A k) :
    HasScaledAiryGapMarginals μ ((A : Measure Ensemble).map scaledParabolicAiry) := by
  intro t k
  let G (z : Fin k → ℝ) (i : Fin k) := (Real.sqrt 2)⁻¹ * z i
  have hG : Measurable G := Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _
  have hμ : G ∘ gapObservation (Real.sqrt 2) t k = gapObservation 1 t k := by
    funext L i
    simp only [G, Function.comp_apply, gapObservation, one_mul, ← mul_assoc]
    rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  have hA : gapObservation 1 t k ∘ scaledParabolicAiry = G ∘ gapObservation 1 t k := by
    funext L i
    simp only [Function.comp_apply, G, gapObservation, one_mul, adjacentGap, scaledParabolicAiry,
      affineParabolicAiry, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.sub_apply, ContinuousMap.id_apply, ContinuousMap.const_apply]
    ring
  have hμMap : gapObservationLaw μ 1 t k = (gapObservationLaw μ (Real.sqrt 2) t k).map G := by
    unfold gapObservationLaw
    rw [Measure.map_map hG (measurable_gapObservation (Real.sqrt 2) t k), hμ]
  have hAMap : gapObservationLaw ((A : Measure Ensemble).map scaledParabolicAiry) 1 t k =
      (gapObservationLaw (A : Measure Ensemble) 1 t k).map G := by
    unfold gapObservationLaw
    rw [Measure.map_map (measurable_gapObservation 1 t k) measurable_scaledParabolicAiry,
      hA, Measure.map_map hG (measurable_gapObservation 1 t k)]
  rw [hμMap, hAMap, hGap, hStationary]

/-- The Airy rigidity input for the full sampled endpoint profiles. -/
def HasProp20AiryEndpointControl (S : Measure Ensemble) : Prop :=
  ∀ sign : Bool,
    Tendsto (fun n => S (referenceProfileEvent (prop20Bottom n)
      (if sign then prop20Radius n else -prop20Radius n)
      (prop20AiryEndpointTolerance n))) atTop (𝓝 1)

theorem tendsto_prop20RecenteredEndpoint_probability
    {μ S : Measure Ensemble} [IsProbabilityMeasure μ]
    (hGap : HasScaledAiryGapMarginals μ S) (hRig : HasProp20AiryEndpointControl S) (sign : Bool) :
    Tendsto (fun n => μ (recenteredEndpointEvent (prop20Bottom n) (prop20Radius n)
      (if sign then prop20Radius n else -prop20Radius n) (prop20EndpointTolerance n)))
      atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hRig sign) tendsto_const_nhds
  · filter_upwards [eventually_prop20AiryEndpointTolerance_le] with n hTol
    have hTime : (if sign then prop20Radius n else -prop20Radius n) = -prop20Radius n ∨
        (if sign then prop20Radius n else -prop20Radius n) = prop20Radius n := by
      cases sign <;> simp
    exact measure_recenteredEndpointEvent_ge_of_gapLaw_eq (pos_prop20Radius n) hTime
      (hGap _ _) hTol
  · exact Eventually.of_forall fun _ => prob_le_one

end

end AggarwalHuang
