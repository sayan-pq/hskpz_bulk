module

public import HalfSpaceKPZ.Polymer.RobinBoundaryReplacement
public import HalfSpaceKPZ.Polymer.BoundaryMomentLimits
public import HalfSpaceKPZ.Polymer.LogGammaEnvironment
import Mathlib.Tactic.FieldSimp

/-! # The Robin variance bounds for the coupled log-gamma environment -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem meanOne_inverseGamma_moments {a : ℝ} (ha : 2 < a) :
    Integrable (fun w : ℝ ↦ (a - 1) * w) (inverseGammaMeasure a) ∧
    Integrable (fun w : ℝ ↦ ((a - 1) * w) ^ 2) (inverseGammaMeasure a) ∧
    (∫ w : ℝ, (a - 1) * w ∂inverseGammaMeasure a) = 1 ∧
    (∫ w : ℝ, ((a - 1) * w) ^ 2 ∂inverseGammaMeasure a) = 1 + 1 / (a - 2) := by
  have ha₀ : 0 < a := by linarith
  have h1 : 0 < a - 1 := by linarith
  have h2 : 0 < a - 2 := sub_pos.mpr ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := integrable_inverseGamma_natPow (n := 1) ha₀ (by norm_num; linarith)
    simpa only [pow_one] using h.const_mul (a - 1)
  · simp only [mul_pow]
    exact (integrable_inverseGamma_natPow (n := 2) ha₀ (by simpa using ha)).const_mul _
  · rw [integral_const_mul, integral_inverseGamma_id (by linarith)]
    field_simp [h1.ne']
  · simp only [mul_pow, integral_const_mul]
    rw [integral_inverseGamma_sq ha]
    field_simp [h1.ne', h2.ne']
    ring

/-- The shape of the weight used by a reflected walk at the given site. -/
@[expose] noncomputable def robinSiteShape (N α : ℝ) (v : Site) : ℝ :=
  if position v = 0 then latticeTheta N + α else 2 * latticeTheta N

private def robinWeightCoordinate (v : Site) : Site ⊕ ℤ :=
  if position v = 0 then Sum.inr v.1 else Sum.inl v

private theorem robinWeightCoordinate_injective : Function.Injective robinWeightCoordinate := by
  intro u v h
  unfold robinWeightCoordinate at h
  by_cases hu : position u = 0 <;> by_cases hv : position v = 0 <;> simp [hu, hv] at h
  · apply Prod.ext h
    unfold position at hu hv
    omega
  · exact h

/-- The unrescaled weight read by the reflected walk at a lattice site. -/
@[expose] noncomputable def robinRawWeight (N α : ℝ) (v : Site) (ω : Environment) : ℝ :=
  if position v = 0 then boundaryWeight (latticeTheta N) α ω v.1 else bulkWeight ω v

/-- The mean-one variable uses the same bulk coordinates and diagonal uniforms as the
log-gamma model. The deterministic Robin drift is inserted separately. -/
@[expose] noncomputable def robinMeanOneWeight (N α : ℝ) (v : Site) (ω : Environment) : ℝ :=
  (robinSiteShape N α v - 1) * robinRawWeight N α v ω

/-- The actual walk weight (2.12), before removing its mean at the wall. -/
@[expose] noncomputable def robinLogGammaWalkWeight (N α : ℝ) (v : Site) (ω : Environment) : ℝ :=
  (if position v = 0 then sqrt N else 2 * sqrt N) * robinRawWeight N α v ω

theorem measurable_robinRawWeight (N α : ℝ) (v : Site) : Measurable (robinRawWeight N α v) := by
  unfold robinRawWeight
  by_cases hv : position v = 0
  · simpa only [ite_eq_left hv] using
      measurable_environment_boundaryWeight (latticeTheta N) α v.1
  · simpa only [ite_eq_right hv] using measurable_environment_bulkWeight v

theorem measurable_robinMeanOneWeight (N α : ℝ) (v : Site) : Measurable (robinMeanOneWeight N α v) :=
  (measurable_robinRawWeight N α v).const_mul _

/-- The actual bulk and diagonal site weights are independent before rescaling. -/
theorem iIndepFun_robinRawWeight {N : ℝ} (hθ : 0 < latticeTheta N) (α : ℝ) :
    iIndepFun (robinRawWeight N α) (environmentLaw (latticeTheta N)) := by
  have h := (iIndepFun_environment_weights hθ α).precomp robinWeightCoordinate_injective
  have heq (v : Site) (ω : Environment) :
      (match robinWeightCoordinate v with
        | .inl p => bulkWeight ω p
        | .inr j => boundaryWeight (latticeTheta N) α ω j) = robinRawWeight N α v ω := by
    by_cases hv : position v = 0 <;> simp [robinWeightCoordinate, robinRawWeight, hv]
  change iIndepFun (fun v ω ↦ match robinWeightCoordinate v with
    | .inl p => bulkWeight ω p
    | .inr j => boundaryWeight (latticeTheta N) α ω j) (environmentLaw (latticeTheta N)) at h
  simpa only [heq] using h

theorem iIndepFun_robinMeanOneWeight {N : ℝ} (hθ : 0 < latticeTheta N) (α : ℝ) :
    iIndepFun (robinMeanOneWeight N α) (environmentLaw (latticeTheta N)) :=
  (iIndepFun_robinRawWeight hθ α).comp
    (fun v (w : ℝ) ↦ (robinSiteShape N α v - 1) * w) (fun _ ↦ measurable_id.const_mul _)

theorem map_robinRawWeight {N α : ℝ} (hθ : 0 < latticeTheta N)
    (hα : 0 < latticeTheta N + α) (v : Site) :
    (environmentLaw (latticeTheta N)).map (robinRawWeight N α v) = inverseGammaMeasure (robinSiteShape N α v) := by
  unfold robinRawWeight
  by_cases hv : position v = 0
  · simpa only [robinSiteShape, ite_eq_left hv] using
      map_environment_boundaryWeight hθ hα v.1
  · simpa only [robinSiteShape, ite_eq_right hv] using map_environment_bulkWeight hθ v

theorem robinMeanOneWeight_moments {N α : ℝ} (hθ : 0 < latticeTheta N)
    (hα : 0 < latticeTheta N + α) (v : Site) (ha : 2 < robinSiteShape N α v) :
    let μ := environmentLaw (latticeTheta N)
    let X := robinMeanOneWeight N α v
    Integrable X μ ∧ Integrable (fun ω ↦ X ω ^ 2) μ ∧
      (∫ ω, X ω ∂μ) = 1 ∧ (∫ ω, X ω ^ 2 ∂μ) = 1 + 1 / (robinSiteShape N α v - 2) := by
  intro μ X
  let P (w : ℝ) := (robinSiteShape N α v - 1) * w
  let f := robinRawWeight N α v
  have hf : Measurable f := measurable_robinRawWeight N α v
  have hP : Measurable P := measurable_id.const_mul _
  have hmap : μ.map f = inverseGammaMeasure (robinSiteShape N α v) := map_robinRawWeight hθ hα v
  obtain ⟨hi₁, hi₂, hm₁, hm₂⟩ := meanOne_inverseGamma_moments ha
  rw [← hmap] at hi₁ hi₂ hm₁ hm₂
  refine ⟨(integrable_map_measure hP.aestronglyMeasurable hf.aemeasurable).mp hi₁,
    (integrable_map_measure (hP.pow_const 2).aestronglyMeasurable hf.aemeasurable).mp hi₂, ?_, ?_⟩
  · rw [integral_map hf.aemeasurable hP.aestronglyMeasurable] at hm₁
    exact hm₁
  · rw [integral_map hf.aemeasurable (hP.pow_const 2).aestronglyMeasurable] at hm₂
    exact hm₂

theorem robinLogGammaWalkWeight_eq_mean_mul {N α : ℝ}
    (hden : 0 < sqrt N + (α - 1 / 2)) (v : Site) (ω : Environment) :
    robinLogGammaWalkWeight N α v ω =
      (if position v = 0 then sqrt N / (sqrt N + (α - 1 / 2)) else 1) * robinMeanOneWeight N α v ω := by
  by_cases hv : position v = 0
  · simp only [robinLogGammaWalkWeight, robinMeanOneWeight, robinSiteShape, ite_eq_left hv]
    rw [show latticeTheta N + α - 1 = sqrt N + (α - 1 / 2) by unfold latticeTheta; ring]
    rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
  · simp only [robinLogGammaWalkWeight, robinMeanOneWeight, robinSiteShape, ite_eq_right hv, one_mul]
    rw [show 2 * latticeTheta N - 1 = 2 * sqrt N by unfold latticeTheta; ring]

theorem robinSiteShape_sub_two_lower {N α : ℝ} (hlarge : 2 * (|α - 1 / 2| + 1) ≤ sqrt N)
    (v : Site) : sqrt N / 2 ≤ robinSiteShape N α v - 2 := by
  by_cases hv : position v = 0
  · simp only [robinSiteShape, ite_eq_left hv, latticeTheta]
    linarith [neg_abs_le (α - 1 / 2)]
  · simp only [robinSiteShape, ite_eq_right hv, latticeTheta]
    linarith [abs_nonneg (α - 1 / 2)]

theorem integral_scaled_meanOne_sub_one_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {r : ℝ}
    (hi : Integrable X μ) (hisq : Integrable (fun ω ↦ X ω ^ 2) μ)
    (hmean : ∫ ω, X ω ∂μ = 1) (hsecond : ∫ ω, X ω ^ 2 ∂μ = 1 + r) (c : ℝ) :
    (∫ ω, (c * X ω - 1) ^ 2 ∂μ) = c ^ 2 * r + (c - 1) ^ 2 := by
  have hpoly (ω : Ω) : (c * X ω - 1) ^ 2 = c ^ 2 * X ω ^ 2 - (2 * c) * X ω + 1 := by ring
  simp_rw [hpoly]
  have hsub : Integrable (fun ω ↦ c ^ 2 * X ω ^ 2 - (2 * c) * X ω) μ :=
    (hisq.const_mul _).sub (hi.const_mul _)
  rw [integral_add hsub (integrable_const _), integral_sub (hisq.const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul, hmean, hsecond, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- The bulk and wall mean-one variances are at most `2 / √N` under one common
large-shape condition. The bound is uniform in the site type. -/
theorem robinMeanOneWeight_second_sub_one_le {N α : ℝ} (hN : 0 < N)
    (hlarge : 2 * (|α - 1 / 2| + 1) ≤ sqrt N) (v : Site) :
    (∫ ω, robinMeanOneWeight N α v ω ^ 2 ∂environmentLaw (latticeTheta N)) - 1 ≤ 2 / sqrt N := by
  have hs : 0 < sqrt N := sqrt_pos.2 hN
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have ha : 0 < latticeTheta N + α := by
    unfold latticeTheta
    linarith [neg_abs_le (α - 1 / 2)]
  have hshape : 2 < robinSiteShape N α v := by linarith [robinSiteShape_sub_two_lower hlarge v]
  obtain ⟨_, _, _, hsecond⟩ := robinMeanOneWeight_moments hθ ha v hshape
  rw [hsecond]
  simp only [add_sub_cancel_left]
  calc
    _ ≤ 1 / (sqrt N / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (robinSiteShape_sub_two_lower hlarge v)
    _ = _ := by ring

/-- The independent terminal weight converges to one in mean square, uniformly in
whether the endpoint is on the wall or in the interior. -/
theorem robinLogGammaWalkWeight_terminal_deviation_le {N α : ℝ} (hN : 0 < N)
    (hlarge : 2 * (|α - 1 / 2| + 1) ≤ sqrt N) (q : Site) :
    (∫ ω, (robinLogGammaWalkWeight N α q ω - 1) ^ 2 ∂environmentLaw (latticeTheta N)) ≤
      (8 + 2 * |α - 1 / 2|) / sqrt N := by
  let A := α - 1 / 2
  let s := sqrt N
  have hs : 0 < s := sqrt_pos.2 hN
  have hden : 0 < s + A := by dsimp [A, s] at *; linarith [neg_abs_le (α - 1 / 2)]
  have hhalf : s / 2 ≤ s + A := by dsimp [A, s] at *; linarith [neg_abs_le (α - 1 / 2)]
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have ha : 0 < latticeTheta N + α := by unfold latticeTheta; dsimp [A, s] at hden; linarith
  have hshape : 2 < robinSiteShape N α q := by linarith [robinSiteShape_sub_two_lower hlarge q]
  obtain ⟨hi, hsq, hmean, hsecond⟩ := robinMeanOneWeight_moments hθ ha q hshape
  let : IsProbabilityMeasure (environmentLaw (latticeTheta N)) := isProbabilityMeasure_environmentLaw hθ
  let m := s / (s + A)
  let c := if position q = 0 then m else 1
  have hm₀ : 0 ≤ m := div_nonneg hs.le hden.le
  have hm₂ : m ≤ 2 := by
    unfold m
    apply (div_le_iff₀ hden).2
    linarith
  have hc₀ : 0 ≤ c := by unfold c; split_ifs <;> positivity
  have hc₂ : c ≤ 2 := by unfold c; split_ifs <;> first | exact hm₂ | norm_num
  have hcSq : c ^ 2 ≤ 4 := by nlinarith [pow_le_pow_left₀ hc₀ hc₂ 2]
  have habs : |m - 1| ≤ 2 * |A| / s := by
    have heq : m - 1 = -A / (s + A) := by unfold m; field_simp [hden.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hden]
    calc
      _ ≤ |A| / (s / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hhalf
      _ = _ := by ring
  have ha₁ : 2 * |A| / s ≤ 1 := (div_le_iff₀ hs).2 (by dsimp [A, s]; linarith)
  have hmeanSq : (c - 1) ^ 2 ≤ 2 * |A| / s := by
    unfold c
    split_ifs
    · rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by
        rw [pow_two]; exact mul_le_of_le_one_right (by positivity) ha₁)
    · simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  have hvar : 1 / (robinSiteShape N α q - 2) ≤ 2 / s := by
    have h := robinMeanOneWeight_second_sub_one_le hN hlarge q
    rw [hsecond] at h
    simpa only [add_sub_cancel_left] using h
  simp_rw [robinLogGammaWalkWeight_eq_mean_mul hden]
  change (∫ ω, (c * robinMeanOneWeight N α q ω - 1) ^ 2 ∂environmentLaw (latticeTheta N)) ≤ _
  rw [integral_scaled_meanOne_sub_one_sq hi hsq hmean hsecond c]
  calc
    _ ≤ 4 * (2 / s) + 2 * |A| / s := by
      refine add_le_add (mul_le_mul hcSq hvar (by positivity) (by norm_num)) hmeanSq
    _ = _ := by dsimp [s, A]; ring

/-- The rescaled random Robin prefix in (2.13). -/
@[expose] noncomputable def robinLogGammaPrefix (N α : ℝ) (p q : Site) (ω : Environment) : ℝ :=
  robinEndpointFactor N q * walkPrefixExpectation .reflected (fun v ↦ robinLogGammaWalkWeight N α v ω) p q

/-- The rescaled prefix after replacing the diagonal by its deterministic mean. -/
@[expose] noncomputable def robinLogGammaMeanWallPrefix (N α : ℝ) (p q : Site) (ω : Environment) : ℝ :=
  robinEndpointFactor N q * walkPrefixExpectation .reflected
    (fun v ↦ if position v = 0 then sqrt N / (sqrt N + (α - 1 / 2)) else robinLogGammaWalkWeight N α v ω)
    p q

/-- The bulk and wall inverse-gamma moments verify the renewal hypotheses. Both
replacement errors are controlled uniformly over endpoint sequences in a bounded
positive duration window by explicit rates tending to zero. -/
theorem robinLogGammaPrefix_moments_uniform (α : ℝ) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ p q : Site, time p ≤ time q → τ * N ≤ (stepCount p q : ℝ) →
      (stepCount p q : ℝ) ≤ T * N → 0 ≤ position p → 0 ≤ position q →
      let μ := environmentLaw (latticeTheta N)
      let P := robinLogGammaPrefix N α p q
      let Pmean := robinLogGammaMeanWallPrefix N α p q
      (∫ ω, P ω ^ 2 ∂μ) ≤ K ∧
      (∫ ω, (P ω - Pmean ω) ^ 2 ∂μ) ≤ K * ((1 + log (N : ℝ)) / sqrt N) ∧
      (∫ ω, (P ω * robinLogGammaWalkWeight N α q ω - P ω) ^ 2 ∂μ) ≤
        K * ((8 + 2 * |α - 1 / 2|) / sqrt N) := by
  let A := α - 1 / 2
  obtain ⟨K, hK, hprefix⟩ := robinPrefix_moments_uniform A hτ hT (L := 2) (by norm_num)
    (Ω := Environment)
  refine ⟨K, hK, ?_⟩
  have hsqrt : Tendsto (fun N : ℕ ↦ sqrt N) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hprefix, eventually_gt_atTop 0,
    hsqrt.eventually (eventually_ge_atTop (2 * (|A| + 1)))] with N hN hNpos hlarge
  intro p q hpq hlow hhigh hpi hqj μ P Pmean
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hden : 0 < sqrt N + A := by linarith [neg_abs_le A, abs_nonneg A]
  have hα : 0 < latticeTheta N + α := by unfold latticeTheta; dsimp [A] at hden; linarith
  let X := robinMeanOneWeight N α
  have hshape (v : Site) : 2 < robinSiteShape N α v := by
    have hs := sqrt_pos.2 hN'
    linarith [robinSiteShape_sub_two_lower hlarge v]
  have hmom (v : Site) := robinMeanOneWeight_moments hθ hα v (hshape v)
  have h := hN p q hpq hlow hhigh hpi hqj μ X (iIndepFun_robinMeanOneWeight hθ α)
    (measurable_robinMeanOneWeight N α) (fun v ↦ (hmom v).2.2.1) (fun v ↦ (hmom v).1)
    (fun v ↦ (hmom v).2.1) (robinMeanOneWeight_second_sub_one_le hN' hlarge)
  let m := sqrt N / (sqrt N + A)
  have hV (v : Site) (ω : Environment) :
      (if position v = 0 then m else 1) * X v ω = robinLogGammaWalkWeight N α v ω :=
    (robinLogGammaWalkWeight_eq_mean_mul hden v ω).symm
  have hVmean (v : Site) (ω : Environment) :
      (if position v = 0 then m else 1) * (if position v ≠ 0 then X v ω else 1) =
        if position v = 0 then m else robinLogGammaWalkWeight N α v ω := by
    by_cases hv : position v = 0
    · simp [hv]
    · rw [← hV]
      simp [hv]
  dsimp only at h
  dsimp only [m] at hV hVmean
  simp_rw [hVmean, hV] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (robinLogGammaWalkWeight_terminal_deviation_le hN' hlarge q) hK

/-- The lattice partition with both endpoint weights is exactly the normalized walk
prefix times the terminal weight, with the half-line weights of (2.2). -/
theorem normalized_robinLogGammaPartition_eq (N α : ℝ) (hN : 0 ≤ N)
    (p q : EvenSite) (hpq : time p ≤ time q) (ω : Environment) :
    N ^ (stepCount p q / 2 + 1) * partition
        (halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) p q =
      robinLogGammaPrefix N α p q ω * robinLogGammaWalkWeight N α q ω := by
  let w := halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)
  have hzero (v : Site) (hv : ¬ admissiblePosition .reflected (position v)) : w v = 0 := by
    change ¬ 0 ≤ position v at hv
    have hlt : v.1 < v.2 := by unfold position at hv; omega
    simp only [w, halfWeights, ite_eq_right hlt.not_gt, ite_eq_right hlt.ne]
  have hV (v : Site) (hv : admissiblePosition .reflected (position v)) :
      robinLogGammaWalkWeight N α v ω =
        (if forcedDeparture .reflected (position v) then sqrt N else 2 * sqrt N) * w v := by
    by_cases hz : position v = 0
    · have heq : v.1 = v.2 := by unfold position at hz; omega
      simp [robinLogGammaWalkWeight, robinRawWeight, forcedDeparture, w, halfWeights, hz, heq]
    · change 0 ≤ position v at hv
      have hlt : v.2 < v.1 := by unfold position at hv hz; omega
      simp [robinLogGammaWalkWeight, robinRawWeight, forcedDeparture, w, halfWeights, hz, hlt]
  simpa only [w, robinLogGammaPrefix, robinEndpointFactor, forcedDeparture] using
    normalized_partition_eq_walkPrefixExpectation .reflected w
      (fun v ↦ robinLogGammaWalkWeight N α v ω) p q N hN hpq hzero hV

/-- The normalized Robin partition and the two replacement errors are in
`L²` once all site weights have finite second moments. -/
theorem memLp_robinLogGamma_partition_and_corrections {N α : ℝ} (hN : 0 < N)
    (hlarge : 2 * (|α - 1 / 2| + 1) ≤ sqrt N)
    (p q : EvenSite) (hpq : time p ≤ time q) :
    let μ := environmentLaw (latticeTheta N)
    MemLp (fun ω ↦ N ^ (stepCount p q / 2 + 1) * partition
      (halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) p q) 2 μ ∧
    MemLp (fun ω ↦ robinLogGammaPrefix N α p q ω - robinLogGammaMeanWallPrefix N α p q ω) 2 μ ∧
    MemLp (fun ω ↦ N ^ (stepCount p q / 2 + 1) * partition
      (halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) p q -
      robinLogGammaPrefix N α p q ω) 2 μ := by
  intro μ
  let m := sqrt N / (sqrt N + (α - 1 / 2))
  let X := robinMeanOneWeight N α
  let V := robinLogGammaWalkWeight N α
  let W (v : Site) (ω : Environment) := if position v = 0 then m else V v ω
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hden : 0 < sqrt N + (α - 1 / 2) := by
    linarith [neg_abs_le (α - 1 / 2), abs_nonneg (α - 1 / 2)]
  have hα : 0 < latticeTheta N + α := by unfold latticeTheta; linarith
  have hX (v : Site) := robinMeanOneWeight_moments hθ hα v (show 2 < robinSiteShape N α v by
    linarith [robinSiteShape_sub_two_lower hlarge v, sqrt_pos.2 hN])
  have hscale (v : Site) (ω : Environment) :
      V v ω = (if position v = 0 then m else 1) * X v ω :=
    robinLogGammaWalkWeight_eq_mean_mul hden v ω
  have hV : V = fun v ω ↦ (if position v = 0 then m else 1) * X v ω :=
    funext fun v ↦ funext (hscale v)
  have hindV : iIndepFun V μ := by
    rw [hV]
    exact (iIndepFun_robinMeanOneWeight hθ α).comp
      (fun v (x : ℝ) ↦ (if position v = 0 then m else 1) * x)
      (fun _ ↦ measurable_id.const_mul _)
  have hmV (v : Site) : Measurable (V v) := by
    rw [hV]
    exact (measurable_robinMeanOneWeight N α v).const_mul _
  have hiV (v : Site) : Integrable (V v) μ := by
    rw [hV]
    exact (hX v).1.const_mul _
  have hsV (v : Site) : Integrable (fun ω ↦ V v ω ^ 2) μ := by
    simp_rw [hscale v, mul_pow]
    exact (hX v).2.1.const_mul _
  have hmeas' (v : Site) : Measurable (fun x : ℝ ↦ if position v = 0 then m else x) := by
    by_cases hv : position v = 0
    · simpa only [ite_eq_left hv] using (measurable_const : Measurable (fun _ : ℝ ↦ m))
    · simpa only [ite_eq_right hv] using (measurable_id' : Measurable (fun x : ℝ ↦ x))
  have hindW : iIndepFun W μ := hindV.comp _ hmeas'
  have hmW (v : Site) : Measurable (W v) := (hmeas' v).comp (hmV v)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw hθ
  have hiW (v : Site) : Integrable (W v) μ := by
    by_cases hv : position v = 0
    · simpa only [W, ite_eq_left hv] using (integrable_const m : Integrable (fun _ : Environment ↦ m) μ)
    · simpa only [W, ite_eq_right hv] using hiV v
  have hsW (v : Site) : Integrable (fun ω ↦ W v ω ^ 2) μ := by
    by_cases hv : position v = 0
    · simpa only [W, ite_eq_left hv] using
        (integrable_const (m ^ 2) : Integrable (fun _ : Environment ↦ m ^ 2) μ)
    · simpa only [W, ite_eq_right hv] using hsV v
  have hP : MemLp (robinLogGammaPrefix N α p q) 2 μ :=
    (memLp_walkPrefix_of_independent V hindV hmV hiV hsV .reflected p q).const_mul _
  have hW : MemLp (robinLogGammaMeanWallPrefix N α p q) 2 μ :=
    (memLp_walkPrefix_of_independent W hindW hmW hiW hsW .reflected p q).const_mul _
  simp_rw [normalized_robinLogGammaPartition_eq N α hN.le p q hpq]
  have hPV := (memLp_walkPrefix_mul_terminal V hindV hmV hiV hsV .reflected p q).const_mul
    (robinEndpointFactor N q)
  have hPartition : MemLp (fun ω ↦ robinLogGammaPrefix N α p q ω * V q ω) 2 μ := by
    refine hPV.ae_eq (Eventually.of_forall fun ω ↦ ?_)
    simp only [robinLogGammaPrefix]
    ring
  exact ⟨hPartition, hP.sub hW, hPartition.sub hP⟩

/-- Both Robin replacement errors are in `L²` for sufficiently large rows. -/
theorem memLp_robinLogGamma_corrections {N α : ℝ} (hN : 0 < N)
    (hlarge : 2 * (|α - 1 / 2| + 1) ≤ sqrt N)
    (p q : EvenSite) (hpq : time p ≤ time q) :
    let μ := environmentLaw (latticeTheta N)
    MemLp (fun ω ↦ robinLogGammaPrefix N α p q ω - robinLogGammaMeanWallPrefix N α p q ω) 2 μ ∧
    MemLp (fun ω ↦ N ^ (stepCount p q / 2 + 1) * partition
      (halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) p q -
      robinLogGammaPrefix N α p q ω) 2 μ :=
  (memLp_robinLogGamma_partition_and_corrections hN hlarge p q hpq).2

/-- Time convergence with positive limit duration yields a compact positive window for
the discrete length. The assertion also implies the eventual time ordering. -/
theorem eventually_stepCount_diffusive {p q : ℕ → Site} {s t : ℝ}
    (hst : s < t) (hp : Tendsto (fun N : ℕ ↦ (time (p N) : ℝ) / N) atTop (𝓝 s))
    (hq : Tendsto (fun N : ℕ ↦ (time (q N) : ℝ) / N) atTop (𝓝 t)) :
    ∀ᶠ N : ℕ in atTop, time (p N) ≤ time (q N) ∧
      (t - s) / 2 * N ≤ (stepCount (p N) (q N) : ℝ) ∧
      (stepCount (p N) (q N) : ℝ) ≤ (t - s + 1) * N := by
  have hd := hq.sub hp
  have hl := hd.eventually_const_le (show (t - s) / 2 < t - s by linarith)
  have hu := hd.eventually_le_const (show t - s < t - s + 1 by linarith)
  filter_upwards [hl, hu, eventually_gt_atTop 0] with N hl hu hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  change (t - s) / 2 ≤ (time (q N) : ℝ) / N - (time (p N) : ℝ) / N at hl
  change (time (q N) : ℝ) / N - (time (p N) : ℝ) / N ≤ t - s + 1 at hu
  rw [← sub_div] at hl hu
  have hlow := (le_div_iff₀ hN').1 hl
  have hhigh := (div_le_iff₀ hN').1 hu
  have htime : time (p N) ≤ time (q N) := by
    have hpos : 0 ≤ (t - s) / 2 * N := by positivity
    exact_mod_cast (show (time (p N) : ℝ) ≤ time (q N) by linarith)
  have hlen : ((stepCount (p N) (q N) : ℕ) : ℝ) = (time (q N) : ℝ) - time (p N) := by
    have hlen := time_add_stepCount htime
    exact_mod_cast (show (stepCount (p N) (q N) : ℤ) = time (q N) - time (p N) by omega)
  exact ⟨htime, by rwa [hlen], by rwa [hlen]⟩

/-- Along the endpoint sequences of Theorem 2.1, the original prefix and the
mean-wall prefix differ by a quantity vanishing in mean square. The independent
terminal correction also vanishes in mean square for the rescaled partition. -/
theorem tendsto_robinLogGamma_wall_and_terminal_replacement (α : ℝ)
    (p q : ℕ → EvenSite) {s t : ℝ} (hst : s < t)
    (hp : Tendsto (fun N : ℕ ↦ (time (p N) : ℝ) / N) atTop (𝓝 s))
    (hq : Tendsto (fun N : ℕ ↦ (time (q N) : ℝ) / N) atTop (𝓝 t))
    (hpos : ∀ᶠ N in atTop, 0 ≤ position (p N) ∧ 0 ≤ position (q N)) :
    Tendsto (fun N : ℕ ↦ ∫ ω,
      (robinLogGammaPrefix N α (p N) (q N) ω - robinLogGammaMeanWallPrefix N α (p N) (q N) ω) ^ 2
      ∂environmentLaw (latticeTheta N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω,
      ((N : ℝ) ^ (stepCount (p N) (q N) / 2 + 1) * partition
        (halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) (p N) (q N) -
        robinLogGammaPrefix N α (p N) (q N) ω) ^ 2 ∂environmentLaw (latticeTheta N)) atTop (𝓝 0) := by
  have hwindow := eventually_stepCount_diffusive hst hp hq
  obtain ⟨K, hK, hbound⟩ := robinLogGammaPrefix_moments_uniform α
    (show 0 < (t - s) / 2 by linarith) (show 0 < t - s + 1 by linarith)
  have hsqrt : Tendsto (fun N : ℕ ↦ sqrt N) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv := hsqrt.const_div_atTop (1 : ℝ)
  have hwall : Tendsto (fun N : ℕ ↦ K * ((1 + log (N : ℝ)) / sqrt N)) atTop (𝓝 0) := by
    simpa only [add_div, zero_add, mul_zero] using (hinv.add tendsto_log_div_sqrt_natCast).const_mul K
  have hterm : Tendsto (fun N : ℕ ↦ K * ((8 + 2 * |α - 1 / 2|) / sqrt N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hsqrt.const_div_atTop (8 + 2 * |α - 1 / 2|)).const_mul K
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hwall
    filter_upwards [hbound, hwindow, hpos] with N hB hW hP
    exact (hB (p N) (q N) hW.1 hW.2.1 hW.2.2 hP.1 hP.2).2.1
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hterm
    filter_upwards [hbound, hwindow, hpos] with N hB hW hP
    simp_rw [normalized_robinLogGammaPartition_eq (N : ℝ) α (Nat.cast_nonneg N) (p N) (q N) hW.1]
    exact (hB (p N) (q N) hW.1 hW.2.1 hW.2.2 hP.1 hP.2).2.2

end HalfSpaceKPZ.Polymer
