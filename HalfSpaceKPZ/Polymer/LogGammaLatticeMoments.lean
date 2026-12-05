module

public import HalfSpaceKPZ.Polymer.PolymerEndpointWeightMoment
public import HalfSpaceKPZ.Polymer.PolymerTimeReversal
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Integrability of the finite lattice polymers at each fixed even order -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Independent real variables with finite absolute moments have an
integrable product at the same order. -/
theorem memLp_mul_of_indep_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {r : ℕ} (hr : r ≠ 0) (hXp : MemLp X (r:ℝ≥0∞) μ) (hYp : MemLp Y (r:ℝ≥0∞) μ) :
    MemLp (fun ω ↦ X ω*Y ω) (r:ℝ≥0∞) μ := by
  apply memLp_of_integrable_abs_pow (hX.mul hY) hr
  have hAbs : Measurable (fun x : ℝ ↦ |x|^r) := continuous_abs.measurable.pow_const _
  have h := (hind.comp hAbs hAbs).integrable_mul
    (by simpa only [Function.comp_def,Real.norm_eq_abs] using hXp.integrable_norm_pow hr)
    (by simpa only [Function.comp_def,Real.norm_eq_abs] using hYp.integrable_norm_pow hr)
  change Integrable (fun ω ↦ |X ω|^r * |Y ω|^r) μ at h
  change Integrable (fun ω ↦ |X ω*Y ω|^r) μ
  simpa only [abs_mul,mul_pow] using h

private theorem memLp_walkPrefix_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Site → Ω → ℝ) (mX : ∀ v, Measurable (X v)) (hind : iIndepFun X μ)
    (kind : WalkKind) (p q : Site) {r : ℕ} (hr : r ≠ 0) (hX : ∀ v, MemLp (X v) (r:ℝ≥0∞) μ) :
    MemLp (fun ω ↦ walkPrefixExpectation kind (fun v ↦ X v ω) p q) (r:ℝ≥0∞) μ := by
  unfold walkPrefixExpectation
  refine memLp_finsetSum _ fun word _ ↦ ?_
  by_cases hh : position (endpoint p (List.ofFn word)) = position q
  · simp only [ite_eq_left hh,prefixWeight_eq_prod_departures]
    refine (memLp_independent_finsetProd_nat X mX hind r hr (fun v ↦ ?_) _).const_mul _
    simpa only [Real.norm_eq_abs] using (hX v).integrable_norm_pow hr
  · simp [hh]

private theorem memLp_scaledWalkPartition_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Site → Ω → ℝ) (mX : ∀ v, Measurable (X v)) (hind : iIndepFun X μ)
    (kind : WalkKind) (p q : Site) (c : ℝ) {r : ℕ} (hr : r ≠ 0)
    (hX : ∀ v, MemLp (X v) (r:ℝ≥0∞) μ) :
    MemLp (fun ω ↦ (c*walkPrefixExpectation kind (fun v ↦ X v ω) p q)*X q ω) (r:ℝ≥0∞) μ := by
  refine memLp_mul_of_indep_nat ((measurable_walkPrefix X mX kind p q).const_mul _) (mX q) ?_ hr
    ((memLp_walkPrefix_nat X mX hind kind p q hr hX).const_mul _) (hX q)
  exact ((indepFun_terminal_walkPrefix X hind mX kind p q).comp measurable_id
    (measurable_id.const_mul c)).symm

/-- For large lattice scales, all three actual partition functions have the
fixed even absolute moment required for their Lp estimates. -/
theorem eventually_memLp_normalizedLogGammaPartition_and_prefix (α : ℝ) (r : ℕ) (hr : r ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ (kind : WalkKind) (p q : EvenSite), time p ≤ time q →
      let μ := environmentLaw (latticeTheta N)
      let P := match kind with
        | .reflected => robinLogGammaPrefix N α p q
        | .full | .killed => bulkLogGammaPrefix kind N p q
      MemLp (normalizedLogGammaPartition N kind α p q) ((2*r:ℕ):ℝ≥0∞) μ ∧
        MemLp P ((2*r:ℕ):ℝ≥0∞) μ := by
  let A := α-1/2
  obtain ⟨_,_,hBulk⟩ := bulkNoise_even_moment_uniform r
  obtain ⟨_,_,hRobin⟩ := robinMeanOneWeight_even_moment_uniform r α
  have hS := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBulk,hRobin,eventually_gt_atTop 0,hS.eventually_ge_atTop (2*(|A|+1))]
    with N hBulk hRobin hN hLarge
  change 2*(|A|+1) ≤ sqrt (N:ℝ) at hLarge
  intro kind p q hpq μ P
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  let : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw hθ
  have hr' : 2*r ≠ 0 := by omega
  let U := bulkLogGammaWalkWeight N
  have mU := measurable_bulkLogGammaWalkWeight N
  have hU (v : Site) : MemLp (U v) ((2*r:ℕ):ℝ≥0∞) μ := by
    rw [show U v = fun ω ↦ 1+bulkWalkNoiseCoefficient N*bulkNoise N v ω from
      funext (bulkLogGammaWalkWeight_eq_one_add_noise hN v)]
    exact (memLp_const (1:ℝ)).add ((memLp_of_integrable_abs_pow
      (measurable_bulkNoise N v) hr' (hBulk v).1).const_mul _)
  have hDen : 0 < sqrt (N:ℝ)+A := by linarith [neg_abs_le A,abs_nonneg A]
  let V := robinLogGammaWalkWeight N α
  let c (v : Site) := if position v = 0 then sqrt N/(sqrt N+A) else 1
  let W := robinMeanOneWeight N α
  have hV (v : Site) : V v = fun ω ↦ c v*W v ω :=
    funext (robinLogGammaWalkWeight_eq_mean_mul hDen v)
  have mV (v : Site) : Measurable (V v) := by
    rw [hV]
    exact (measurable_robinMeanOneWeight N α v).const_mul _
  have hIndV : iIndepFun V μ := by
    rw [show V = (fun v ω ↦ c v*W v ω) from funext hV]
    exact (iIndepFun_robinMeanOneWeight hθ α).comp _ (fun _ ↦ measurable_id.const_mul _)
  have hVM (v : Site) : MemLp (V v) ((2*r:ℕ):ℝ≥0∞) μ := by
    let s := sqrt (robinSiteShape N α v-1)
    let X (ω : Environment) := s*(W v ω-1)
    have hs : 0 < s := by
      exact sqrt_pos.mpr (by linarith only [robinSiteShape_sub_two_lower hLarge v,sqrt_nonneg (N:ℝ)])
    have hX : MemLp X ((2*r:ℕ):ℝ≥0∞) μ :=
      memLp_of_integrable_abs_pow (((measurable_robinMeanOneWeight N α v).sub measurable_const).const_mul _)
        hr' (hRobin v).1
    have hW : W v = fun ω ↦ 1+s⁻¹*X ω := by
      funext ω
      unfold X
      rw [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
      ring
    rw [hV,hW]
    exact ((memLp_const (1:ℝ)).add (hX.const_mul _)).const_mul _
  cases kind with
  | full =>
    refine ⟨?_,(memLp_walkPrefix_nat U mU (iIndepFun_bulkLogGammaWalkWeight hθ) .full p q hr' hU).const_mul _⟩
    rw [show normalizedLogGammaPartition N .full α p q =
      fun ω ↦ bulkLogGammaPrefix .full N p q ω*U q ω from
      funext (normalized_fullLogGammaPartition_eq N hN₀.le p q hpq)]
    exact memLp_scaledWalkPartition_nat U mU (iIndepFun_bulkLogGammaWalkWeight hθ) .full p q _ hr' hU
  | killed =>
    refine ⟨?_,(memLp_walkPrefix_nat U mU (iIndepFun_bulkLogGammaWalkWeight hθ) .killed p q hr' hU).const_mul _⟩
    rw [show normalizedLogGammaPartition N .killed α p q =
      fun ω ↦ bulkLogGammaPrefix .killed N p q ω*U q ω from
      funext (normalized_dirichletLogGammaPartition_eq N hN₀.le p q hpq)]
    exact memLp_scaledWalkPartition_nat U mU (iIndepFun_bulkLogGammaWalkWeight hθ) .killed p q _ hr' hU
  | reflected =>
    refine ⟨?_,(memLp_walkPrefix_nat V mV hIndV .reflected p q hr' hVM).const_mul _⟩
    rw [show normalizedLogGammaPartition N .reflected α p q =
      fun ω ↦ robinLogGammaPrefix N α p q ω*V q ω from
      funext (normalized_robinLogGammaPartition_eq N α hN₀.le p q hpq)]
    exact memLp_scaledWalkPartition_nat V mV hIndV .reflected p q _ hr' hVM

theorem eventually_memLp_walkModelPrefix (r : ℕ) (hr : r ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ (kind : WalkKind) (m : ℝ) (p q : Site),
      MemLp (walkModelPrefix N kind m p q) ((2*r:ℕ):ℝ≥0∞) (environmentLaw (latticeTheta N)) := by
  obtain ⟨_,_,hBulk⟩ := bulkNoise_even_moment_uniform r
  filter_upwards [hBulk] with N hBulk
  intro kind m p q
  have hEq : walkModelPrefix N kind m p q = (fun ω ↦ walkModelEndpointFactor N kind q *
      discreteChaos (bulkNoise N)
        ((robinDepartureUniverse p q).powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v))
        (fun M ↦ bulkWalkNoiseCoefficient N ^ M.card * walkConstrainedPrefix kind (walkModelMean kind m) p q M) ω) :=
    funext (walkModelPrefix_eq_discreteChaos N kind m p q)
  rw [hEq]
  exact (memLp_discreteChaos_nat (bulkNoise N) (measurable_bulkNoise N) (iIndepFun_bulkNoise N)
    (2*r) (by omega) (fun v ↦ (hBulk v).1) _ _).const_mul _

/-- The square of the ordinary even Lp norm equals the Lp norm of the
squared field at half the exponent. -/
theorem lpNorm_sq_eq_lpNorm_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℕ} (hr : r ≠ 0) {f : Ω → ℝ} (hf : Measurable f) :
    lpNorm f ((2*r:ℕ):ℝ≥0∞) μ ^ 2 = lpNorm (fun ω ↦ f ω^2) (r:ℝ≥0∞) μ := by
  have hr₂ : 2*r ≠ 0 := by omega
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hr₂) (ENNReal.natCast_ne_top _) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hr) (by simp) (hf.pow_const 2).aestronglyMeasurable]
  have hsq (ω : Ω) : |f ω^2| = f ω^2 := abs_of_nonneg (sq_nonneg _)
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs,hsq,← pow_mul]
  have he (ω : Ω) : |f ω|^(2*r) = f ω^(2*r) := by rw [pow_mul,sq_abs,← pow_mul]
  simp only [he]
  rw [← rpow_mul_natCast (integral_nonneg (fun ω ↦ by rw [pow_mul]; positivity))]
  congr 1
  push_cast
  field_simp [(Nat.cast_ne_zero.mpr hr : (r:ℝ) ≠ 0)]

end HalfSpaceKPZ.Polymer
