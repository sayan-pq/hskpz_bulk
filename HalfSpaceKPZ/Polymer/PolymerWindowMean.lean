module

public import HalfSpaceKPZ.Polymer.PolymerWindowMoments
import HalfSpaceKPZ.Polymer.WalkTerminal
import Mathlib.Probability.Independence.Integration

/-! # Discrete annealed means for spatial tail control -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_walkPrefixExpectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Site → Ω → ℝ) (hX : iIndepFun X μ)
    (hm : ∀ v, Measurable (X v)) (h₁ : ∀ v, Integrable (X v) μ)
    (h₂ : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ) (kind : WalkKind) (p q : Site) :
    (∫ ω, walkPrefixExpectation kind (fun v ↦ X v ω) p q ∂μ) =
      walkPrefixExpectation kind (fun v ↦ ∫ ω, X v ω ∂μ) p q := by
  classical
  unfold walkPrefixExpectation
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro word _
    split_ifs with hw
    · simp only [prefixWeight_eq_prod_departures, integral_const_mul]
      congr 1
      let S := (vertices p (List.ofFn word)).dropLast.toFinset
      have hind := hX.precomp (Subtype.val_injective : Function.Injective (Subtype.val : S → Site))
      have ht := hind.integral_fun_prod_eq_prod_integral (fun v ↦ (hm v.val).aestronglyMeasurable)
      have hleft : (fun ω ↦ ∏ v : S, X v ω) = fun ω ↦ ∏ v ∈ S, X v ω :=
        funext fun ω ↦ Finset.prod_coe_sort S (fun v ↦ X v ω)
      rw [hleft, Finset.prod_coe_sort S (fun v ↦ ∫ ω, X v ω ∂μ)] at ht
      exact ht
    · exact integral_zero _ _
  · intro word _
    split_ifs with hw
    · simp only [prefixWeight_eq_prod_departures]
      let S := (vertices p (List.ofFn word)).dropLast.toFinset
      have hint : Integrable (fun ω ↦ ∏ v ∈ S, X v ω) μ := by
        have hs := integrable_independent_product_pair X hX hm h₁ h₂ S S
        have hmeas : Measurable (fun ω ↦ ∏ v ∈ S, X v ω) :=
          Finset.measurable_fun_prod S fun v _ ↦ hm v
        exact ((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr (by simpa [pow_two] using hs)).integrable
          (by norm_num)
      exact hint.const_mul _
    · exact integrable_zero _ _ _

theorem integral_walkPrefixExpectation_mul_terminal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Site → Ω → ℝ) (hX : iIndepFun X μ)
    (hm : ∀ v, Measurable (X v)) (h₁ : ∀ v, Integrable (X v) μ)
    (h₂ : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ) (kind : WalkKind) (p q : Site) :
    (∫ ω, walkPrefixExpectation kind (fun v ↦ X v ω) p q * X q ω ∂μ) =
      walkPrefixExpectation kind (fun v ↦ ∫ ω, X v ω ∂μ) p q * (∫ ω, X q ω ∂μ) := by
  let P (ω : Ω) := walkPrefixExpectation kind (fun v ↦ X v ω) p q
  change (∫ ω, (P * X q) ω ∂μ) = _
  rw [((indepFun_terminal_walkPrefix X hX hm kind p q).symm).integral_mul_eq_mul_integral
    (measurable_walkPrefix X hm kind p q).aestronglyMeasurable (hm q).aestronglyMeasurable]
  rw [show (∫ ω, P ω ∂μ) = walkPrefixExpectation kind (fun v ↦ ∫ ω, X v ω ∂μ) p q from
    integral_walkPrefixExpectation X hX hm h₁ h₂ kind p q]

theorem walkPrefixExpectation_one (kind : WalkKind) (p q : Site) :
    walkPrefixExpectation kind (fun _ ↦ 1) p q =
      walkTransitionMass kind (stepCount p q) (position p) (position q) := by
  simp [walkPrefixExpectation, walkTransitionMass, walkEnd_eq_position_endpoint, prefixWeight_const]

/-- Exact annealed first moment for the full and killed partitions. -/
theorem integral_normalizedLogGammaPartition_bulk {N : ℕ} (hN : 1 ≤ sqrt (N : ℝ)) {kind : WalkKind}
    (hk : kind ≠ .reflected) (α : ℝ) (p q : EvenSite) (hpq : time p ≤ time q) :
    (∫ ω, normalizedLogGammaPartition N kind α p q ω ∂environmentLaw (latticeTheta N)) =
      sqrt N / 2 * walkTransitionMass kind (stepCount p q) (position p) (position q) := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; linarith
  let X := bulkLogGammaWalkWeight N
  have he (ω : Environment) : normalizedLogGammaPartition N kind α p q ω =
      (sqrt (N : ℝ) / 2) * (walkPrefixExpectation kind (fun v ↦ X v ω) p q * X q ω) := by
    have he' : normalizedLogGammaPartition N kind α p q ω =
        bulkLogGammaPrefix kind N p q ω * X q ω := by
      cases kind
      · exact normalized_fullLogGammaPartition_eq N (Nat.cast_nonneg N) p q hpq ω
      · exact normalized_dirichletLogGammaPartition_eq N (Nat.cast_nonneg N) p q hpq ω
      · exact (hk rfl).elim
    rw [he',bulkLogGammaPrefix,mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, integral_walkPrefixExpectation_mul_terminal X (iIndepFun_bulkLogGammaWalkWeight hθ)
    (measurable_bulkLogGammaWalkWeight N) (fun v ↦ (bulkLogGammaWalkWeight_moments hN v).1)
    (fun v ↦ (bulkLogGammaWalkWeight_moments hN v).2.1)]
  have hμ (v : Site) : (∫ ω, X v ω ∂environmentLaw (latticeTheta N)) = 1 :=
    (bulkLogGammaWalkWeight_moments hN v).2.2.1
  simp_rw [hμ,mul_one,walkPrefixExpectation_one]

/-- Exact annealed first moment for the Robin partition, with the mean of
the terminal weight kept at the wall. -/
theorem integral_normalizedLogGammaPartition_robin {N : ℕ} {α : ℝ}
    (hN : 0 < N) (hlarge : 2 * (|α - 1 / 2| + 1) ≤ sqrt (N : ℝ))
    (p q : EvenSite) (hpq : time p ≤ time q) :
    (∫ ω, normalizedLogGammaPartition N .reflected α p q ω ∂environmentLaw (latticeTheta N)) =
      robinEndpointFactor N q *
      reflectedTiltedTransition (walkDiffusiveTilt α N) (stepCount p q) (position p) (position q) *
      (if position q = 0 then walkDiffusiveTilt α N else 1) := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hs : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  have hden : 0 < sqrt (N : ℝ) + (α - 1 / 2) := by
    linarith [neg_abs_le (α - 1 / 2), abs_nonneg (α - 1 / 2)]
  have hα : 0 < latticeTheta N + α := by unfold latticeTheta; linarith
  let c (v : Site) := if position v = 0 then walkDiffusiveTilt α N else 1
  let X := robinLogGammaWalkWeight N α
  have hX (v : Site) := robinMeanOneWeight_moments hθ hα v (show 2 < robinSiteShape N α v by
    linarith [robinSiteShape_sub_two_lower hlarge v])
  have heX : X = fun v ω ↦ c v * robinMeanOneWeight N α v ω :=
    funext fun v ↦ funext (robinLogGammaWalkWeight_eq_mean_mul hden v)
  have hind : iIndepFun X (environmentLaw (latticeTheta N)) := by
    rw [heX]
    exact (iIndepFun_robinMeanOneWeight hθ α).comp
      (fun v (x : ℝ) ↦ c v * x) (fun _ ↦ measurable_id.const_mul _)
  have hm (v : Site) : Measurable (X v) := by
    rw [heX]
    exact (measurable_robinMeanOneWeight N α v).const_mul _
  have hi (v : Site) : Integrable (X v) (environmentLaw (latticeTheta N)) := by
    rw [heX]
    exact (hX v).1.const_mul _
  have hs₂ (v : Site) : Integrable (fun ω ↦ X v ω ^ 2) (environmentLaw (latticeTheta N)) := by
    simp_rw [heX,mul_pow]
    exact (hX v).2.1.const_mul _
  have hμ (v : Site) : (∫ ω, X v ω ∂environmentLaw (latticeTheta N)) = c v := by
    rw [heX,integral_const_mul,(hX v).2.2.1,mul_one]
  have he (ω : Environment) : normalizedLogGammaPartition N .reflected α p q ω =
      robinEndpointFactor N q * (walkPrefixExpectation .reflected (fun v ↦ X v ω) p q * X q ω) := by
    rw [show normalizedLogGammaPartition N .reflected α p q ω =
      robinLogGammaPrefix N α p q ω * X q ω from
      normalized_robinLogGammaPartition_eq N α (Nat.cast_nonneg N) p q hpq ω,
      robinLogGammaPrefix,mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, integral_walkPrefixExpectation_mul_terminal X hind hm hi hs₂ .reflected p q]
  simp_rw [hμ]
  rw [show walkPrefixExpectation .reflected c p q =
    reflectedTiltedTransition (walkDiffusiveTilt α N) (stepCount p q) (position p) (position q) from
    walkPrefixExpectation_eq_reflectedTiltedTransition _ _ _, mul_assoc]

end HalfSpaceKPZ.Polymer
