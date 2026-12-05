module

public import HalfSpaceKPZ.Polymer.WalkLaw
public import HalfSpaceKPZ.Polymer.BoundaryWeightReplacement
import Mathlib.Tactic.Ring

/-! # The second moment of replacing wall weights in the discrete walk prefix -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The deterministic mass of one word under the mean weights, with its final endpoint
restriction and without any terminal multiplier. -/
@[expose] noncomputable def walkPrefixCoefficient (kind : WalkKind) (mean : Site → ℝ) (p q : Site)
    (word : Fin (stepCount p q) → Bool) : ℝ :=
  if position (endpoint p (List.ofFn word)) = position q then
    wordMass kind (position p) (List.ofFn word) * prefixWeight mean p (List.ofFn word)
  else 0

private theorem walkPrefix_boundary_difference (kind : WalkKind) (mean Z : Site → ℝ)
    (bulk : Site → Prop) [DecidablePred bulk] (p q : Site) :
    walkPrefixExpectation kind (fun v ↦ mean v * Z v) p q -
      walkPrefixExpectation kind (fun v ↦ mean v * (if bulk v then Z v else 1)) p q =
      ∑ word : Fin (stepCount p q) → Bool,
        let S := (vertices p (List.ofFn word)).dropLast.toFinset
        walkPrefixCoefficient kind mean p q word * ((∏ v ∈ S, Z v) - ∏ v ∈ S.filter bulk, Z v) := by
  simp only [walkPrefixExpectation, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun word _ ↦ ?_
  by_cases he : position (endpoint p (List.ofFn word)) = position q
  · simp only [walkPrefixCoefficient, ite_eq_left he, prefixWeight_eq_prod_departures,
      Finset.prod_filter, Finset.prod_mul_distrib]
    ring
  · simp [walkPrefixCoefficient, he]

/-- This is the exact random-boundary replacement square for the polymer walk prefix.
At a wall site, `X` is the original weight divided by its mean, while `mean` carries
the deterministic tilt. The terminal multiplier is handled by independence. -/
theorem integral_walkPrefix_boundary_difference_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ v, Measurable (X v))
    (hmean : ∀ v, ∫ ω, X v ω ∂μ = 1) (hint : ∀ v, Integrable (X v) μ)
    (hsq : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ) (kind : WalkKind) (mean : Site → ℝ)
    (bulk : Site → Prop) [DecidablePred bulk] (p q : Site) :
    (∫ ω, (walkPrefixExpectation kind (fun v ↦ mean v * X v ω) p q -
      walkPrefixExpectation kind (fun v ↦ mean v * (if bulk v then X v ω else 1)) p q) ^ 2 ∂μ) =
      ∑ u : Fin (stepCount p q) → Bool, ∑ v : Fin (stepCount p q) → Bool,
        let S := (vertices p (List.ofFn u)).dropLast.toFinset ∩ (vertices p (List.ofFn v)).dropLast.toFinset
        (walkPrefixCoefficient kind mean p q u * walkPrefixCoefficient kind mean p q v) *
          ((∏ i ∈ S.filter bulk, ∫ ω, X i ω ^ 2 ∂μ) *
            ((∏ i ∈ S.filter (fun i ↦ ¬ bulk i), ∫ ω, X i ω ^ 2 ∂μ) - 1)) := by
  simp_rw [walkPrefix_boundary_difference kind mean _ bulk p q]
  exact integral_boundary_replacement_sq X hind hmeas hmean hint hsq bulk Finset.univ
    (fun word ↦ (vertices p (List.ofFn word)).dropLast.toFinset) (walkPrefixCoefficient kind mean p q)

/-- Equivalently, the replacement second moment sums the squared deterministic constrained
mass over mark sets containing a wall site, with one variance factor per mark. -/
theorem integral_walkPrefix_boundary_difference_sq_eq_markSets {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ v, Measurable (X v))
    (hmean : ∀ v, ∫ ω, X v ω ∂μ = 1) (hint : ∀ v, Integrable (X v) μ)
    (hsq : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ) (kind : WalkKind) (mean : Site → ℝ)
    (bulk : Site → Prop) [DecidablePred bulk] (p q : Site) (U : Finset Site)
    (hU : ∀ word : Fin (stepCount p q) → Bool, (vertices p (List.ofFn word)).dropLast.toFinset ⊆ U) :
    (∫ ω, (walkPrefixExpectation kind (fun v ↦ mean v * X v ω) p q -
      walkPrefixExpectation kind (fun v ↦ mean v * (if bulk v then X v ω else 1)) p q) ^ 2 ∂μ) =
      ∑ M ∈ U.powerset.filter (fun M ↦ ¬ ∀ i ∈ M, bulk i),
        (∏ i ∈ M, ((∫ ω, X i ω ^ 2 ∂μ) - 1)) *
          (∑ word : Fin (stepCount p q) → Bool,
            if M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset then
              walkPrefixCoefficient kind mean p q word else 0) ^ 2 := by
  rw [integral_walkPrefix_boundary_difference_sq X hind hmeas hmean hint hsq kind mean bulk]
  have h := sum_pairOverlap_eq_sum_markSets U Finset.univ
    (fun word : Fin (stepCount p q) → Bool ↦ (vertices p (List.ofFn word)).dropLast.toFinset)
    (walkPrefixCoefficient kind mean p q) (fun word _ ↦ hU word) bulk (fun i ↦ (∫ ω, X i ω ^ 2 ∂μ) - 1)
  have hone (x : ℝ) : 1 + (x - 1) = x := by ring
  simpa only [hone] using h

/-- Without replacement, the squared prefix also includes sets of bulk-only marks and
the empty set. The same finite ambient set can be used for both moments. -/
theorem integral_walkPrefix_sq_eq_allMarkSets {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ v, Measurable (X v))
    (hmean : ∀ v, ∫ ω, X v ω ∂μ = 1) (hint : ∀ v, Integrable (X v) μ)
    (hsq : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ) (kind : WalkKind) (mean : Site → ℝ)
    (p q : Site) (U : Finset Site)
    (hU : ∀ word : Fin (stepCount p q) → Bool, (vertices p (List.ofFn word)).dropLast.toFinset ⊆ U) :
    (∫ ω, (walkPrefixExpectation kind (fun v ↦ mean v * X v ω) p q) ^ 2 ∂μ) =
      ∑ M ∈ U.powerset, (∏ i ∈ M, ((∫ ω, X i ω ^ 2 ∂μ) - 1)) *
        (∑ word : Fin (stepCount p q) → Bool,
          if M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset then
            walkPrefixCoefficient kind mean p q word else 0) ^ 2 := by
  have hprefix (ω : Ω) : walkPrefixExpectation kind (fun v ↦ mean v * X v ω) p q =
      ∑ word : Fin (stepCount p q) → Bool, walkPrefixCoefficient kind mean p q word *
        ∏ v ∈ (vertices p (List.ofFn word)).dropLast.toFinset, X v ω := by
    unfold walkPrefixExpectation
    refine Finset.sum_congr rfl fun word _ ↦ ?_
    by_cases he : position (endpoint p (List.ofFn word)) = position q
    · simp only [walkPrefixCoefficient, he, ite_true, prefixWeight_eq_prod_departures,
        Finset.prod_mul_distrib, mul_assoc]
    · simp [walkPrefixCoefficient, he]
  simp_rw [hprefix]
  rw [integral_boundary_paths_sq X hind hmeas hmean hint hsq]
  have h := sum_pairOverlap_eq_sum_allMarkSets U Finset.univ
    (fun word : Fin (stepCount p q) → Bool ↦ (vertices p (List.ofFn word)).dropLast.toFinset)
    (walkPrefixCoefficient kind mean p q) (fun word _ ↦ hU word) (fun i ↦ (∫ ω, X i ω ^ 2 ∂μ) - 1)
  have hone (x : ℝ) : 1 + (x - 1) = x := by ring
  simpa only [hone] using h

end HalfSpaceKPZ.Polymer
