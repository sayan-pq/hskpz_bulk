module

public import HalfSpaceKPZ.Polymer.WalkLaw
public import HalfSpaceKPZ.Polymer.BoundaryWeightReplacement
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independence of the terminal site and the polymer prefix -/

public section

open MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ.Polymer

theorem measurable_walkPrefix {Ω : Type*} [MeasurableSpace Ω] (X : Site → Ω → ℝ)
    (hmeas : ∀ v, Measurable (X v)) (kind : WalkKind) (p q : Site) :
    Measurable (fun ω ↦ walkPrefixExpectation kind (fun v ↦ X v ω) p q) := by
  unfold walkPrefixExpectation
  refine Finset.measurable_fun_sum _ fun word _ ↦ ?_
  by_cases h : position (endpoint p (List.ofFn word)) = position q
  · simp only [ite_eq_left h, prefixWeight_eq_prod_departures]
    exact (Finset.measurable_fun_prod _ fun v _ ↦ hmeas v).const_mul _
  · simp only [ite_eq_right h]
    exact measurable_const

/-- The terminal site has strictly later time than every site used by a contributing
prefix. The independence applies also when the terminal site is on the wall. -/
theorem indepFun_terminal_walkPrefix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ v, Measurable (X v))
    (kind : WalkKind) (p q : Site) :
    X q ⟂ᵢ[μ] (fun ω ↦ walkPrefixExpectation kind (fun v ↦ X v ω) p q) := by
  let earlier : Set Site := {v | time v < time q}
  let finish : Set Site := {q}
  let w (f : earlier → ℝ) (v : Site) : ℝ := if h : v ∈ earlier then f ⟨v, h⟩ else 1
  let F (f : earlier → ℝ) := walkPrefixExpectation kind (w f) p q
  have hw (v : Site) : Measurable (fun f : earlier → ℝ ↦ w f v) := by
    by_cases h : v ∈ earlier
    · simpa only [w, dite_eq_left h] using measurable_pi_apply (⟨v, h⟩ : earlier)
    · simpa only [w, dite_eq_right h] using
        (measurable_const : Measurable (fun _ : earlier → ℝ ↦ (1 : ℝ)))
  have hF : Measurable F := by
    exact measurable_walkPrefix (fun v f ↦ w f v) hw kind p q
  have hdisj : Disjoint finish earlier := by
    refine disjoint_left.2 fun v hv he ↦ ?_
    have hq : v = q := hv
    change time v < time q at he
    exact (lt_irrefl _ (hq ▸ he))
  have hcomp := (hind.indepFun_set finish earlier hdisj hmeas).comp
    (measurable_pi_apply (⟨q, mem_singleton q⟩ : finish)) hF
  have hP : (fun ω ↦ F (fun v ↦ X v ω)) =
      (fun ω ↦ walkPrefixExpectation kind (fun v ↦ X v ω) p q) := by
    funext ω
    unfold F walkPrefixExpectation
    apply Finset.sum_congr rfl
    intro word _
    by_cases h : position (endpoint p (List.ofFn word)) = position q
    · simp only [ite_eq_left h, prefixWeight_eq_prod_departures]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv' : v ∈ (vertices p (List.ofFn word)).dropLast := List.mem_toFinset.mp hv
      have ht := time_lt_of_mem_departures hv'
      have hstart := time_le_of_mem_vertices ((List.dropLast_sublist _).subset hv')
      rw [time_endpoint, List.length_ofFn] at ht
      unfold stepCount at ht
      have hbefore : v ∈ earlier := by change time v < time q; omega
      simp only [w, dite_eq_left hbefore]
    · simp only [ite_eq_right h]
  rw [← hP]
  exact hcomp

/-- Independence of the departure coordinates makes the finite walk prefix square
integrable under site-wise first and second moments. -/
theorem memLp_walkPrefix_of_independent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ v, Measurable (X v))
    (hint : ∀ v, Integrable (X v) μ) (hsq : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ)
    (kind : WalkKind) (p q : Site) :
    MemLp (fun ω ↦ walkPrefixExpectation kind (fun v ↦ X v ω) p q) 2 μ := by
  unfold walkPrefixExpectation
  refine memLp_finsetSum _ fun word _ ↦ ?_
  by_cases h : position (endpoint p (List.ofFn word)) = position q
  · simp only [ite_eq_left h, prefixWeight_eq_prod_departures]
    let S := (vertices p (List.ofFn word)).dropLast.toFinset
    let F (ω : Ω) := ∏ v ∈ S, X v ω
    have hF : Measurable F := Finset.measurable_fun_prod _ fun v _ ↦ hmeas v
    have hF₂ : Integrable (fun ω ↦ F ω ^ 2) μ := by
      simpa only [F, pow_two] using integrable_independent_product_pair X hind hmeas hint hsq S S
    exact ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hF₂).const_mul _
  · simp only [ite_eq_right h]
    exact MemLp.zero

/-- Restoring the independent terminal factor preserves square integrability. -/
theorem memLp_walkPrefix_mul_terminal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ v, Measurable (X v))
    (hint : ∀ v, Integrable (X v) μ) (hsq : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ)
    (kind : WalkKind) (p q : Site) :
    MemLp (fun ω ↦ X q ω * walkPrefixExpectation kind (fun v ↦ X v ω) p q) 2 μ := by
  let P (ω : Ω) := walkPrefixExpectation kind (fun v ↦ X v ω) p q
  have hP := measurable_walkPrefix X hmeas kind p q
  have hPlp := memLp_walkPrefix_of_independent X hind hmeas hint hsq kind p q
  have hP₂ := (memLp_two_iff_integrable_sq hP.aestronglyMeasurable).mp hPlp
  have hPQ := (indepFun_terminal_walkPrefix X hind hmeas kind p q).comp
    (measurable_id.pow_const (2 : ℕ)) (measurable_id.pow_const (2 : ℕ))
  have hi := hPQ.integrable_mul (hsq q) hP₂
  refine (memLp_two_iff_integrable_sq ((hmeas q).mul hP).aestronglyMeasurable).mpr ?_
  change Integrable (fun ω ↦ (X q * P) ω ^ 2) μ
  rw [show (fun ω ↦ (X q * P) ω ^ 2) =
      ((fun x : ℝ ↦ id x ^ 2) ∘ X q) * ((fun x : ℝ ↦ id x ^ 2) ∘ P) by
    funext ω
    simp only [Pi.mul_apply, Function.comp_apply, id_eq, mul_pow]]
  exact hi

end HalfSpaceKPZ.Polymer
