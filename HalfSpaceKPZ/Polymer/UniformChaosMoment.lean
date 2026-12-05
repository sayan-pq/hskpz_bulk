module

public import HalfSpaceKPZ.Polymer.DiscreteChaos
public import HalfSpaceKPZ.Probability.CenteredPolynomialMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Uniform even moment bounds for discrete polymer chaoses -/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A measurable real random variable with a finite absolute moment belongs
to the corresponding finite-exponent Lp space. -/
theorem memLp_of_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {p : ℕ} (hp : p ≠ 0)
    (h : Integrable (fun x ↦ |f x|^p) μ) : MemLp f (p:ℝ≥0∞) μ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by exact_mod_cast hp) (by simp) hf.aestronglyMeasurable]
  have hfinite := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (fun x ↦ pow_nonneg (abs_nonneg (f x)) p))).mp h.hasFiniteIntegral
  simpa only [ENNReal.toReal_natCast,ENNReal.rpow_natCast,← ofReal_norm,Real.norm_eq_abs,
    ENNReal.ofReal_pow (abs_nonneg _)] using hfinite

/-- A product on a finite set of independent sites inherits their moment. -/
theorem memLp_independent_finsetProd_nat {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (p : ℕ) (hp : p ≠ 0)
    (hI : ∀ i, Integrable (fun x ↦ |X i x|^p) μ) (S : Finset ι) :
    MemLp (fun x ↦ ∏ i ∈ S, X i x) (p:ℝ≥0∞) μ := by
  let Y (i : ι) (x : Ω) := |X i x|^p
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (continuous_abs.measurable.comp (hX i)).pow_const p
  have hindY : iIndepFun Y μ := hind.comp (fun _ z ↦ |z|^p) (fun _ ↦ by fun_prop)
  apply memLp_of_integrable_abs_pow (Finset.measurable_prod _ (fun i _ ↦ hX i)) hp
  simpa only [abs_prod, prod_pow, Y] using integrable_independent_finsetProd Y hindY hY hI S

/-- Finite multilinear polynomials inherit the moment of the independent
variables that appear in them. -/
theorem memLp_discreteChaos_nat {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (p : ℕ) (hp : p ≠ 0)
    (hI : ∀ i, Integrable (fun x ↦ |X i x|^p) μ) (U : Finset (Finset ι)) (a : Finset ι → ℝ) :
    MemLp (discreteChaos X U a) (p:ℝ≥0∞) μ := by
  apply memLp_finsetSum
  intro S _
  exact (memLp_independent_finsetProd_nat X hX hind p hp hI S).const_mul _

private theorem discreteChaos_measurable {ι Ω : Type*} [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (U : Finset (Finset ι)) (a : Finset ι → ℝ) : Measurable (discreteChaos X U a) :=
  Finset.measurable_sum _ fun S _ ↦ (Finset.measurable_prod S fun i _ ↦ hX i).const_mul _

private theorem sum_powerset_insert {ι E : Type*} [DecidableEq ι] [AddCommMonoid E]
    {U : Finset ι} {i : ι} (hi : i ∉ U) (f : Finset ι → E) :
    ∑ S ∈ (insert i U).powerset, f S =
      (∑ S ∈ U.powerset, f S)+(∑ S ∈ U.powerset, f (insert i S)) := by
  rw [powerset_insert, sum_union]
  · congr 1
    apply sum_image
    intro S hS T hT hEq
    have hSi := notMem_of_mem_powerset_of_notMem hS hi
    have hTi := notMem_of_mem_powerset_of_notMem hT hi
    simpa only [erase_insert hSi,erase_insert hTi] using congrArg (fun V : Finset ι ↦ V.erase i) hEq
  · refine disjoint_left.mpr fun S hS hI ↦ notMem_of_mem_powerset_of_notMem hS hi ?_
    obtain ⟨T, _, rfl⟩ := mem_image.mp hI
    exact mem_insert_self _ _

private theorem indepFun_discreteChaos_pair_of_notMem {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {U : Finset ι} {i : ι} (hi : i ∉ U) (a b : Finset ι → ℝ) :
    IndepFun (fun x ↦ (discreteChaos X U.powerset a x,discreteChaos X U.powerset b x)) (X i) μ := by
  let ext (j : ι) (y : U → ℝ) := if h : j ∈ U then y ⟨j,h⟩ else 0
  have hext (j : ι) : Measurable (ext j) := by
    by_cases h : j ∈ U
    · simpa only [ext,dite_eq_left h] using measurable_pi_apply (⟨j,h⟩ : U)
    · simpa only [ext,dite_eq_right h] using (measurable_const : Measurable (fun _ : U → ℝ ↦ (0:ℝ)))
  let eval (c : Finset ι → ℝ) (y : U → ℝ) := discreteChaos ext U.powerset c y
  have heval (c : Finset ι → ℝ) : Measurable (eval c) := discreteChaos_measurable ext hext _ _
  have hEq (c : Finset ι → ℝ) (x : Ω) : eval c (fun j ↦ X j x) = discreteChaos X U.powerset c x := by
    apply sum_congr rfl
    intro S hS
    congr 1
    exact prod_congr rfl fun j hj ↦ dite_eq_left (mem_powerset.mp hS hj)
  have hdisj : Disjoint U ({i} : Finset ι) := by simpa using hi
  have h := (hind.indepFun_finset U {i} hdisj hX).comp
    ((heval a).prodMk (heval b)) (measurable_pi_apply (⟨i,mem_singleton_self i⟩ : ({i} : Finset ι)))
  convert h using 1
  · funext x
    exact (Prod.ext (hEq a x) (hEq b x)).symm
  · rfl

/-- The square of the L^(2p) norm of a finite multilinear chaos is bounded
by a weighted square sum of its coefficients, with one factor of the scalar
moment constant per marked site. -/
theorem lpNorm_discreteChaos_sq_le {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hMean : ∀ i, ∫ x, X i x ∂μ = 0) (p : ℕ) (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (hI : ∀ i, Integrable (fun x ↦ |X i x|^(2*p)) μ)
    (hM : ∀ i, (∫ x, |X i x|^(2*p) ∂μ) ≤ C)
    (U : Finset ι) (a : Finset ι → ℝ) :
    lpNorm (fun x ↦ discreteChaos X U.powerset a x ^ 2) (p:ℝ≥0∞) μ ≤
      ∑ S ∈ U.powerset, ((1+C)*2^(2*p))^S.card * (a S)^2 := by
  have := hind.isProbabilityMeasure
  let K : ℝ := (1+C)*2^(2*p)
  have hK : 0 ≤ K := by unfold K; positivity
  have hp₀ : p ≠ 0 := by omega
  have hp₂ : 2*p ≠ 0 := by omega
  have hLp (V : Finset ι) (c : Finset ι → ℝ) :
      MemLp (fun x ↦ discreteChaos X V.powerset c x ^ 2) (p:ℝ≥0∞) μ := by
    have h := memLp_discreteChaos_nat X hX hind (2*p) hp₂ hI V.powerset c
    apply memLp_of_integrable_abs_pow ((discreteChaos_measurable X hX _ _).pow_const _) hp₀
    simpa only [abs_pow,← pow_mul,Real.norm_eq_abs] using h.integrable_norm_pow'
  have hPow (V : Finset ι) (c : Finset ι → ℝ) :
      Integrable (fun x ↦ discreteChaos X V.powerset c x ^ (2*p)) μ := by
    have h := (hLp V c).integrable_norm_pow'
    simpa only [Real.norm_of_nonneg (sq_nonneg _),← pow_mul] using h
  induction U using Finset.induction_on generalizing a with
  | empty =>
    have hp' : (p:ℝ≥0∞) ≠ 0 := by exact_mod_cast hp₀
    simp [discreteChaos,lpNorm_const hp' (IsProbabilityMeasure.ne_zero μ),
      Real.norm_of_nonneg (sq_nonneg _)]
  | insert i U hi ih =>
    let b (S : Finset ι) := a (insert i S)
    let A := discreteChaos X U.powerset a
    let B := discreteChaos X U.powerset b
    have hSplit (x : Ω) : discreteChaos X (insert i U).powerset a x = A x+B x*X i x := by
      unfold discreteChaos
      rw [sum_powerset_insert hi]
      congr 1
      unfold B discreteChaos
      rw [sum_mul]
      exact sum_congr rfl fun S hS ↦ by
        rw [prod_insert (notMem_of_mem_powerset_of_notMem hS hi)]
        unfold b
        ring
    have hIS : Integrable (fun x ↦ (A x+B x*X i x)^(2*p)) μ := by
      simp_rw [← hSplit]
      exact hPow (insert i U) a
    simp_rw [hSplit]
    refine (lpNorm_sq_add_mul_centered_le p hp A B (X i)
      (discreteChaos_measurable X hX _ _) (discreteChaos_measurable X hX _ _) (hX i)
      (indepFun_discreteChaos_pair_of_notMem X hX hind hi a b) (hMean i) hC (hM i) (hI i)
      (hLp U a) (hLp U b) hIS).trans ?_
    change lpNorm (fun x ↦ A x^2) (p:ℝ≥0∞) μ + K*lpNorm (fun x ↦ B x^2) (p:ℝ≥0∞) μ ≤ _
    refine (add_le_add (ih a) (mul_le_mul_of_nonneg_left (ih b) hK)).trans_eq ?_
    rw [sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun S hS ↦ by
      rw [card_insert_of_notMem (notMem_of_mem_powerset_of_notMem hS hi),pow_succ]
      unfold b
      ring

/-- The moment bound also applies to a chaos supported on a subfamily of the
possible marked-site sets. -/
theorem lpNorm_discreteChaos_sq_le_of_subset {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hMean : ∀ i, ∫ x, X i x ∂μ = 0) (p : ℕ) (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (hI : ∀ i, Integrable (fun x ↦ |X i x|^(2*p)) μ)
    (hM : ∀ i, (∫ x, |X i x|^(2*p) ∂μ) ≤ C)
    (U : Finset ι) (S : Finset (Finset ι)) (hS : S ⊆ U.powerset) (a : Finset ι → ℝ) :
    lpNorm (fun x ↦ discreteChaos X S a x ^ 2) (p:ℝ≥0∞) μ ≤
      ∑ V ∈ S, ((1+C)*2^(2*p))^V.card * (a V)^2 := by
  let a₀ (V : Finset ι) := if V ∈ S then a V else 0
  have hEq (x : Ω) : discreteChaos X U.powerset a₀ x = discreteChaos X S a x := by
    unfold discreteChaos
    rw [← Finset.sum_subset hS]
    · exact Finset.sum_congr rfl fun V hV ↦ by simp [a₀,hV]
    · intro V _ hV
      simp [a₀,hV]
  rw [← show (fun x ↦ discreteChaos X U.powerset a₀ x ^ 2) =
    (fun x ↦ discreteChaos X S a x ^ 2) from funext (fun x ↦ congrArg (· ^ 2) (hEq x))]
  refine (lpNorm_discreteChaos_sq_le X hX hind hMean p hp hC hI hM U a₀).trans_eq ?_
  rw [← Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun V hV ↦ by simp [a₀,hV]
  · intro V _ hV
    simp [a₀,hV]

end HalfSpaceKPZ.Polymer
