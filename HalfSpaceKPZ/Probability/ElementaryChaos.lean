module

public import HalfSpaceKPZ.Probability.GaussianField
public import Mathlib.Probability.Independence.Integration

/-! # Elementary time-ordered white-noise integrals

An elementary tensor on disjoint time slabs is represented by a product of
white-noise coordinates. These inner products are the starting point for extension
from finite sums of elementary tensors.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ProbabilityTheory

namespace HalfSpaceKPZ

variable {J : Type*} [Fintype J] {S : J → Set (ℝ × ℝ)}

/-- Product of noise integrals for one test function per slab. -/
@[expose] noncomputable def elementaryWiener (f : ∀ j, SupportedTests (S j))
    (ω : NoiseTests → ℝ) : ℝ :=
  ∏ j, ω (f j).val

private theorem measurable_elementaryWiener (f : ∀ j, SupportedTests (S j)) :
    Measurable (elementaryWiener f) := by
  unfold elementaryWiener
  exact Finset.univ.measurable_fun_prod fun j _ ↦ measurable_pi_apply (f j).val

omit [Fintype J] in
private theorem iIndepFun_whiteNoise_eval (f : ∀ j, SupportedTests (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    iIndepFun (fun j (ω : NoiseTests → ℝ) ↦ ω (f j).val) whiteNoiseLaw :=
  (iIndepFun_whiteNoise_of_disjoint S hS).comp (fun j x ↦ x (f j))
    (fun j ↦ measurable_pi_apply (f j))

/-- All products of positive order over independent slabs have zero mean. -/
theorem integral_elementaryWiener [Nonempty J] (f : ∀ j, SupportedTests (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    ∫ ω, elementaryWiener f ω ∂whiteNoiseLaw = 0 := by
  unfold elementaryWiener
  rw [(iIndepFun_whiteNoise_eval f hS).integral_fun_prod_eq_prod_integral
    (fun j ↦ (measurable_pi_apply (f j).val).aestronglyMeasurable)]
  classical
  let j := Classical.choice ‹Nonempty J›
  exact Finset.prod_eq_zero (Finset.mem_univ j) (GaussianField.integral_coordinate id (f j).val)

private theorem integral_whiteNoise_mul (f g : NoiseTests) :
    ∫ ω, ω f * ω g ∂whiteNoiseLaw = ⟪f, g⟫_ℝ := by
  have h := GaussianField.covariance_coordinate (id : NoiseTests → NoiseTests) f g
  rwa [covariance_eq_sub (GaussianField.memLp_coordinate id f)
    (GaussianField.memLp_coordinate id g), GaussianField.integral_coordinate, zero_mul, sub_zero]
    at h

/-- Inner product formula for two elementary tensor integrals using the same disjoint slabs.
The two tests within each slab can be correlated. -/
theorem integral_elementaryWiener_mul (f g : ∀ j, SupportedTests (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    (∫ ω, elementaryWiener f ω * elementaryWiener g ω ∂whiteNoiseLaw) =
      ∏ j, ⟪(f j).val, (g j).val⟫_ℝ := by
  have hindep : iIndepFun (fun j (ω : NoiseTests → ℝ) ↦ ω (f j).val * ω (g j).val)
      whiteNoiseLaw :=
    (iIndepFun_whiteNoise_of_disjoint S hS).comp (fun j x ↦ x (f j) * x (g j))
      (fun j ↦ (measurable_pi_apply (f j)).mul (measurable_pi_apply (g j)))
  simp only [elementaryWiener, ← Finset.prod_mul_distrib]
  rw [hindep.integral_fun_prod_eq_prod_integral (fun j ↦
    ((measurable_pi_apply (f j).val).mul (measurable_pi_apply (g j).val)).aestronglyMeasurable)]
  simp only [integral_whiteNoise_mul]

/-- An elementary time-ordered integral has a representative in `L²`. -/
theorem memLp_elementaryWiener (f : ∀ j, SupportedTests (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    MemLp (elementaryWiener f) 2 whiteNoiseLaw := by
  let X (j : J) (ω : NoiseTests → ℝ) := (ω (f j).val) ^ 2
  have hm (j : J) : Measurable (X j) := (measurable_pi_apply (f j).val).pow_const 2
  have hindep : iIndepFun X whiteNoiseLaw :=
    (iIndepFun_whiteNoise_eval f hS).comp (fun _ (z : ℝ) ↦ z ^ 2) (fun _ ↦ by fun_prop)
  have hint (j : J) : Integrable (X j) whiteNoiseLaw :=
    (GaussianField.memLp_coordinate id (f j).val).integrable_sq
  have hprod (s : Finset J) : Integrable (fun ω ↦ ∏ j ∈ s, X j ω) whiteNoiseLaw := by
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.prod_empty] using integrable_const (1 : ℝ)
    | cons j s hj ih =>
      simp only [Finset.prod_cons, ← Finset.prod_apply]
      have hEq : (∏ i ∈ s, X i) = (fun ω ↦ ∏ i ∈ s, X i ω) := by
        funext ω
        simp only [Finset.prod_apply]
      rw [← hEq] at ih
      exact (hindep.indepFun_finsetProd_of_notMem hm hj).symm.integrable_mul (hint j) ih
  refine (memLp_two_iff_integrable_sq (measurable_elementaryWiener f).aestronglyMeasurable).2 ?_
  simpa only [elementaryWiener, Finset.prod_pow, X] using hprod Finset.univ

/-- The `L²` element of the elementary time-ordered integral. -/
noncomputable def elementaryWienerL2 (f : ∀ j, SupportedTests (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) : Lp ℝ 2 whiteNoiseLaw :=
  (memLp_elementaryWiener f hS).toLp (elementaryWiener f)

theorem coeFn_elementaryWienerL2 (f : ∀ j, SupportedTests (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    ⇑(elementaryWienerL2 f hS) =ᵐ[whiteNoiseLaw] elementaryWiener f :=
  (memLp_elementaryWiener f hS).coeFn_toLp

/-- The Hilbert-space inner product factors into the test function inner products. -/
theorem inner_elementaryWienerL2 (f g : ∀ j, SupportedTests (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    ⟪elementaryWienerL2 f hS, elementaryWienerL2 g hS⟫_ℝ =
      ∏ j, ⟪(f j).val, (g j).val⟫_ℝ := by
  rw [L2.inner_def, ← integral_elementaryWiener_mul f g hS]
  apply integral_congr_ae
  filter_upwards [(memLp_elementaryWiener f hS).coeFn_toLp,
    (memLp_elementaryWiener g hS).coeFn_toLp] with ω hf hg
  change ⟪(elementaryWienerL2 f hS) ω, (elementaryWienerL2 g hS) ω⟫_ℝ = _
  rw [show elementaryWienerL2 f hS ω = elementaryWiener f ω from hf,
    show elementaryWienerL2 g hS ω = elementaryWiener g ω from hg, Real.inner_apply, mul_comm]

omit [Fintype J] in
/-- Products using different subsets of a common family of disjoint slabs are orthogonal.
The linear factors on each selected slab can differ across the two products. -/
theorem integral_mul_finset_whiteNoise_eq_zero [DecidableEq J] (A B : Finset J)
    (hne : A ≠ B) (f g : ∀ j, SupportedTests (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    (∫ ω, (∏ j ∈ A, ω (f j).val) * (∏ j ∈ B, ω (g j).val) ∂whiteNoiseLaw) = 0 := by
  let F (j : J) (z : SupportedTests (S j) → ℝ) : ℝ := if j ∈ A then z (f j) else 1
  let G (j : J) (z : SupportedTests (S j) → ℝ) : ℝ := if j ∈ B then z (g j) else 1
  let H (j : J) (ω : NoiseTests → ℝ) : ℝ :=
    F j (fun f ↦ ω f.val) * G j (fun g ↦ ω g.val)
  have hF (j : J) : Measurable (F j) := by
    by_cases h : j ∈ A
    · simpa only [F, ite_eq_left h] using measurable_pi_apply (f j)
    · simpa only [F, ite_eq_right h] using (measurable_const :
        Measurable (fun _ : SupportedTests (S j) → ℝ ↦ (1 : ℝ)))
  have hG (j : J) : Measurable (G j) := by
    by_cases h : j ∈ B
    · simpa only [G, ite_eq_left h] using measurable_pi_apply (g j)
    · simpa only [G, ite_eq_right h] using (measurable_const :
        Measurable (fun _ : SupportedTests (S j) → ℝ ↦ (1 : ℝ)))
  have hH : iIndepFun H whiteNoiseLaw :=
    (iIndepFun_whiteNoise_of_disjoint S hS).comp (fun j z ↦ F j z * G j z)
      (fun j ↦ (hF j).mul (hG j))
  have hm (j : J) : Measurable (H j) := by
    have hEval : Measurable (fun (ω : NoiseTests → ℝ) (f : SupportedTests (S j)) ↦ ω f.val) :=
      Measurable.of_eval fun f ↦ measurable_pi_apply f.val
    exact ((hF j).comp hEval).mul ((hG j).comp hEval)
  let U := A ∪ B
  have hdouble (ω : NoiseTests → ℝ) :
      (∏ j ∈ A, ω (f j).val) * (∏ j ∈ B, ω (g j).val) = ∏ j : U, H j ω := by
    rw [Finset.prod_coe_sort U (fun j ↦ H j ω)]
    simp only [H, F, G, Finset.prod_mul_distrib, Finset.prod_ite_mem]
    rw [Finset.inter_eq_right.mpr (Finset.subset_union_left : A ⊆ U),
      Finset.inter_eq_right.mpr (Finset.subset_union_right : B ⊆ U)]
  simp_rw [hdouble]
  rw [(iIndepFun.precomp Subtype.val_injective hH).integral_fun_prod_eq_prod_integral
    (fun j : U ↦ (hm j).aestronglyMeasurable)]
  obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ A ↔ j ∈ B) := by
    by_contra! h
    exact hne (Finset.ext h)
  by_cases hjA : j ∈ A
  · have hjB : j ∉ B := fun hjB ↦ hj ⟨fun _ ↦ hjB, fun _ ↦ hjA⟩
    let jU : U := ⟨j, Finset.mem_union_left _ hjA⟩
    apply Finset.prod_eq_zero (Finset.mem_univ jU)
    change ∫ ω, H j ω ∂whiteNoiseLaw = 0
    simp only [H, F, G, ite_eq_left hjA, ite_eq_right hjB, mul_one]
    exact GaussianField.integral_coordinate id (f j).val
  · have hjB : j ∈ B := by
      by_contra h
      exact hj ⟨fun h' ↦ (hjA h').elim, fun h' ↦ (h h').elim⟩
    let jU : U := ⟨j, Finset.mem_union_right _ hjB⟩
    apply Finset.prod_eq_zero (Finset.mem_univ jU)
    change ∫ ω, H j ω ∂whiteNoiseLaw = 0
    simp only [H, F, G, ite_eq_right hjA, ite_eq_left hjB, one_mul]
    exact GaussianField.integral_coordinate id (g j).val

end HalfSpaceKPZ
