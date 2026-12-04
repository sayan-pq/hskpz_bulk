module

public import HalfSpaceKPZ.Probability.ElementaryChaos
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.Positivity

/-! # The Wiener integral on the closed span of products on disjoint slabs -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace HalfSpaceKPZ

section Gram

variable {I H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem inner_linearCombination_eq {u : I → H} {v : I → K}
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) (a b : I →₀ ℝ) :
    ⟪Finsupp.linearCombination ℝ u a, Finsupp.linearCombination ℝ u b⟫_ℝ =
    ⟪Finsupp.linearCombination ℝ v a, Finsupp.linearCombination ℝ v b⟫_ℝ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, h]

private theorem norm_linearCombination_eq {u : I → H} {v : I → K}
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) (a : I →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ u a‖ = ‖Finsupp.linearCombination ℝ v a‖ := by
  have hsq := inner_linearCombination_eq h a a
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem ker_linearCombination_le {u : I → H} {v : I → K}
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    LinearMap.ker (Finsupp.linearCombination ℝ u) ≤ LinearMap.ker (Finsupp.linearCombination ℝ v) := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  exact norm_eq_zero.mp ((norm_linearCombination_eq h a).symm.trans (ha ▸ norm_zero))

/-- Matching Gram inner products determine a linear isometry on the span of the
generators, even when finite linear combinations have several representations. -/
noncomputable def gramSpanIsometry {u : I → H} {v : I → K}
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    LinearMap.range (Finsupp.linearCombination ℝ u) →ₗᵢ[ℝ] K where
  toLinearMap := ((LinearMap.ker (Finsupp.linearCombination ℝ u)).liftQ
    (Finsupp.linearCombination ℝ v) (ker_linearCombination_le h)).comp
      (Finsupp.linearCombination ℝ u).quotKerEquivRange.symm.toLinearMap
  norm_map' := by
    rintro ⟨x, ⟨a, rfl⟩⟩
    let U := Finsupp.linearCombination ℝ u
    let V := Finsupp.linearCombination ℝ v
    have ha : U a ∈ LinearMap.range U := ⟨a, rfl⟩
    change ‖(LinearMap.ker U).liftQ V (ker_linearCombination_le h)
      (U.quotKerEquivRange.symm ⟨U a, ha⟩)‖ = ‖U a‖
    rw [U.quotKerEquivRange_symm_apply_image a ha]
    exact (norm_linearCombination_eq h a).symm

theorem gramSpanIsometry_apply_linearCombination {u : I → H} {v : I → K}
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) (a : I →₀ ℝ) :
    gramSpanIsometry h ((Finsupp.linearCombination ℝ u).rangeRestrict a) =
      Finsupp.linearCombination ℝ v a := by
  let U := Finsupp.linearCombination ℝ u
  let V := Finsupp.linearCombination ℝ v
  have ha : U a ∈ LinearMap.range U := ⟨a, rfl⟩
  change (LinearMap.ker U).liftQ V (ker_linearCombination_le h)
    (U.quotKerEquivRange.symm ⟨U a, ha⟩) = V a
  rw [U.quotKerEquivRange_symm_apply_image a ha]
  rfl

end Gram

variable {J : Type*} [Fintype J] {S : J → Set (ℝ × ℝ)}

/-- An elementary spatial product in the deterministic `L²` of a finite product space. -/
noncomputable def slabTensor (f : ∀ j, SupportedTests (S j)) :
    Lp ℝ 2 (volume : Measure (J → ℝ × ℝ)) := by
  let F (z : J → ℝ × ℝ) := ∏ j, (f j).val (z j)
  have hm : Measurable F := Finset.univ.measurable_fun_prod fun j _ ↦
    (Lp.stronglyMeasurable (f j).val).measurable.comp (measurable_pi_apply j)
  have h₂ : MemLp F 2 volume := by
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    change Integrable (fun z ↦ (∏ j, (f j).val (z j)) ^ 2)
      (Measure.pi fun _ : J ↦ (volume : Measure (ℝ × ℝ)))
    simp only [← Finset.prod_pow]
    exact Integrable.fintype_prod fun j ↦ (Lp.memLp (f j).val).integrable_sq
  exact h₂.toLp F

theorem coeFn_slabTensor (f : ∀ j, SupportedTests (S j)) :
    ⇑(slabTensor f) =ᵐ[volume] (fun z ↦ ∏ j, (f j).val (z j)) := by
  unfold slabTensor
  exact MemLp.coeFn_toLp _

/-- The deterministic `L²` inner product factors into the inner products of the tests. -/
theorem inner_slabTensor {T : J → Set (ℝ × ℝ)}
    (f : ∀ j, SupportedTests (S j)) (g : ∀ j, SupportedTests (T j)) :
    ⟪slabTensor f, slabTensor g⟫_ℝ = ∏ j, ⟪(f j).val, (g j).val⟫_ℝ := by
  rw [L2.inner_def]
  calc
    _ = ∫ z : J → ℝ × ℝ, ∏ j, ⟪(f j).val (z j), (g j).val (z j)⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [coeFn_slabTensor f, coeFn_slabTensor g] with z hf hg
      change ⟪slabTensor f z, slabTensor g z⟫_ℝ = _
      rw [hf, hg]
      simp only [Real.inner_apply, Finset.prod_mul_distrib]
    _ = _ := by
      simpa only [L2.inner_def] using
        (integral_fintype_prod_volume_eq_prod (fun j (z : ℝ × ℝ) ↦ ⟪(f j).val z, (g j).val z⟫_ℝ))

/-- The deterministic span of elementary products associated with the specified slabs. -/
@[expose] noncomputable def slabTensorSpan (S : J → Set (ℝ × ℝ)) : Submodule ℝ
    (Lp ℝ 2 (volume : Measure (J → ℝ × ℝ))) :=
  LinearMap.range (Finsupp.linearCombination ℝ (slabTensor (S := S)))

/-- Integrate any finite linear combination of elementary products on the same disjoint slabs. -/
noncomputable def slabWienerIntegral (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    slabTensorSpan S →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  gramSpanIsometry fun f g ↦ (inner_slabTensor f g).trans (inner_elementaryWienerL2 f g hS).symm

/-- Integrating a finite sum in the span integrates each product with its given coefficient. -/
theorem slabWienerIntegral_linearCombination (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (a : (∀ j, SupportedTests (S j)) →₀ ℝ) :
    slabWienerIntegral hS ((Finsupp.linearCombination ℝ (slabTensor (S := S))).rangeRestrict a) =
      Finsupp.linearCombination ℝ (fun f ↦ elementaryWienerL2 f hS) a :=
  gramSpanIsometry_apply_linearCombination _ a

private theorem denseRange_slabTensorSpan_inclusion (S : J → Set (ℝ × ℝ)) :
    DenseRange (Submodule.inclusion (slabTensorSpan S).le_topologicalClosure) := by
  change DenseRange (Set.inclusion (slabTensorSpan S).le_topologicalClosure)
  exact (denseRange_inclusion_iff (slabTensorSpan S).le_topologicalClosure).2 subset_rfl

/-- The isometric extension to `L²` limits of the elementary slab products. -/
noncomputable def slabWienerIntegralClosure (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    (slabTensorSpan S).topologicalClosure →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  (slabWienerIntegral hS).toLinearMap.extendOfIsometry (denseRange_slabTensorSpan_inclusion S)
    fun x ↦ (slabWienerIntegral hS).norm_map x

theorem slabWienerIntegralClosure_inclusion (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (f : slabTensorSpan S) :
    slabWienerIntegralClosure hS (Submodule.inclusion (slabTensorSpan S).le_topologicalClosure f) =
      slabWienerIntegral hS f :=
  LinearMap.extendOfIsometry_eq _ _ _ _

end HalfSpaceKPZ
