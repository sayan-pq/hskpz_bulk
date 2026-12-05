module

public import HalfSpaceKPZ.Polymer.IntegratedIdentityFromFiniteLaw
public import HalfSpaceKPZ.Polymer.LaplaceLawUniqueness

/-! # The Laplace identity required for the finite Barraquand–Wang specialization -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem measurable_partition_of_measurable_weights {Ω : Type*} [MeasurableSpace Ω]
    (w : Site → Ω → ℝ) (hm : ∀ v, Measurable (w v)) (p q : Site) :
    Measurable (fun ω ↦ partition (fun v ↦ w v ω) p q) := by
  unfold partition
  refine Finset.measurable_fun_sum _ fun u _ ↦ ?_
  split_ifs
  · unfold pathWeight
    let L := vertices p (List.ofFn u)
    change Measurable (fun ω ↦ (L.map (fun v ↦ w v ω)).prod)
    simpa only [List.map_map, Function.comp_def] using
      (List.measurable_fun_prod (L.map w) fun f hf ↦ by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
        exact hm v)
  · exact measurable_const

private theorem partition_nonneg_of_weights {w : Site → ℝ} (hw : ∀ v, 0 ≤ w v) (p q : Site) :
    0 ≤ partition w p q := by
  unfold partition
  apply Finset.sum_nonneg
  intro u _
  split_ifs
  · exact List.prod_nonneg fun z hz ↦ by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
      exact hw v
  · exact le_rfl

theorem measurable_unnormalizedRobinWallTailSum (N : ℕ) (α t x : ℝ) :
    Measurable (unnormalizedRobinWallTailSum N α t x) := by
  unfold unnormalizedRobinWallTailSum
  refine Finset.measurable_fun_sum _ fun k _ ↦ measurable_partition_of_measurable_weights _ (fun v ↦ ?_) _ _
  unfold halfWeights
  split_ifs
  · exact measurable_environment_bulkWeight v
  · exact measurable_environment_boundaryWeight _ _ _
  · exact measurable_const

theorem measurable_unnormalizedExceptionalWallRectangle (N : ℕ) (t x : ℝ) :
    Measurable (unnormalizedExceptionalWallRectangle N t x) := by
  unfold unnormalizedExceptionalWallRectangle
  refine measurable_partition_of_measurable_weights _ (fun v ↦ ?_) _ _
  unfold replaceRowWeights
  split_ifs
  · exact (measurable_pi_apply v.1.toNat).comp measurable_fst
  · exact (measurable_environment_bulkWeight v).comp measurable_snd

theorem ae_unnormalizedRobinWallTailSum_nonneg (N : ℕ) {α : ℝ} (hα : 0 < latticeTheta N + α)
    (t x : ℝ) :
    ∀ᵐ ω ∂environmentLaw (latticeTheta N), 0 ≤ unnormalizedRobinWallTailSum N α t x ω := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  unfold unnormalizedRobinWallTailSum
  refine Finset.sum_nonneg fun k _ ↦ partition_nonneg_of_weights (fun v ↦ ?_) _ _
  unfold halfWeights
  split_ifs
  · exact (hω v).le
  · exact (boundaryWeight_pos hα ω _).le
  · exact le_rfl

theorem ae_unnormalizedExceptionalWallRectangle_nonneg (N : ℕ) (α t x : ℝ) :
    ∀ᵐ z ∂(exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N)),
      0 ≤ unnormalizedExceptionalWallRectangle N t x z := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hrow : ∀ᵐ w ∂exceptionalRowLaw α N, ∀ i, 0 < w i := by
    let a := max 1 (sqrt (N : ℝ) + (α + 1/2))
    let _ := isProbabilityMeasure_inverseGammaMeasure (show 0 < a from
      zero_lt_one.trans_le (le_max_left _ _))
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ inverseGammaMeasure a) i).quasiMeasurePreserving.ae
      (inverseGammaMeasure_ae_pos a)
  have h₁ : ∀ᵐ z ∂(exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N)),
      ∀ i, 0 < z.1 i := Measure.quasiMeasurePreserving_fst.ae hrow
  have h₂ : ∀ᵐ z ∂(exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N)),
      ∀ v, 0 < bulkWeight z.2 v := Measure.quasiMeasurePreserving_snd.ae (ae_bulkWeight_pos hθ)
  filter_upwards [h₁,h₂] with z h₁ h₂
  unfold unnormalizedExceptionalWallRectangle
  refine partition_nonneg_of_weights (fun v ↦ ?_) _ _
  unfold replaceRowWeights
  split_ifs
  · exact (h₁ _).le
  · exact (h₂ _).le

/-- The required finite law is equivalent to the integer-argument Laplace
identity between the two actual unnormalized partition functions. -/
theorem map_robinWallTailSum_eq_exceptionalRectangle_iff_laplace (N : ℕ)
    {α : ℝ} (hα : 0 < latticeTheta N + α) (t x : ℝ) :
    (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
      ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
        (unnormalizedExceptionalWallRectangle N t x) ↔
    ∀ n : ℕ,
      (∫ ω, exp (-(n : ℝ) * unnormalizedRobinWallTailSum N α t x ω)
          ∂environmentLaw (latticeTheta N)) =
      ∫ z, exp (-(n : ℝ) * unnormalizedExceptionalWallRectangle N t x z)
          ∂(exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N)) := by
  let μ := environmentLaw (latticeTheta N)
  let ν := (exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))
  let S := unnormalizedRobinWallTailSum N α t x
  let Z := unnormalizedExceptionalWallRectangle N t x
  have mS := measurable_unnormalizedRobinWallTailSum N α t x
  have mZ := measurable_unnormalizedExceptionalWallRectangle N t x
  refine ⟨?_, fun h ↦ map_eq_of_integral_exp_neg_natMul mS.aemeasurable mZ.aemeasurable
    (ae_unnormalizedRobinWallTailSum_nonneg N hα t x)
    (ae_unnormalizedExceptionalWallRectangle_nonneg N α t x) h⟩
  intro h n
  have mf : Measurable (fun u : ℝ ↦ exp (-(n : ℝ) * u)) :=
    (measurable_id.const_mul _).exp
  change (∫ ω, exp (-(n : ℝ) * S ω) ∂μ) = ∫ z, exp (-(n : ℝ) * Z z) ∂ν
  rw [← integral_map mS.aemeasurable mf.aestronglyMeasurable,
    ← integral_map mZ.aemeasurable mf.aestronglyMeasurable, h]

end HalfSpaceKPZ.Polymer
