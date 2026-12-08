import SixVertexJams.UniformWeakLowerTail
import SixVertexJams.GeometricMeshMarginals
import SixVertexJams.GeometricLPPExitEnvelope

/-! # Uniform lower tightness of small rectangular continuations -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

def centeredRectangularBulkProbability (q s : ℝ) (M N : ℕ) {d : ℝ≥0∞}
    (hd : d < 1) : ProbabilityMeasure ℝ :=
  ⟨centeredRectangularBulkLaw q s M N d, by
    letI := isProbabilityMeasure_geometricBulkLaw M N hd
    exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- Identify the continuation quantile from ordinary one-point weak
precompactness throughout a single characteristic-width interval. -/
theorem exists_eventually_lowerContinuation_of_subsequences
    (q : ℝ) (hd : ENNReal.ofReal q * ENNReal.ofReal q < 1) (L : ℕ → ℕ)
    (hSubseq : ∀ n k : ℕ → ℕ, Tendsto n atTop atTop → (∀ j, k j ≤ L (n j)) →
      ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure ℝ), Tendsto φ atTop atTop ∧
        Tendsto (fun i => centeredRectangularBulkProbability q (exitFluctuationUnit (n (φ i)))
          (n (φ i)+k (φ i)+1) (n (φ i)+1) hd) atTop (𝓝 ν))
    {p : ℝ≥0∞} (hp : p < 1) :
    ∃ A ≥ 0, ∀ᶠ n in atTop, lowerContinuation q n (L n) (A * exitFluctuationUnit n) p := by
  let F (n k : ℕ) := centeredRectangularBulkProbability q (exitFluctuationUnit n) (n+k+1) (n+1) hd
  let D (n : ℕ) : Set ℕ := Iic (L n)
  obtain ⟨A,hA,hCut⟩ := SixVertexJams.exists_eventually_uniform_lower_of_weak_subsequences F D hSubseq hp
  refine ⟨A,hA,?_⟩
  filter_upwards [hCut] with n hn
  intro k hk
  have h := hn k hk
  change p ≤ centeredRectangularBulkLaw q (exitFluctuationUnit n) (n+k+1) (n+1)
    (ENNReal.ofReal q * ENNReal.ofReal q) (Ici (-A)) at h
  rw [centeredRectangularBulkLaw, Measure.map_apply (measurable_of_countable _) measurableSet_Ici] at h
  have he : (centeredRectangularBulk q (exitFluctuationUnit n) :
      (Fin (n+1) → Fin (n+k+1) → ℕ) → ℝ) ⁻¹' Ici (-A) =
      {w | -(A * exitFluctuationUnit n) ≤ (interiorHeight (gridWeight w) (n+k) n : ℝ) -
        ((n+k+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0} := by
    ext w
    have hS : 0 < exitFluctuationUnit n := zero_lt_one.trans_le (exitFluctuationUnit_one_le n)
    change -A ≤ _ / exitFluctuationUnit n ↔ _
    rw [le_div_iff₀ hS, geometricMean, Real.exp_zero, mul_one]
    simp only [Nat.add_sub_cancel, neg_mul, geometricBoundaryMean, mem_setOf_eq]
  rwa [he] at h

end

end SixVertexJams.GeometricLPP
