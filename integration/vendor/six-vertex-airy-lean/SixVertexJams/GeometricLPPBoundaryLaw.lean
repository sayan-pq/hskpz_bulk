import SixVertexJams.GeometricRectangleProduct
import SixVertexJams.ProbeDonsker

/-!
# Independent boundary and bulk coordinates in the passage rectangle
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory Probe Brownian
open scoped ENNReal Topology

noncomputable section

private theorem stepNormalizer_unitWeights (W : Weights) (hW : W.c = W.b)
    {lam : ℝ} (hlam : 0 < lam) :
    (stepNormalizer W lam)⁻¹ = 1 - Real.exp (-lam) := by
  have hE : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
  rw [stepNormalizer, hW, div_self W.b_pos.ne', one_pow, Real.exp_neg]
  field_simp [hE.ne', Real.exp_ne_zero lam]
  <;> ring

theorem stepMass_eq_geometric (W : Weights) (hW : W.c = W.b) {lam : ℝ}
    (hlam : 0 < lam) (k : ℕ) :
    stepMass W lam k = (1 - Real.exp (-lam)) * Real.exp (-lam) ^ k := by
  have hA : activeStepProbability W lam = Real.exp (-lam) := by
    unfold activeStepProbability
    rw [stepNormalizer_unitWeights W hW hlam, sub_sub_cancel]
  cases k
  · simp [stepMass_zero_eq_one_sub_active W hlam, hA]
  · rw [stepMass_succ_eq_active_mul_geometric W hlam, hA, pow_succ]
    ring

theorem geometricLaw_eq_probe (W : Weights) (hW : W.c = W.b)
    {lam : ℝ} (hlam : 0 < lam) :
    geometricLaw (ENNReal.ofReal (Real.exp (-lam))) = (stepPMF W hlam).toMeasure := by
  apply Measure.ext_of_singleton
  intro k
  have hE : Real.exp (-lam) ≤ 1 := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlam.le))
  rw [geometricLaw_apply_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    stepPMF_apply, stepMass_eq_geometric W hW hlam, geometricWeight,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _),
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (sub_nonneg.mpr hE)]

theorem geometricVectorLaw_eq_probe (W : Weights) (hW : W.c = W.b)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    geometricVectorLaw n (ENNReal.ofReal (Real.exp (-lam))) = probeProductMeasure W hlam n := by
  simp only [geometricVectorLaw, probeProductMeasure, geometricLaw_eq_probe W hW hlam]

def scaledGeometricBoundaryLaw (W : Weights) (hW : W.c = W.b)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ProbabilityMeasure UnitPath :=
  ⟨(geometricVectorLaw n (ENNReal.ofReal (Real.exp (-lam)))).map
    (scaledProbePath W lam),
    by rw [geometricVectorLaw_eq_probe W hW hlam]
       exact Measure.isProbabilityMeasure_map (measurable_scaledProbePath W lam n).aemeasurable⟩

/-- Donsker convergence of geometric walks with varying success parameter,
expressed through the same variance normalization as the probe. -/
theorem tendsto_scaledGeometricBoundaryLaw (W : Weights) (hW : W.c = W.b)
    {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n : ℕ → ℕ) (hlam : ∀ j, 0 < lam j)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => scaledGeometricBoundaryLaw W hW (hlam j) (n j)) atTop (𝓝 brownianUnitLaw) := by
  apply (tendsto_scaledProbePathLaw W hK hPos lam n hlam hLam hn).congr
  intro j
  apply Subtype.ext
  exact congrArg (fun μ : Measure (Fin (n j) → ℕ) => μ.map (scaledProbePath W (lam j)))
    (geometricVectorLaw_eq_probe W hW (hlam j) (n j)).symm

end

end SixVertexJams.GeometricLPP
