import AggarwalHuang.AiryRayIntegral

/-!
# The Airy integral on every positive vertical line
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set SixVertexJams.Airy
open scoped ComplexConjugate Interval Topology

noncomputable section

theorem integral_airyVertical_eq_ai (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ v : ℝ, airyVertical x c v) = (2*Real.pi*ai x:ℝ) := by
  rw [integral_airyVertical_eq x hc one_pos]
  let Z := ∫ v : ℝ, airyVertical x 1 v
  have hSym : conj Z = Z := by
    rw [← integral_conj]
    simp_rw [← airyVertical_neg_conj]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (airyVertical x 1)
  have hIm : Z.im = 0 := by
    have h := congrArg Complex.im hSym
    simp only [conj_im] at h
    linarith
  change Z = (↑(2*Real.pi*ai x):ℂ)
  apply Complex.ext
  · rw [Complex.ofReal_re,ai]
    change Z.re = 2*Real.pi*(Z.re/(2*Real.pi))
    field_simp [Real.pi_ne_zero]
  · simpa only [Complex.ofReal_im] using hIm

end

end AggarwalHuang
