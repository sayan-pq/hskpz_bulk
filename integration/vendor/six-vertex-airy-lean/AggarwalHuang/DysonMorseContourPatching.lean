import AggarwalHuang.DysonMorseContourSectors
import AggarwalHuang.ComplexQuadraticCompression

/-!
# Phase-preserving local deformations from the global contours to steep segments
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def dysonMorseDescentPatch (G : OpenPartialHomeomorph ℂ ℂ) (c ζ : ℂ) (θ : ℝ) : ℂ :=
  G.symm (c*quadraticDescentCompression θ (ζ/c))

def dysonMorseAscentPatch (G : OpenPartialHomeomorph ℂ ℂ) (c ζ : ℂ) (θ : ℝ) : ℂ :=
  G.symm (c*quadraticAscentCompression θ (ζ/c))

theorem dysonMorse_compression_phase {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    (p : ℝ → ℂ → ℂ) (hCont : ∀ z : ℂ, Continuous (fun θ => p θ z))
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1, ∀ z : ℂ, ‖p θ z‖ ≤ ‖z‖)
    (σ : ℝ) (hPhase : ∀ θ ∈ Icc (0:ℝ) 1, ∀ z : ℂ, σ*((p θ z)^2).re ≤ σ*(z^2).re)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ v/1600) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let f := fun θ => G.symm (c*p θ (ζ/c))
    ContinuousOn f (Icc (0:ℝ) 1) ∧
      ∀ θ ∈ Icc (0:ℝ) 1, f θ ∈ G.source ∧ σ*((P (f θ)).re-(P (G.symm ζ)).re) ≤ 0 := by
  intro P f
  let z := ζ/c
  let H := dysonSaddleHessian x u v
  have hcNZ : c ≠ 0 := by intro he; rw [he,norm_zero] at hc; norm_num at hc
  have hZ : ‖z‖ = ‖ζ‖ := by rw [norm_div,hc,div_one]
  have hcZ : c*z = ζ := by dsimp only [z]; field_simp
  have hMem (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : c*p θ z ∈ G.target := by
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,hc,one_mul]
    exact (hNorm θ hθ z).trans (hZ.trans_le hζ)
  have hBase : ζ ∈ G.target := hTarget (by simpa only [Metric.mem_closedBall,dist_zero_right] using hζ)
  have hRe (d : ℂ) (hd : c*d ∈ G.target) :
      (P (G.symm (c*d))).re-(P ((u:ℂ)+(v:ℂ)*I)).re = ‖H‖/2*(d^2).re := by
    have h := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hd
    dsimp only at h
    rw [mul_pow,show H*(c^2*d^2) = (H*c^2)*d^2 by ring,hAsc] at h
    have he : (‖H‖:ℂ)*d^2/2 = (((‖H‖/2:ℝ):ℂ)*d^2) := by push_cast; ring
    rw [he] at h
    have hr := congrArg Complex.re h
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using hr
  have hBaseRe := hRe z (by rw [hcZ]; exact hBase)
  rw [hcZ] at hBaseRe
  refine ⟨G.continuousOn_symm.comp ((continuous_const.mul (hCont z)).continuousOn) hMem,?_⟩
  intro θ hθ
  refine ⟨G.map_target (hMem θ hθ),?_⟩
  have hPointRe := hRe (p θ z) (hMem θ hθ)
  have hBound := mul_le_mul_of_nonneg_left (hPhase θ hθ z) (show 0 ≤ ‖H‖/2 by positivity)
  change σ*((P (G.symm (c*p θ z))).re-(P (G.symm ζ)).re) ≤ 0
  have hEq : σ*((P (G.symm (c*p θ z))).re-(P (G.symm ζ)).re) =
      ‖H‖/2*(σ*((p θ z)^2).re-σ*(z^2).re) := by
    linear_combination σ*hPointRe-σ*hBaseRe
  rw [hEq,mul_sub]
  exact sub_nonpos.mpr hBound

theorem dysonMorse_descent_patch {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ v/1600) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    ContinuousOn (dysonMorseDescentPatch G c ζ) (Icc (0:ℝ) 1) ∧
      dysonMorseDescentPatch G c ζ 1 = G.symm ζ ∧
      dysonMorseDescentPatch G c ζ 0 = G.symm (c*((ζ/c).im:ℂ)*I) ∧
      ∀ θ ∈ Icc (0:ℝ) 1, dysonMorseDescentPatch G c ζ θ ∈ G.source ∧
        (P (dysonMorseDescentPatch G c ζ θ)).re ≤ (P (G.symm ζ)).re := by
  intro P
  obtain ⟨hC,hB⟩ := dysonMorse_compression_phase x ht hv hMass G hG hSrc hTarget c hc hAsc
    quadraticDescentCompression continuous_quadraticDescentCompression
    (fun θ hθ z => quadraticDescentCompression_norm_le hθ z) 1
    (by intro θ hθ z; simpa only [one_mul] using quadraticDescentCompression_re_sq_le hθ z) ζ hζ
  have hcNZ : c ≠ 0 := by intro he; rw [he,norm_zero] at hc; norm_num at hc
  refine ⟨hC,?_,?_,?_⟩
  · simp only [dysonMorseDescentPatch,quadraticDescentCompression_one,mul_div_cancel₀ _ hcNZ]
  · simp only [dysonMorseDescentPatch,quadraticDescentCompression_zero,mul_assoc]
  · intro θ hθ
    exact ⟨(hB θ hθ).1,by simpa only [one_mul,sub_nonpos] using (hB θ hθ).2⟩

theorem dysonMorse_ascent_patch {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ v/1600) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    ContinuousOn (dysonMorseAscentPatch G c ζ) (Icc (0:ℝ) 1) ∧
      dysonMorseAscentPatch G c ζ 1 = G.symm ζ ∧
      dysonMorseAscentPatch G c ζ 0 = G.symm (c*((ζ/c).re:ℂ)) ∧
      ∀ θ ∈ Icc (0:ℝ) 1, dysonMorseAscentPatch G c ζ θ ∈ G.source ∧
        (P (G.symm ζ)).re ≤ (P (dysonMorseAscentPatch G c ζ θ)).re := by
  intro P
  obtain ⟨hC,hB⟩ := dysonMorse_compression_phase x ht hv hMass G hG hSrc hTarget c hc hAsc
    quadraticAscentCompression continuous_quadraticAscentCompression
    (fun θ hθ z => quadraticAscentCompression_norm_le hθ z) (-1)
    (by intro θ hθ z; simpa only [neg_one_mul,neg_le_neg_iff] using quadraticAscentCompression_re_sq_ge hθ z) ζ hζ
  have hcNZ : c ≠ 0 := by intro he; rw [he,norm_zero] at hc; norm_num at hc
  refine ⟨hC,?_,?_,?_⟩
  · simp only [dysonMorseAscentPatch,quadraticAscentCompression_one,mul_div_cancel₀ _ hcNZ]
  · simp only [dysonMorseAscentPatch,quadraticAscentCompression_zero]
  · intro θ hθ
    exact ⟨(hB θ hθ).1,by simpa only [neg_one_mul,neg_nonpos,sub_nonneg] using (hB θ hθ).2⟩

end
end AggarwalHuang
