import AggarwalHuang.DysonMorsePhaseHeightVelocityLimit
import AggarwalHuang.DysonMorseDescentLocalClassification

/-!
# One common saddle tangent for every actual descending phase branch

The local two-point Morse fiber fixes the height-normalized velocity.
Both possible ray directions yield the same tangent, so no branch
selection or local-agreement premise remains in the final statement.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem tendsto_dyson_descent_saddle_heightVelocity {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (d : ℂ) (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u v*d^2= -(‖dysonSaddleHessian x u v‖:ℂ))
    (W : C(Ioi (0:ℝ),ℂ))
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEnd : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v))) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    Tendsto (fun q : Ioi (0:ℝ) => (-(deriv Φ (W q))⁻¹)/(((-(deriv Φ (W q))⁻¹).im:ℝ):ℂ))
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (d/(d.im:ℂ))) := by
  intro Φ
  obtain ⟨Q,hQ,hAgree|hAgree⟩ := exists_dyson_descent_local_morse_agreement x ht hv hMass
    hG hSrc hTarget d hd hDirection W hPhase hEnd
  · exact tendsto_heightNormalized_global_descent_velocity_of_morse_agreement x ht hv hMass
      hG hSrc hTarget d hd hDirection W ⟨Q,hQ,hAgree⟩
  · have hDir : dysonSaddleHessian x u v*(-d)^2= -(‖dysonSaddleHessian x u v‖:ℂ) := by
      simpa only [neg_sq] using hDirection
    have h := tendsto_heightNormalized_global_descent_velocity_of_morse_agreement x ht hv hMass
      hG hSrc hTarget (-d) (by simpa only [norm_neg] using hd) hDir W ⟨Q,hQ,hAgree⟩
    simpa only [heightNormalized_neg_direction] using h

theorem exists_dyson_common_descent_saddle_heightVelocity_limit {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ τ : ℂ,τ.im=1 ∧ ∀ W : C(Ioi (0:ℝ),ℂ),
      (∀ q,Φ (W q)=Φ s-(q.val:ℂ)) →
      Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) →
      Tendsto (fun q : Ioi (0:ℝ) => (-(deriv Φ (W q))⁻¹)/(((-(deriv Φ (W q))⁻¹).im:ℝ):ℂ))
        (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 τ) := by
  intro Φ s
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨d,c,hd,-,hDirection,-,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  have hIm := descent_direction_im_ne_zero (dysonSaddleHessian_re_pos x u hv) hd hDirection
  refine ⟨d/(d.im:ℂ),?_,?_⟩
  · rw [Complex.div_ofReal_im,div_self hIm]
  · intro W hPhase hEnd
    exact tendsto_dyson_descent_saddle_heightVelocity x ht hv hMass hG hSrc hTarget d hd hDirection W hPhase hEnd

end
end AggarwalHuang
