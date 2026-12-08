import AggarwalHuang.SmallSupportDysonUnequalRegularizedKernel
import AggarwalHuang.SaddleHeightDepthRatio
import AggarwalHuang.NearEdgeSaddleWitness
import AggarwalHuang.DeformedDysonVarianceWindow

/-!
# The actual local variance window from physical saddle-depth bounds
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem abs_smallSupport_dysonKernel_depthWindow_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {E s D ε : ℝ} (hD : 0≤D) (hHalf : D≤(E-s)/2) (hε : 0<ε)
    (hNε : 1≤criticalCount m*ε^3) (hCut : 60*ε^2≤E-s)
    (hSaddle : ∀ y∈Icc (s-D) (s+D), HasNearEdgeDysonSaddleAt x E y) :
    let t := (criticalCount m)⁻¹
    |∫ p in Ioc s (s+D) ×ˢ Ioc (s-D) s,
      dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)|≤
      1000000000000000000000000*Real.log (1+criticalCount m*D) := by
  intro t
  have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
  have hs : 0<E-s := by nlinarith only [hCut,sq_pos_of_pos hε]
  have hPoint (a : ℝ) (ha : a∈Ioc 0 D) (b : ℝ) (hb : b∈Ioc 0 D) :
      |dysonDeformedKernel t x (s+a) (s-b)*dysonDeformedKernel t x (s-b) (s+a)|≤
        1000000000000000000000000*((t+a+b)⁻¹^2) := by
    obtain ⟨u₁,v₁,hu₁,hv₁,hv₁',hM₁,hY₁,hL₁,hU₁⟩ := hSaddle (s+a)
      ⟨by linarith only [ha.1,hD],by linarith only [ha.2]⟩
    obtain ⟨u₂,v₂,hu₂,hv₂,hv₂',hM₂,hY₂,hL₂,hU₂⟩ := hSaddle (s-b)
      ⟨by linarith only [hb.2],by linarith only [hb.1,hD]⟩
    have hDepth₁ : (E-s)/2≤E-(s+a) ∧ E-(s+a)≤3*(E-s)/2 := by
      constructor <;> linarith only [ha.1,ha.2,hHalf,hs]
    have hDepth₂ : (E-s)/2≤E-(s-b) ∧ E-(s-b)≤3*(E-s)/2 := by
      constructor <;> linarith only [hb.1,hb.2,hHalf,hs]
    have hV₁ : ε≤v₁ := (sq_le_sq₀ hε.le hv₁.le).mp (by nlinarith only [hL₁,hDepth₁.1,hCut])
    have hV₂ : ε≤v₂ := (sq_le_sq₀ hε.le hv₂.le).mp (by nlinarith only [hL₂,hDepth₂.1,hCut])
    have hNv : 1≤criticalCount m*(min v₁ v₂)^3 := hNε.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (le_min hV₁ hV₂) 3) (criticalCount_pos m).le)
    have h := norm_smallSupport_dysonDeformedKernel_reverseProduct_regularized_unequal_le hxStrict hx hu₁ hu₂
      hv₁ hv₂ hv₁' hv₂' hM₁ hM₂ hNv
    dsimp only at h
    rw [hY₁,hY₂,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at h
    have hAbs : |(s-b)-(s+a)|=a+b := by
      rw [abs_of_nonpos (by linarith only [ha.1,hb.1] : (s-b)-(s+a)≤0)]
      ring
    rw [hAbs] at h
    have hA := saddleHeightRatio_sq_le_of_depth_window hv₁ hv₂ hs hDepth₁ hDepth₂ hL₁ hL₂ hU₁ hU₂
    have hNum : 64000000000000000000*((v₁+v₂)/min v₁ v₂)^2≤1000000000000000000000000 := by
      nlinarith only [hA]
    calc
      _ ≤ (64000000000000000000*((v₁+v₂)/min v₁ v₂)^2)*((t+a+b)⁻¹^2) := by
        simpa only [t,←add_assoc,div_eq_mul_inv,inv_pow] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right hNum (sq_nonneg _)
  have h := norm_integral_dysonDeformedKernel_crossWindow_le t x s ht hD
    (by norm_num : (0:ℝ)≤1000000000000000000000000) hPoint
  simpa only [t,div_inv_eq_mul,mul_comm] using h

end
end AggarwalHuang
