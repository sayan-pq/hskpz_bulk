import AggarwalHuang.SmallSupportDysonBulkKernel
import AggarwalHuang.DeformedDysonVarianceWindow

/-!
# The logarithmic local contribution to the actual bulk count variance
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem abs_smallSupport_dysonKernel_bulk_crossWindow_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {s D h : ℝ} (hN : 2≤criticalCount m) (hD : 0≤D) (hh : 0<h) (hLocal : 2*D≤h^2/32)
    (hSaddle : ∀ y∈Icc (s-D) (s+D),∃ u v : ℝ,h≤v ∧
      dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y) :
    let t := (criticalCount m)⁻¹
    |∫ p in Ioc s (s+D) ×ˢ Ioc (s-D) s,
      dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)|≤
      (4*(bulkDysonKernelConstant h)^2)*Real.log (1+criticalCount m*D) := by
  intro t
  have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
  have hPoint (a : ℝ) (ha : a∈Ioc 0 D) (b : ℝ) (hb : b∈Ioc 0 D) :
      |dysonDeformedKernel t x (s+a) (s-b)*dysonDeformedKernel t x (s-b) (s+a)|≤
        (4*(bulkDysonKernelConstant h)^2)*((t+a+b)⁻¹^2) := by
    obtain ⟨u₁,v₁,hv₁,hM₁,hY₁⟩ := hSaddle (s+a)
      ⟨by linarith only [ha.1,hD],by linarith only [ha.2]⟩
    obtain ⟨u₂,v₂,hv₂,hM₂,hY₂⟩ := hSaddle (s-b)
      ⟨by linarith only [hb.2],by linarith only [hb.1,hD]⟩
    have hReal := smallSupport_dysonSaddle_real_sub_abs_le_observation_sub_abs hx
      (hh.trans_le hv₁) (hh.trans_le hv₂) hM₁ hM₂
    rw [hY₁,hY₂] at hReal
    have hAbs : |(s-b)-(s+a)|=a+b := by
      rw [abs_of_nonpos (by linarith only [ha.1,hb.1] : (s-b)-(s+a)≤0)]
      ring
    rw [hAbs,abs_sub_comm u₂ u₁] at hReal
    have hClose : |u₁-u₂|≤h^2/32 := by linarith only [hReal,ha.2,hb.2,hLocal]
    have h := norm_smallSupport_dysonDeformedKernel_reverseProduct_bulk_regularized_le hx hxStrict hN hh
      hv₁ hv₂ hM₁ hM₂ hClose
    dsimp only at h
    rw [hY₁,hY₂,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,hAbs] at h
    simpa only [t,←add_assoc,div_eq_mul_inv,inv_pow] using h
  have h := norm_integral_dysonDeformedKernel_crossWindow_le t x s ht hD
    (by positivity : 0≤4*(bulkDysonKernelConstant h)^2) hPoint
  simpa only [t,div_inv_eq_mul,mul_comm] using h

end
end AggarwalHuang
