import AggarwalHuang.SmallSupportDysonDepthProductBound
import AggarwalHuang.NearEdgeSaddleWitness
import AggarwalHuang.ReciprocalDepthRectangle

/-!
# The actual near-edge variance integral outside its local rectangle
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem abs_integral_smallSupport_dysonKernel_nearEdge_complement_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {E s δ D : ℝ} (hδ : 0<δ) (hδs : δ≤E-s) (hsD : E-s≤D)
    (hSaddle : ∀ y∈Icc (E-D) (E-δ), HasNearEdgeDysonSaddleAt x E y) :
    let t := (criticalCount m)⁻¹
    let R := Ioc s (E-δ) ×ˢ Ioc (E-D) s
    let L := Ioc s (s+(E-s)/2) ×ˢ Ioc (s-(E-s)/2) s
    |∫ p in R\L, dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
      ∂((volume : Measure ℝ).prod volume)|≤
      72000000000000000000000*Real.log ((E-s)/δ)*Real.log (D/(E-s)) := by
  intro t R L
  let K (p : ℝ×ℝ) := dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
  let F := Lᶜ.indicator K
  have hsE : s<E := by linarith only [hδ,hδs]
  have hBound (p : ℝ×ℝ) (hp : p∈Ioc s (E-δ) ×ˢ Ioc (E-D) s) :
      ‖F p‖≤72000000000000000000000/((E-p.1)*(E-p.2)) := by
    have hd₁ : 0<E-p.1 := by linarith only [hp.1.2,hδ]
    have hd₂ : 0<E-p.2 := by linarith only [hp.2.2,hsE]
    by_cases hPL : p∈Lᶜ
    · rw [show F p=K p from indicator_of_mem hPL _]
      have hy₁ : p.1∈Icc (E-D) (E-δ) := ⟨by linarith only [hp.1.1,hsD],hp.1.2⟩
      have hy₂ : p.2∈Icc (E-D) (E-δ) := ⟨hp.2.1.le,by linarith only [hp.2.2,hδs]⟩
      obtain ⟨u₁,v₁,hu₁,hv₁,hv₁',hM₁,hY₁,hL₁,hU₁⟩ := hSaddle p.1 hy₁
      obtain ⟨u₂,v₂,hu₂,hv₂,hv₂',hM₂,hY₂,hL₂,hU₂⟩ := hSaddle p.2 hy₂
      have hFar := crossThreshold_depth_sum_le_five_distance hp.1.1 hp.2.2 hPL
      have h := norm_smallSupport_dysonKernel_reverseProduct_farDepth_le hxStrict hx hu₁ hu₂
        hv₁ hv₂ hv₁' hv₂' hM₁ hM₂
        (by rwa [hY₁]) (by rwa [hY₂])
        (by rwa [hY₁]) (by rwa [hY₂])
        (by rwa [hY₁]) (by rwa [hY₂])
        (by simpa only [hY₁,hY₂] using hFar)
      dsimp only at h
      rw [hY₁,hY₂,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at h
      simpa only [K,t,Real.norm_eq_abs] using h
    · rw [show F p=0 from indicator_of_notMem hPL _,norm_zero]
      positivity
  have h := norm_integral_reciprocalDepthRectangle_le F hδ hδs hsD hBound
  have hL : MeasurableSet L := measurableSet_Ioc.prod measurableSet_Ioc
  dsimp only [F] at h
  rw [setIntegral_indicator hL.compl] at h
  simpa only [R,diff_eq,Real.norm_eq_abs] using h

end
end AggarwalHuang
