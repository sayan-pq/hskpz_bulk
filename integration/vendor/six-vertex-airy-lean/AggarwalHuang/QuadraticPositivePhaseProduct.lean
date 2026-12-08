import AggarwalHuang.QuadraticPhaseParameterImage
import AggarwalHuang.TwoParameterJacobian

/-! # The two positive quadratic coordinates cover the full positive phase quadrant -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem injOn_dysonRadialPhaseParameter_Ioi {κ : ℝ} (hκ : 0 < κ) :
    InjOn (dysonRadialPhaseParameter κ) (Ioi (0:ℝ)) := by
  intro a ha b hb he
  have hSq : a^2=b^2 := by
    have hMul : κ*a^2=κ*b^2 := by
      dsimp only [dysonRadialPhaseParameter] at he
      linarith only [he]
    exact mul_left_cancel₀ hκ.ne' hMul
  exact (sq_eq_sq₀ ha.le hb.le).mp hSq

theorem image_dysonRadialPhaseParameter_Ioi {κ : ℝ} (hκ : 0 < κ) :
    dysonRadialPhaseParameter κ '' Ioi (0:ℝ)=Ioi 0 := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact dysonRadialPhaseParameter_pos hκ hp.ne'
  · intro hq
    let p := Real.sqrt (2*q/κ)
    have hArg : 0 < 2*q/κ := div_pos (mul_pos (by norm_num) hq) hκ
    have hp : 0 < p := Real.sqrt_pos.mpr hArg
    have hSq : p^2=2*q/κ := Real.sq_sqrt hArg.le
    refine ⟨p,hp,?_⟩
    dsimp only [dysonRadialPhaseParameter]
    rw [hSq]
    field_simp

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem positive_quadratic_pair_integrableOn_iff {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (F : ℝ×ℝ → 𝔼) :
    IntegrableOn F (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) ↔
      IntegrableOn (fun p : ℝ×ℝ => |(κ₁*p.1)*(κ₂*p.2)| •
        F (dysonRadialPhaseParameter κ₁ p.1,dysonRadialPhaseParameter κ₂ p.2))
        (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
  have h := integrableOn_twoParameter_image_iff (dysonRadialPhaseParameter κ₁) (dysonRadialPhaseParameter κ₂)
    (fun p => κ₁*p) (fun q => κ₂*q) measurableSet_Ioi measurableSet_Ioi
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ₁ p)
    (fun q _ => hasDerivAt_dysonRadialPhaseParameter κ₂ q)
    (injOn_dysonRadialPhaseParameter_Ioi hκ₁) (injOn_dysonRadialPhaseParameter_Ioi hκ₂) F
  simpa only [image_dysonRadialPhaseParameter_Ioi hκ₁,image_dysonRadialPhaseParameter_Ioi hκ₂,
    twoParameterMap,Prod.map,Prod.map_apply] using h

theorem positive_quadratic_pair_integral_eq {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (F : ℝ×ℝ → 𝔼) :
    (∫ p in Ioi 0 ×ˢ Ioi 0,F p ∂volume.prod volume)=
      ∫ p in Ioi 0 ×ˢ Ioi 0,|(κ₁*p.1)*(κ₂*p.2)| •
        F (dysonRadialPhaseParameter κ₁ p.1,dysonRadialPhaseParameter κ₂ p.2) ∂volume.prod volume := by
  have h := integral_twoParameter_image_eq (dysonRadialPhaseParameter κ₁) (dysonRadialPhaseParameter κ₂)
    (fun p => κ₁*p) (fun q => κ₂*q) measurableSet_Ioi measurableSet_Ioi
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ₁ p)
    (fun q _ => hasDerivAt_dysonRadialPhaseParameter κ₂ q)
    (injOn_dysonRadialPhaseParameter_Ioi hκ₁) (injOn_dysonRadialPhaseParameter_Ioi hκ₂) F
  simpa only [image_dysonRadialPhaseParameter_Ioi hκ₁,image_dysonRadialPhaseParameter_Ioi hκ₂,
    twoParameterMap,Prod.map,Prod.map_apply] using h

end
end
end AggarwalHuang
