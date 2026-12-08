import AggarwalHuang.DysonTiltedContourCrossings
import AggarwalHuang.SmallSupportDysonConjugateSaddleSeparation

/-!
# Negligible intersections for contours at two different near-edge saddles
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem dysonTwoSaddle_contour_crossings_ae_ne {a u₁ v₁ u₂ v₂ : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hReal : |u₂-u₁|≤|v₁-v₂|/4)
    (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let γ := dysonPairDescentGraph u₁ v₁
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a (u₂+v₂/2))),
      (γ.path (Γ.lower.path q).im).re≠(Γ.lower.path q).re) ∧
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a (u₂+v₂/2))),
      (γ.path (Γ.upper.path q).im).re≠(Γ.upper.path q).re) := by
  let U := (u₁+u₂)/2+(v₂-v₁)/4
  let V := (v₁+v₂)/2+(u₂-u₁)
  have hV : 0<V ∧ V<(1/16:ℝ) := by
    dsimp only [V]
    by_cases h12 : v₁≤v₂
    · rw [abs_of_nonpos (sub_nonpos.mpr h12)] at hReal
      constructor <;> linarith only [(abs_le.mp hReal).1,(abs_le.mp hReal).2,hv₁,hv₂,hv₁',hv₂']
    · rw [abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge h12).le)] at hReal
      constructor <;> linarith only [(abs_le.mp hReal).1,(abs_le.mp hReal).2,hv₁,hv₂,hv₁',hv₂']
  have hEnd : U+V/2=u₂+v₂/2 := by dsimp only [U,V]; ring
  have hStart : U-1/16+V/2=u₂-1/16+v₂/2 := by dsimp only [U,V]; ring
  have hGraph (b : ℝ) : ((dysonPairDescentGraph U V).path b).re=
      ((dysonPairDescentGraph u₁ v₁).path b).re := by
    simp only [dysonPairDescentGraph,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
    unfold dysonPairDescentReal
    dsimp only [U,V]
    ring
  have hT := @dysonTiltedContour_crossings_ae_ne a U V hV.1 hV.2
  rw [hEnd,hStart] at hT
  simpa only [hGraph] using hT Γ hLeft hRight hConj

theorem smallSupport_twoSaddle_contour_crossings_ae_ne
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂)
    (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let γ := dysonPairDescentGraph u₁ v₁
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a (u₂+v₂/2))),
      (γ.path (Γ.lower.path q).im).re≠(Γ.lower.path q).re) ∧
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a (u₂+v₂/2))),
      (γ.path (Γ.upper.path q).im).re≠(Γ.upper.path q).re) := by
  apply dysonTwoSaddle_contour_crossings_ae_ne hv₁ hv₂ hv₁' hv₂' _ Γ hLeft hRight hConj
  have h := smallSupport_dysonSaddle_real_sub_abs_le_height_sub_abs hx hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le hMass
  linarith only [h]

end
end AggarwalHuang
