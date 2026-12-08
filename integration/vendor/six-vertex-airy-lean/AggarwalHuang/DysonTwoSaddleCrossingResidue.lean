import AggarwalHuang.DysonTiltedEntireResidue
import AggarwalHuang.SmallSupportDysonConjugateSaddleSeparation

/-!
# The exact crossing residue for contours based at two different saddles
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- The two-saddle crossing is represented by a single effective saddle
with the same descent graph and the same right-hand ascent segment. -/
theorem dysonTwoSaddle_crossing_integral_of_primitive {a u₁ v₁ u₂ v₂ : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hReal : |u₂-u₁|≤|v₁-v₂|/4) (ha : a<u₂-1/16+v₂/2)
    (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q))
    {P H : ℂ → ℂ} (hP : Continuous P) (hH : ∀ z, HasDerivAt H (P z) z) :
    let U := (u₁+u₂)/2+(v₂-v₁)/4
    let V := (v₁+v₂)/2+(u₂-u₁)
    Γ.integral (fun z => if dysonPairDescentReal u₁ v₁ z.im<z.re then P z else 0) =
      H ((U:ℂ)+(V:ℂ)*I)-H ((U:ℂ)-(V:ℂ)*I) := by
  intro U V
  have hV : 0<V ∧ V<(1/16:ℝ) := by
    dsimp only [V]
    by_cases h12 : v₁≤v₂
    · rw [abs_of_nonpos (sub_nonpos.mpr h12)] at hReal
      constructor <;> linarith only [(abs_le.mp hReal).1,(abs_le.mp hReal).2,hv₁,hv₂,hv₁',hv₂']
    · rw [abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge h12).le)] at hReal
      constructor <;> linarith only [(abs_le.mp hReal).1,(abs_le.mp hReal).2,hv₁,hv₂,hv₁',hv₂']
  have hEnd : U+V/2=u₂+v₂/2 := by dsimp only [U,V]; ring
  have hStart : U-1/16+V/2=u₂-1/16+v₂/2 := by dsimp only [U,V]; ring
  have hGraph (b : ℝ) : dysonPairDescentReal U V b=dysonPairDescentReal u₁ v₁ b := by
    unfold dysonPairDescentReal
    dsimp only [U,V]
    ring
  have hT := @dysonTiltedContour_crossing_integral_of_primitive a U V hV.1 hV.2
  rw [hEnd,hStart] at hT
  simpa only [hGraph] using hT ha Γ hLeft hRight hConj hP hH

/-- Actual equal-mass near-edge saddles satisfy the geometry required
for the exact two-contour residue. -/
theorem smallSupport_dysonTwoSaddle_crossing_integral_of_primitive
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂) (ha : a<u₂-1/16+v₂/2)
    (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q))
    {P H : ℂ → ℂ} (hP : Continuous P) (hH : ∀ z, HasDerivAt H (P z) z) :
    let U := (u₁+u₂)/2+(v₂-v₁)/4
    let V := (v₁+v₂)/2+(u₂-u₁)
    Γ.integral (fun z => if dysonPairDescentReal u₁ v₁ z.im<z.re then P z else 0) =
      H ((U:ℂ)+(V:ℂ)*I)-H ((U:ℂ)-(V:ℂ)*I) := by
  apply dysonTwoSaddle_crossing_integral_of_primitive hv₁ hv₂ hv₁' hv₂' _ ha Γ hLeft hRight hConj hP hH
  have h := smallSupport_dysonSaddle_real_sub_abs_le_height_sub_abs hx hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le hMass
  linarith only [h]

end
end AggarwalHuang
