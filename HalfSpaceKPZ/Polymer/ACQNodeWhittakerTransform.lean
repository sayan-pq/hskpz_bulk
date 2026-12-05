module

public import HalfSpaceKPZ.Polymer.ACQFixedNodeSklyanin
public import HalfSpaceKPZ.Polymer.ACQSquareSklyaninTransform

/-! # The row-node determinant in physical Whittaker coordinates -/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem measurePreserving_neg_whittakerSklyaninMeasure (n : ℕ) :
    MeasurePreserving Neg.neg (whittakerSklyaninMeasure n) (whittakerSklyaninMeasure n) := by
  let D := Fin (n+1)
  let A (ξ : D → ℝ) := ∏ p : D × D, if p.1 = p.2 then 1 else
    ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹
  let B := (2*π)^(n+1)*(((n+1).factorial:ℕ):ℝ)
  let W (ξ : D → ℝ) := ENNReal.ofReal (A ξ/B)
  have hW : Measurable W := by
    unfold W
    simp_rw [show ∀ ξ : D → ℝ, A ξ = (Matrix.vandermonde ξ).det *
      (Matrix.vandermonde (fun i ↦ exp (2*π*ξ i))).det * exp (-π*(n:ℝ)*∑ i, ξ i) /
      (2*π)^(spectrumPairs (n+1)).card from whittakerSklyanin_weight_vandermonde,Matrix.det_vandermonde]
    fun_prop
  have hEven : W = W ∘ Neg.neg := by
    have hA (ξ : D → ℝ) :
        A ξ = ∏ p ∈ spectrumPairs (n+1), (ξ p.2-ξ p.1)*sinh (π*(ξ p.2-ξ p.1))/π :=
      whittakerSklyanin_ordered_gamma_product ξ
    have he (ξ : D → ℝ) : A ξ = A (-ξ) := by
      rw [hA ξ,hA (-ξ)]
      apply prod_congr rfl
      intro p _
      simp only [Pi.neg_apply]
      rw [show -ξ p.2 - -ξ p.1 = -(ξ p.2-ξ p.1) by ring,mul_neg,sinh_neg,neg_mul_neg]
    funext ξ
    change ENNReal.ofReal (A ξ/B) = ENNReal.ofReal (A (-ξ)/B)
    rw [he]
  have he := Measure.measurePreserving_neg (volume : Measure (D → ℝ))
  refine ⟨he.measurable,?_⟩
  change (volume.withDensity W).map Neg.neg = volume.withDensity W
  conv_lhs => rw [hEven]
  exact map_withDensity_of_comp he W hW

/-- The square contour identity from the required pair of Whittaker profiles. -/
theorem logGammaNodeSklyaninIntegral_eq_diagonal_of_profilePairing (n : ℕ)
    (α ν : Fin (n+1) → ℝ) {r : ℝ} (hr : 0 < r)
    {a : ℝ} (hα : ∀ j, a < α j) (hν : ∀ j, a < ν j)
    (hP : GRSKWhittakerProfilePairing (fun i ↦ ν i-a) (fun i ↦ α i-a) r) :
    logGammaNodeSklyaninIntegral n α ν r a =
      (∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma ((ν p.1:ℂ)-(α p.2:ℂ)))⁻¹ *
        ∫ d : GRSKAnchorDiag (n+1), (exp (-1/exp (d 0)-r*exp (d (Fin.last n))):ℂ) *
          grskComplexWhittakerIntegral (fun j ↦ -(α j:ℂ)) d *
          grskComplexWhittakerIntegral (fun j ↦ (ν j:ℂ)) d := by
  let D := Fin (n+1)
  let E := Complex.exp ((log r:ℂ)*∑ i, (α i:ℂ))
  let F (ξ : D → ℝ) := logGammaLeftProduct α ν r (fun i ↦ (a:ℂ)+(ξ i:ℂ)*Complex.I)
  let G (ξ : D → ℝ) :=
    Complex.exp (-(log r:ℂ)*((∑ i, ((-a-(-α i):ℝ):ℂ))+(∑ j, (ξ j:ℂ)*Complex.I)))*
    (∏ p : D × D, Complex.Gamma (((-a-(-α p.1):ℝ):ℂ)+(ξ p.2:ℂ)*Complex.I))*
    (∏ p : D × D, Complex.Gamma (((ν p.1 + -a:ℝ):ℂ)+(ξ p.2:ℂ)*Complex.I))
  have hG := grskSquareDiagonalLaplace_eq_sklyanin_of_profilePairing ν (fun i ↦ -α i) (-a)
    (fun i ↦ by linarith [hν i]) (fun j ↦ by linarith [hα j]) hr
    (by simpa [sub_eq_add_neg,add_comm] using hP)
  have hG' : (∫ d : GRSKAnchorDiag (n+1),
      (exp (-1/exp (d 0)-r*exp (d (Fin.last n))):ℂ)*
        grskComplexWhittakerIntegral (fun j ↦ -(α j:ℂ)) d*
        grskComplexWhittakerIntegral (fun j ↦ (ν j:ℂ)) d) =
      ∫ ξ, G ξ ∂whittakerSklyaninMeasure n := by
    simpa only [Complex.ofReal_neg] using hG
  have hF (ξ : D → ℝ) : F (-ξ) = E*G ξ := by
    unfold F G E logGammaLeftProduct
    simp only [Pi.neg_apply,Complex.ofReal_neg,neg_mul,Complex.ofReal_add,Complex.ofReal_sub]
    rw [prod_mul_distrib,← Complex.exp_sum,← mul_sum]
    have hExp : (log r:ℂ)*(∑ i, ((a:ℂ)+ -((ξ i:ℂ)*Complex.I))) =
        (log r:ℂ)*(∑ i, (α i:ℂ)) +
          (-((log r:ℂ)*((∑ i, (-(a:ℂ) - -(α i:ℂ)))+∑ j, (ξ j:ℂ)*Complex.I))) := by
      simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
      ring
    rw [hExp,Complex.exp_add]
    simp_rw [prod_mul_distrib]
    simp only [Fintype.prod_prod_type_right,D]
    have hν' (s i : D) :
        (ν i:ℂ)-((a:ℂ)+ -((ξ s:ℂ)*Complex.I)) = (ν i:ℂ)+ -(a:ℂ)+(ξ s:ℂ)*Complex.I := by ring
    have hα' (s i : D) :
        (α i:ℂ)-((a:ℂ)+ -((ξ s:ℂ)*Complex.I)) = -(a:ℂ)- -(α i:ℂ)+(ξ s:ℂ)*Complex.I := by ring
    simp_rw [hν',hα']
    ring
  have hNorm :
      logGammaNodeNormalization α ν r =
        E*(∏ p : D × D, Complex.Gamma ((ν p.1:ℂ)-(α p.2:ℂ))) := by
    unfold logGammaNodeNormalization E
    rw [Fintype.prod_prod_type_right]
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  rw [hG',logGammaNodeSklyaninIntegral,hNorm]
  change _ * (∫ ξ, F ξ ∂whittakerSklyaninMeasure n) = _
  rw [← (measurePreserving_neg_whittakerSklyaninMeasure n).integral_comp
    (Homeomorph.neg (D → ℝ)).measurableEmbedding F]
  simp_rw [hF,integral_const_mul,mul_inv]
  calc
    _ = (E⁻¹*E)*((∏ p : D × D, Complex.Gamma ((ν p.1:ℂ)-(α p.2:ℂ)))⁻¹ *
      ∫ ξ, G ξ ∂whittakerSklyaninMeasure n) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hE,one_mul]

end HalfSpaceKPZ.Polymer
