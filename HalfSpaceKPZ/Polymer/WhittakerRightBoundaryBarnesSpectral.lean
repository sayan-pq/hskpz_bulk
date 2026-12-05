module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesEvaluation
public import HalfSpaceKPZ.Polymer.BarraquandWangSpectralProfiles

/-! # The spectral factorization for the boundary Barnes rank step -/

noncomputable section
public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

/-- Conjugating the reflection of the spectral transform of a real
profile gives its original spectral transform. -/
theorem conj_grskWhittakerTransform_neg_of_real {n : ℕ} (F : GRSKAnchorDiag (n+1) → ℂ)
    (hF : ∀ d, conj (F d) = F d) (ξ : Fin (n+1) → ℝ) :
    conj (grskWhittakerTransform F (-ξ)) = grskWhittakerTransform F ξ := by
  unfold grskWhittakerTransform
  rw [← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun d ↦ ?_
  dsimp only
  rw [map_mul,hF,Complex.conj_conj,conj_grskComplexWhittakerIntegral]
  congr 2
  funext j
  simp only [Pi.neg_apply,Complex.ofReal_neg,neg_mul,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

/-- The product of the pinned transform with the lower-rank boundary
Gamma evaluation has the required upper-rank Barnes value. -/
theorem integral_whittakerBoundaryBarnesSpectral_eq_gamma {n : ℕ} (ell : Fin (n+2) → ℂ)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hell : ∀ i, c < (ell i).re) :
    (∫ ξ : Fin (n+1) → ℝ,
      (∏ i, ∏ j, Complex.Gamma (ell i-bwSpectralShift c ξ j)) *
        ((∏ j, Complex.Gamma (bwSpectralShift c ξ j)^(n+1) *
          Complex.Gamma (bwSpectralShift c ξ j+2*(b:ℂ))^(n+1)) /
          (∏ q ∈ spectrumPairs (n+1), Complex.Gamma
            (bwSpectralShift c ξ q.1+bwSpectralShift c ξ q.2+2*(b:ℂ))))
      ∂whittakerSklyaninMeasure n) =
      (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*(b:ℂ))^(n+1)) /
        (∏ q ∈ spectrumPairs (n+2), Complex.Gamma (ell q.1+ell q.2+2*(b:ℂ))) := by
  have h := integral_mixedBarnes_constant_shape_eq_gamma ell hb hc hell
  simp only [mul_pow] at h
  convert h using 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  have hC (i : Fin (n+2)) (j : Fin (n+1)) :
      ell i-bwSpectralShift c ξ j = ell i-(c:ℂ)-(ξ j:ℂ)*Complex.I := by
    unfold bwSpectralShift
    ring
  have hB (j : Fin (n+1)) : bwSpectralShift c ξ j+2*(b:ℂ) =
      2*(b:ℂ)+(c:ℂ)+(ξ j:ℂ)*Complex.I := by
    unfold bwSpectralShift
    ring
  have hD (q : Fin (n+1) × Fin (n+1)) :
      bwSpectralShift c ξ q.1+bwSpectralShift c ξ q.2+2*(b:ℂ) =
        2*(b:ℂ)+2*(c:ℂ)+(↑(ξ q.1+ξ q.2):ℂ)*Complex.I := by
    unfold bwSpectralShift
    push_cast
    ring
  simp only [hC,hB,hD]
  simp only [bwSpectralShift]
  have hSwap : (∏ i, ∏ j, Complex.Gamma (ell i-(c:ℂ)-(ξ j:ℂ)*Complex.I)) =
      ∏ j, ∏ i, Complex.Gamma (ell i-(c:ℂ)-(ξ j:ℂ)*Complex.I) := prod_comm
  rw [hSwap]
  simp_rw [prod_mul_distrib,div_eq_mul_inv,prod_inv_distrib]
  ring

end HalfSpaceKPZ.Polymer
