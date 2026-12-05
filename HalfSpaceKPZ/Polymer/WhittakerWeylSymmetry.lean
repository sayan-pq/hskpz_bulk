module

public import HalfSpaceKPZ.Polymer.WhittakerSpectralPairing

/-! # Weyl symmetry from the regulated Whittaker Gram formula -/

public section

open Filter Finset MeasureTheory Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private theorem integral_grskImaginaryWhittaker_gram_perm {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (x y : Fin (n+1) → ℝ) :
    (∫ d, (grskWhittakerGramWeight 1 d:ℂ)*grskImaginaryWhittaker (y ∘ σ) d*
      conj (grskImaginaryWhittaker x d)) =
    ∫ d, (grskWhittakerGramWeight 1 d:ℂ)*grskImaginaryWhittaker y d*
      conj (grskImaginaryWhittaker x d) := by
  simp only [grskImaginaryWhittaker,integral_grskWhittakerGramWeight_mul one_pos,
    log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,Function.comp_apply]
  exact σ.bijective.prod_comp (fun i ↦ ∏ j, Complex.Gamma (whittakerGramDifference 1 (x j) (y i)))

private theorem integrable_grskImaginaryWhittaker_gram {n : ℕ} (x y : Fin (n+1) → ℝ) :
    Integrable (fun d ↦ (grskWhittakerGramWeight 1 d:ℂ)*grskImaginaryWhittaker x d*
      conj (grskImaginaryWhittaker y d)) := by
  have m (z : Fin (n+1) → ℝ) : Measurable (grskImaginaryWhittaker z) := by
    change Measurable (Function.uncurry (grskImaginaryWhittaker (n := n)) ∘
      fun d : GRSKAnchorDiag (n+1) ↦ (z,d))
    exact measurable_uncurry_grskImaginaryWhittaker.comp (measurable_const.prodMk measurable_id)
  have hW : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ (grskWhittakerGramWeight 1 d:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_grskWhittakerGramWeight 1).measurable
  refine (integrable_grskWhittakerGramWeight_mul_zero_sq n one_pos).mono'
    (((hW.mul (m x)).mul (Complex.continuous_conj.measurable.comp (m y))).aestronglyMeasurable)
    (ae_of_all _ fun d ↦ ?_)
  simp only [norm_mul,Complex.norm_real,Complex.norm_conj,
    Real.norm_of_nonneg (show 0 ≤ grskWhittakerGramWeight 1 d from exp_nonneg _),pow_two,mul_assoc]
  have h (z : Fin (n+1) → ℝ) : ‖grskImaginaryWhittaker z d‖ ≤ ‖grskImaginaryWhittaker (fun _ ↦ 0) d‖ := by
    have hz : grskImaginaryWhittaker (fun _ : Fin (n+1) ↦ 0) d =
        grskComplexWhittakerIntegral (fun _ ↦ 0) d := by simp [grskImaginaryWhittaker]
    rw [hz]
    exact (norm_grskComplexWhittakerIntegral_imaginary_le z d).trans (Complex.re_le_norm _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h x) (h y) (norm_nonneg _) (norm_nonneg _)) (exp_nonneg _)

/-- Permuting any fixed imaginary spectrum leaves its logarithmic physical
Whittaker function unchanged almost everywhere. -/
theorem grskImaginaryWhittaker_perm_ae {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (x : Fin (n+1) → ℝ) : grskImaginaryWhittaker (x ∘ σ) =ᵐ[volume] grskImaginaryWhittaker x := by
  let K := grskImaginaryWhittaker (x ∘ σ)
  let L := grskImaginaryWhittaker x
  let W (d : GRSKAnchorDiag (n+1)) := grskWhittakerGramWeight 1 d
  let D (d : GRSKAnchorDiag (n+1)) := (W d:ℂ)*(K d-L d)*conj (K d-L d)
  let C (F G : GRSKAnchorDiag (n+1) → ℂ) (d : GRSKAnchorDiag (n+1)) := (W d:ℂ)*F d*conj (G d)
  have hW (d : GRSKAnchorDiag (n+1)) : 0 < W d := exp_pos _
  have hD (d : GRSKAnchorDiag (n+1)) : D d = ((W d*‖K d-L d‖^2:ℝ):ℂ) := by
    dsimp only [D]
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  have hExp : D = C K K - C L K - (C K L - C L L) := by
    funext d
    simp only [D,C,Pi.sub_apply,map_sub]
    ring
  have hKK : Integrable (C K K) := integrable_grskImaginaryWhittaker_gram (x ∘ σ) (x ∘ σ)
  have hLK : Integrable (C L K) := integrable_grskImaginaryWhittaker_gram x (x ∘ σ)
  have hKL : Integrable (C K L) := integrable_grskImaginaryWhittaker_gram (x ∘ σ) x
  have hLL : Integrable (C L L) := integrable_grskImaginaryWhittaker_gram x x
  have hI : Integrable D := hExp ▸ ((hKK.sub hLK).sub (hKL.sub hLL))
  have hZ : (∫ d, D d) = 0 := by
    let hSplit := integral_sub (hKK.sub hLK) (hKL.sub hLL)
    have hLeft : (∫ d, (C K K - C L K) d) = (∫ d, C K K d) - (∫ d, C L K d) := integral_sub hKK hLK
    have hRight : (∫ d, (C K L - C L L) d) = (∫ d, C K L d) - (∫ d, C L L d) := integral_sub hKL hLL
    rw [hLeft,hRight] at hSplit
    rw [hExp]
    apply hSplit.trans
    dsimp only [C,K,L,W]
    rw [integral_grskImaginaryWhittaker_gram_perm σ (x ∘ σ) x,
      integral_grskImaginaryWhittaker_gram_perm σ x x]
    simp
  have hReal : Integrable (fun d ↦ W d*‖K d-L d‖^2) := by
    simpa only [hD,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (hW _).le (sq_nonneg _))] using hI.norm
  have hRealZ : (∫ d, W d*‖K d-L d‖^2) = 0 := by
    apply Complex.ofReal_injective
    simpa only [hD,integral_complex_ofReal,Complex.ofReal_zero] using hZ
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun d ↦ mul_nonneg (hW d).le (sq_nonneg _)) hReal).mp hRealZ]
    with d hd
  have hp := (mul_eq_zero.mp hd).resolve_left (hW d).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

/-- The forward Whittaker integral is invariant under every spectral permutation. -/
theorem grskWhittakerTransform_comp_perm {n : ℕ} (F : GRSKAnchorDiag (n+1) → ℂ)
    (σ : Equiv.Perm (Fin (n+1))) (x : Fin (n+1) → ℝ) :
    grskWhittakerTransform F (x ∘ σ) = grskWhittakerTransform F x := by
  apply integral_congr_ae
  filter_upwards [grskImaginaryWhittaker_perm_ae σ x] with d hd
  exact congrArg (fun z ↦ F d*conj z) hd

end HalfSpaceKPZ.Polymer
