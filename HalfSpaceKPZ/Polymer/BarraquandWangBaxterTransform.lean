module

public import HalfSpaceKPZ.Polymer.BarraquandWangBaxterStrip
public import HalfSpaceKPZ.Polymer.WhittakerForwardEnvelope

/-! # Exact spectral action of the right-oriented Baxter step -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

set_option maxHeartbeats 500000

namespace HalfSpaceKPZ.Polymer

private theorem integral_bwStripLink_whittaker {n : ℕ} (p : ℝ) (β : Fin (n+1) → ℂ)
    (hβ : ∀ i, 0 < ((p:ℂ)-β i).re) (y : GRSKAnchorDiag (n+1)) :
    Integrable (fun x ↦ bwStripLink p x y*grskComplexWhittakerIntegral β x) ∧
      (∫ x, bwStripLink p x y*grskComplexWhittakerIntegral β x) =
        (∏ i, Complex.Gamma ((p:ℂ)-β i))*grskComplexWhittakerIntegral β y := by
  let X := GRSKAnchorDiag (n+1)
  let E := MeasurableEquiv.neg X
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg volume
  let F (x : X) := whittakerBaxterKernel (p:ℂ) (whittakerLogCoordinates x)
    (whittakerLogCoordinates (-y))*grskComplexWhittakerIntegral β (-x)
  have hF (x : X) : F (E x) = bwStripLink p x y*grskComplexWhittakerIntegral β x := by
    unfold F bwStripLink
    change whittakerBaxterKernel (p:ℂ) (whittakerLogCoordinates (-x)) (whittakerLogCoordinates (-y)) *
      grskComplexWhittakerIntegral β (-(-x)) = _
    simp only [neg_neg]
    rfl
  obtain ⟨hi,hj⟩ := integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n (p:ℂ) β hβ (-y)
  have hiF : Integrable F := hi
  have hiC : Integrable (F ∘ E) := hE.integrable_comp_of_integrable hiF
  constructor
  · exact hiC.congr (ae_of_all _ hF)
  calc
    _ = ∫ x, F (E x) := integral_congr_ae (ae_of_all _ fun x ↦ (hF x).symm)
    _ = ∫ z, F z := hE.integral_comp' F
    _ = _ := by
      have he : (fun i : Fin (n+1) ↦ -(-y) i) = y := by
        funext i
        simp only [Pi.neg_apply,neg_neg]
      rw [he] at hj
      exact hj

private theorem integral_norm_bwStripLink_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    (y : GRSKAnchorDiag (n+1)) :
    let W := grskImaginaryWhittaker (n := n) (fun _ ↦ 0)
    Integrable (fun x ↦ ‖bwStripLink p x y‖*‖W x‖) ∧
      (∫ x, ‖bwStripLink p x y‖*‖W x‖) = (Real.Gamma p)^(n+1)*‖W y‖ := by
  intro W
  have hW (x : GRSKAnchorDiag (n+1)) :
      (‖W x‖:ℂ) = grskComplexWhittakerIntegral (fun _ ↦ 0) x := by
    unfold W grskImaginaryWhittaker
    simp only [Complex.ofReal_zero,zero_mul]
    simpa only [Complex.ofReal_zero] using
      ofReal_norm_grskComplexWhittakerIntegral_real (fun _ : Fin (n+1) ↦ 0) x
  obtain ⟨hi,hj⟩ := integral_bwStripLink_whittaker p (fun _ : Fin (n+1) ↦ 0)
    (fun _ ↦ by simpa only [sub_zero,Complex.ofReal_re] using hp) y
  have hEq (x : GRSKAnchorDiag (n+1)) : (‖bwStripLink p x y‖*‖W x‖:ℝ) =
      ‖bwStripLink p x y*grskComplexWhittakerIntegral (fun _ ↦ 0) x‖ := by
    rw [norm_mul,← hW,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  constructor
  · simpa only [← hEq] using hi.norm
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul,ofReal_norm_bwStripLink,hW,hj,Complex.ofReal_pow,
      sub_zero,Complex.Gamma_ofReal,prod_const,card_univ,Fintype.card_fin]

/-- One Baxter step preserves the absolute zero-parameter envelope and
multiplies the right profile transform by the adjoint Gamma product. -/
theorem bwStripRightStep_envelope_transform {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : GRSKAnchorDiag (n+1) → ℂ} (mf : Measurable f)
    (hf : Integrable (fun y ↦ ‖f y‖*‖grskImaginaryWhittaker (fun _ ↦ 0) y‖)) :
    Integrable (fun x ↦ ‖bwStripRightStep p f x‖*‖grskImaginaryWhittaker (fun _ ↦ 0) x‖) ∧
      ∀ ξ : Fin (n+1) → ℝ,
        grskWhittakerTransform (bwStripRightStep p f) ξ =
          (∏ i, Complex.Gamma ((p:ℂ)+(ξ i:ℂ)*Complex.I))*grskWhittakerTransform f ξ := by
  let X := GRSKAnchorDiag (n+1)
  let W := grskImaginaryWhittaker (n := n) (fun _ ↦ 0)
  have mW : Measurable W := measurable_grskComplexWhittakerIntegral _
  let K (z : X × X) := bwStripLink p z.1 z.2
  have mK : Measurable K := measurable_bwStripLink p
  let G (z : X × X) := ‖K z‖*‖W z.1‖*‖f z.2‖
  have mG : Measurable G := (mK.norm.mul (mW.comp measurable_fst).norm).mul (mf.comp measurable_snd).norm
  have hG (z : X × X) : 0 ≤ G z := by dsimp [G]; positivity
  have hGI : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff' mG.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y ↦ ?_),?_⟩
    · change Integrable (fun x ↦ ‖bwStripLink p x y‖*‖W x‖*‖f y‖)
      exact (integral_norm_bwStripLink_zero hp y).1.mul_const ‖f y‖
    have he (y : X) : (∫ x, ‖G (x,y)‖) = (Real.Gamma p)^(n+1)*(‖f y‖*‖W y‖) := by
      simp_rw [norm_of_nonneg (hG _)]
      change (∫ x, ‖bwStripLink p x y‖*‖W x‖*‖f y‖) = _
      rw [integral_mul_const,(integral_norm_bwStripLink_zero hp y).2]
      ring
    simp_rw [he]
    exact hf.const_mul _
  constructor
  · apply hGI.integral_prod_left.mono' ((measurable_bwStripRightStep p mf).norm.mul mW.norm).aestronglyMeasurable
    refine ae_of_all _ (fun x ↦ ?_)
    change ‖‖bwStripRightStep p f x‖*‖W x‖‖ ≤ ∫ y, G (x,y)
    rw [norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    unfold bwStripRightStep
    calc
      _ ≤ (∫ y, ‖bwStripLink p x y*f y‖)*‖W x‖ :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)
      _ = _ := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        refine ae_of_all _ (fun y ↦ ?_)
        simp only [G,K,norm_mul]
        ring
  · intro ξ
    let β : Fin (n+1) → ℂ := fun i ↦ -((ξ i:ℂ)*Complex.I)
    let V := grskComplexWhittakerIntegral β
    have mV : Measurable V := measurable_grskComplexWhittakerIntegral _
    have hV₀ (x : X) : conj (grskImaginaryWhittaker ξ x) = V x := by
      unfold V β grskImaginaryWhittaker
      rw [conj_grskComplexWhittakerIntegral]
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
    have hV (x : X) : ‖V x‖ ≤ ‖W x‖ := by
      rw [← hV₀,Complex.norm_conj]
      exact norm_grskImaginaryWhittaker_le_zero ξ x
    let J (z : X × X) := (K z*f z.2)*V z.1
    have mJ : Measurable J := (mK.mul (mf.comp measurable_snd)).mul (mV.comp measurable_fst)
    have hJ : Integrable J (volume.prod volume) := hGI.mono' mJ.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        simp only [J,G,norm_mul]
        calc
          _ ≤ ‖K z‖*‖f z.2‖*‖W z.1‖ := mul_le_mul_of_nonneg_left (hV _) (by positivity)
          _ = _ := by ring)
    let M := ∏ i, Complex.Gamma ((p:ℂ)+(ξ i:ℂ)*Complex.I)
    have hβ (i : Fin (n+1)) : 0 < ((p:ℂ)-β i).re := by
      simpa only [β,Complex.sub_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,neg_zero] using hp
    have hVInt (y : X) : (∫ x, K (x,y)*V x) = M*V y := by
      simpa only [K,V,M,β,sub_neg_eq_add] using (integral_bwStripLink_whittaker p β hβ y).2
    unfold grskWhittakerTransform
    change (∫ x, bwStripRightStep p f x * conj (grskImaginaryWhittaker ξ x)) =
      M * ∫ y, f y*conj (grskImaginaryWhittaker ξ y)
    simp_rw [hV₀]
    calc
      _ = ∫ z, J z ∂(volume.prod volume) := by
        rw [integral_prod J hJ]
        refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
        exact (integral_mul_const _ _).symm
      _ = ∫ y, M*(f y*V y) := by
        rw [integral_prod_symm J hJ]
        refine integral_congr_ae (ae_of_all _ (fun y ↦ ?_))
        have he (x : X) : J (x,y) = f y*(K (x,y)*V x) := by dsimp [J]; ring
        simp_rw [he]
        rw [integral_const_mul,hVInt]
        ring
      _ = _ := integral_const_mul _ _

end HalfSpaceKPZ.Polymer
