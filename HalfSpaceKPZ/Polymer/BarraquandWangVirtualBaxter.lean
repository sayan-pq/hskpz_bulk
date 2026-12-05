module

public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleSpectral

/-! # Exact spectral action of the normalized Baxter smoothing on the left boundary -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

set_option maxHeartbeats 550000

namespace HalfSpaceKPZ.Polymer

@[expose] def bwVirtualBaxterLink {n : ℕ} (p : ℝ) (x y : GRSKAnchorDiag (n+1)) : ℂ :=
  whittakerNormalizedBaxterKernel p (-x) (-y)

theorem bwVirtualBaxterLink_eq_stripLink {n : ℕ} (p : ℝ) (x y : GRSKAnchorDiag (n+1)) :
    bwVirtualBaxterLink p x y = ((Complex.Gamma (p:ℂ))^(n+1))⁻¹ *
      bwStripLink p x (fun i ↦ y i-log p) := by
  unfold bwVirtualBaxterLink whittakerNormalizedBaxterKernel bwStripLink
  have he : (fun i ↦ -y i+log p) = (fun i : Fin (n+1) ↦ -(y i-log p)) := by
    funext i
    ring
  simp only [Pi.neg_apply,he]
  rfl

theorem measurable_bwVirtualBaxterLink {n : ℕ} (p : ℝ) :
    Measurable (fun z : GRSKAnchorDiag (n+1) × GRSKAnchorDiag (n+1) ↦ bwVirtualBaxterLink p z.1 z.2) := by
  let X := GRSKAnchorDiag (n+1)
  let G (z : X × X) : X × X := (z.1,fun i ↦ z.2 i-log p)
  have mG : Measurable G := measurable_fst.prodMk (Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).sub_const _)
  simp_rw [bwVirtualBaxterLink_eq_stripLink]
  apply measurable_const.mul
  change Measurable ((fun z : X × X ↦ bwStripLink p z.1 z.2) ∘ G)
  exact (measurable_bwStripLink (n := n) p).comp mG

theorem ofReal_norm_bwVirtualBaxterLink {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x y : GRSKAnchorDiag (n+1)) :
    (‖bwVirtualBaxterLink p x y‖:ℂ) = bwVirtualBaxterLink p x y := by
  rw [bwVirtualBaxterLink_eq_stripLink,norm_mul,Complex.ofReal_mul,ofReal_norm_bwStripLink,
    norm_inv,norm_pow,Complex.Gamma_ofReal,Complex.norm_real,Real.norm_of_nonneg (Real.Gamma_pos_of_pos hp).le,
    Complex.ofReal_inv,Complex.ofReal_pow]

/-- Apply the normalized, recentered Baxter link to a left profile. -/
@[expose] def bwBaxterSmoothLeft {n : ℕ} (p : ℝ) (f : GRSKAnchorDiag (n+1) → ℂ) :
    GRSKAnchorDiag (n+1) → ℂ := fun y ↦ ∫ x, bwVirtualBaxterLink p x y*f x

theorem measurable_bwBaxterSmoothLeft {n : ℕ} (p : ℝ) {f : GRSKAnchorDiag (n+1) → ℂ}
    (mf : Measurable f) : Measurable (bwBaxterSmoothLeft p f) :=
  ((measurable_bwVirtualBaxterLink p).mul (mf.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable

@[expose] def bwVirtualBaxterMultiplier {n : ℕ} (p : ℝ) (ξ : Fin (n+1) → ℝ) : ℂ :=
  ∏ i, Complex.exp ((log p:ℂ)*((ξ i:ℂ)*Complex.I)) *
    Complex.Gamma ((p:ℂ)-(ξ i:ℂ)*Complex.I) / Complex.Gamma (p:ℂ)

private theorem integral_bwVirtualBaxter_whittaker {n : ℕ} (p : ℝ) (β : Fin (n+1) → ℂ)
    (hβ : ∀ i, 0 < ((p:ℂ)+β i).re) (x : GRSKAnchorDiag (n+1)) :
    Integrable (fun y ↦ bwVirtualBaxterLink p x y*grskComplexWhittakerIntegral β y) ∧
      (∫ y, bwVirtualBaxterLink p x y*grskComplexWhittakerIntegral β y) =
        (∏ i, Complex.exp (-(log p:ℂ)*β i) * Complex.Gamma ((p:ℂ)+β i) /
          Complex.Gamma (p:ℂ)) * grskComplexWhittakerIntegral β x := by
  let X := GRSKAnchorDiag (n+1)
  let E := MeasurableEquiv.neg X
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg volume
  let F (y : X) := whittakerNormalizedBaxterKernel p (-x) y*grskComplexWhittakerIntegral β (-y)
  have hF (y : X) : F (E y) = bwVirtualBaxterLink p x y*grskComplexWhittakerIntegral β y := by
    change whittakerNormalizedBaxterKernel p (-x) (-y)*grskComplexWhittakerIntegral β (-(-y)) = _
    rw [neg_neg]
    rfl
  have h := integral_whittakerNormalizedBaxterKernel_grskComplexWhittakerIntegral p β hβ (-x)
  have hi : Integrable F := h.1
  have hj := h.2
  constructor
  · exact (hE.integrable_comp_of_integrable hi).congr (ae_of_all _ hF)
  calc
    _ = ∫ y, F (E y) := integral_congr_ae (ae_of_all _ fun y ↦ (hF y).symm)
    _ = ∫ z, F z := hE.integral_comp' F
    _ = _ := by
      change (∫ z, F z) = _ at hj ⊢
      have he : (fun i : Fin (n+1) ↦ -(-x) i) = x := by
        funext i
        simp only [Pi.neg_apply,neg_neg]
      rw [he] at hj
      exact hj

private theorem integral_norm_bwVirtualBaxter_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x : GRSKAnchorDiag (n+1)) :
    let W := grskImaginaryWhittaker (n := n) (fun _ ↦ 0)
    Integrable (fun y ↦ ‖bwVirtualBaxterLink p x y‖*‖W y‖) ∧
      (∫ y, ‖bwVirtualBaxterLink p x y‖*‖W y‖) = ‖W x‖ := by
  intro W
  have hW (y : GRSKAnchorDiag (n+1)) :
      (‖W y‖:ℂ) = grskComplexWhittakerIntegral (fun _ ↦ 0) y := by
    unfold W grskImaginaryWhittaker
    simp only [Complex.ofReal_zero,zero_mul]
    simpa only [Complex.ofReal_zero] using
      ofReal_norm_grskComplexWhittakerIntegral_real (fun _ : Fin (n+1) ↦ 0) y
  obtain ⟨hi,hj⟩ := integral_bwVirtualBaxter_whittaker p (fun _ : Fin (n+1) ↦ 0)
    (fun _ ↦ by simpa only [add_zero,Complex.ofReal_re] using hp) x
  have hEq (y : GRSKAnchorDiag (n+1)) : (‖bwVirtualBaxterLink p x y‖*‖W y‖:ℝ) =
      ‖bwVirtualBaxterLink p x y*grskComplexWhittakerIntegral (fun _ ↦ 0) y‖ := by
    rw [norm_mul,← hW,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  constructor
  · simpa only [← hEq] using hi.norm
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have hGamma : Complex.Gamma (p:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hp)
    simp only [Complex.ofReal_mul,ofReal_norm_bwVirtualBaxterLink hp,hW,hj,mul_zero,
      Complex.exp_zero,one_mul,add_zero,div_self hGamma,prod_const_one]

/-- Normalized smoothing preserves the absolute zero-parameter envelope
and acts on the left transform by the forward recentered Gamma product. -/
theorem bwBaxterSmoothLeft_envelope_transform {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : GRSKAnchorDiag (n+1) → ℂ} (mf : Measurable f)
    (hf : Integrable (fun x ↦ ‖f x‖*‖grskImaginaryWhittaker (fun _ ↦ 0) x‖)) :
    Integrable (fun y ↦ ‖bwBaxterSmoothLeft p f y‖*‖grskImaginaryWhittaker (fun _ ↦ 0) y‖) ∧
      ∀ ξ : Fin (n+1) → ℝ,
        grskWhittakerTransform (bwBaxterSmoothLeft p f) ξ =
          bwVirtualBaxterMultiplier p ξ * grskWhittakerTransform f ξ := by
  let X := GRSKAnchorDiag (n+1)
  let W := grskImaginaryWhittaker (n := n) (fun _ ↦ 0)
  have mW : Measurable W := measurable_grskComplexWhittakerIntegral _
  let K (z : X × X) := bwVirtualBaxterLink p z.1 z.2
  have mK : Measurable K := measurable_bwVirtualBaxterLink p
  let G (z : X × X) := ‖K z‖*‖W z.2‖*‖f z.1‖
  have mG : Measurable G := (mK.norm.mul (mW.comp measurable_snd).norm).mul (mf.comp measurable_fst).norm
  have hG (z : X × X) : 0 ≤ G z := by dsimp [G]; positivity
  have hGI : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff mG.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x ↦ ?_),?_⟩
    · change Integrable (fun y ↦ ‖bwVirtualBaxterLink p x y‖*‖W y‖*‖f x‖)
      exact (integral_norm_bwVirtualBaxter_zero hp x).1.mul_const ‖f x‖
    have he (x : X) : (∫ y, ‖G (x,y)‖) = ‖f x‖*‖W x‖ := by
      simp_rw [norm_of_nonneg (hG _)]
      change (∫ y, ‖bwVirtualBaxterLink p x y‖*‖W y‖*‖f x‖) = _
      rw [integral_mul_const,(integral_norm_bwVirtualBaxter_zero hp x).2,mul_comm]
    simp_rw [he]
    exact hf
  constructor
  · have hI := hGI.integral_norm_prod_right
    apply hI.mono' ((measurable_bwBaxterSmoothLeft p mf).norm.mul mW.norm).aestronglyMeasurable
    refine ae_of_all _ (fun y ↦ ?_)
    change ‖‖bwBaxterSmoothLeft p f y‖*‖W y‖‖ ≤ ∫ x, ‖G (x,y)‖
    rw [norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    unfold bwBaxterSmoothLeft
    calc
      _ ≤ (∫ x, ‖bwVirtualBaxterLink p x y*f x‖)*‖W y‖ :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)
      _ = _ := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        refine ae_of_all _ (fun x ↦ ?_)
        simp only [G,K,norm_mul,norm_norm]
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
    let J (z : X × X) := (K z*f z.1)*V z.2
    have mJ : Measurable J := (mK.mul (mf.comp measurable_fst)).mul (mV.comp measurable_snd)
    have hJ : Integrable J (volume.prod volume) := hGI.mono' mJ.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        simp only [J,G,norm_mul]
        calc
          _ ≤ ‖K z‖*‖f z.1‖*‖W z.2‖ := mul_le_mul_of_nonneg_left (hV _) (by positivity)
          _ = _ := by ring)
    let M := bwVirtualBaxterMultiplier p ξ
    have hβ (i : Fin (n+1)) : 0 < ((p:ℂ)+β i).re := by
      simpa only [β,Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,neg_zero,add_zero] using hp
    have hVInt (x : X) : (∫ y, K (x,y)*V y) = M*V x := by
      simpa only [K,V,M,β,bwVirtualBaxterMultiplier,neg_mul_neg,← sub_eq_add_neg] using
        (integral_bwVirtualBaxter_whittaker p β hβ x).2
    unfold grskWhittakerTransform
    change (∫ y, bwBaxterSmoothLeft p f y * conj (grskImaginaryWhittaker ξ y)) =
      M * ∫ x, f x*conj (grskImaginaryWhittaker ξ x)
    simp_rw [hV₀]
    calc
      _ = ∫ z, J z ∂(volume.prod volume) := by
        rw [integral_prod_symm J hJ]
        exact integral_congr_ae (ae_of_all _ fun y ↦ (integral_mul_const _ _).symm)
      _ = ∫ x, M*(f x*V x) := by
        rw [integral_prod J hJ]
        refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
        have he (y : X) : J (x,y) = f x*(K (x,y)*V y) := by dsimp [J]; ring
        simp_rw [he]
        rw [integral_const_mul,hVInt]
        ring
      _ = _ := integral_const_mul _ _

end HalfSpaceKPZ.Polymer
