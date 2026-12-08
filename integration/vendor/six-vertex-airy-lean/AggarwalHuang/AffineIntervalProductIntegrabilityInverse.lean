import AggarwalHuang.AffineIntervalProductIntegrability

/-! # Physical joint integrability follows from the genuine signed affine pullback -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

private theorem affineInterval_image_Icc {a b c d : ℝ} (hcd : c < d) :
    affineIntervalParameter a b c d '' Icc c d=uIcc a b := by
  apply Subset.antisymm
  · rintro _ ⟨q,hq,rfl⟩
    exact affineIntervalParameter_mapsTo_uIcc hcd hq
  · have hC : ContinuousOn (affineIntervalParameter a b c d) (Icc c d) := by
      unfold affineIntervalParameter
      fun_prop
    by_cases hab : a ≤ b
    · simpa only [affineIntervalParameter_left,affineIntervalParameter_right _ _ _ _ hcd.ne,uIcc_of_le hab] using
        intermediate_value_Icc hcd.le hC
    · simpa only [affineIntervalParameter_left,affineIntervalParameter_right _ _ _ _ hcd.ne,uIcc_of_ge (le_of_not_ge hab)] using
        intermediate_value_Icc' hcd.le hC

theorem integrableOn_affineInterval_product_of_pullback
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (hab₁ : a₁ ≠ b₁) (hcd₁ : c₁ < d₁) (hab₂ : a₂ ≠ b₂) (hcd₂ : c₂ < d₂)
    (F : ℝ × ℝ → ℂ)
    (hNative : IntegrableOn (fun p : ℝ × ℝ =>
      (((b₁-a₁)/(d₁-c₁)*(b₂-a₂)/(d₂-c₂):ℝ):ℂ)*
        F (affineIntervalParameter a₁ b₁ c₁ d₁ p.1,affineIntervalParameter a₂ b₂ c₂ d₂ p.2))
      (Icc c₁ d₁ ×ˢ Icc c₂ d₂) (volume.prod volume)) :
    IntegrableOn F (uIcc a₁ b₁ ×ˢ uIcc a₂ b₂) (volume.prod volume) := by
  let Q₁ := affineIntervalParameter a₁ b₁ c₁ d₁
  let Q₂ := affineIntervalParameter a₂ b₂ c₂ d₂
  let k₁ := (b₁-a₁)/(d₁-c₁)
  let k₂ := (b₂-a₂)/(d₂-c₂)
  have hk₁ : k₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab₁.symm) (sub_ne_zero.mpr hcd₁.ne')
  have hk₂ : k₂ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab₂.symm) (sub_ne_zero.mpr hcd₂.ne')
  have hk : k₁*k₂ ≠ 0 := mul_ne_zero hk₁ hk₂
  have hCoeff : (b₁-a₁)/(d₁-c₁)*(b₂-a₂)/(d₂-c₂)=k₁*k₂ := by
    dsimp only [k₁,k₂]
    ring
  have hNative' : IntegrableOn (fun p : ℝ × ℝ => ((k₁*k₂:ℝ):ℂ)*F (Q₁ p.1,Q₂ p.2))
      (Icc c₁ d₁ ×ˢ Icc c₂ d₂) (volume.prod volume) := by
    simpa only [hCoeff] using hNative
  have hScaled := hNative'.const_mul (((|k₁*k₂|/(k₁*k₂):ℝ):ℂ))
  have hJac : IntegrableOn (fun p : ℝ × ℝ => |k₁*k₂| • F (twoParameterMap Q₁ Q₂ p))
      (Icc c₁ d₁ ×ˢ Icc c₂ d₂) (volume.prod volume) := by
    apply hScaled.congr
    exact ae_of_all _ fun p => by
      change ((|k₁*k₂|/(k₁*k₂):ℝ):ℂ)*(((k₁*k₂:ℝ):ℂ)*F (Q₁ p.1,Q₂ p.2))=
        |k₁*k₂| • F (twoParameterMap Q₁ Q₂ p)
      rw [←mul_assoc,←Complex.ofReal_mul,div_mul_cancel₀ _ hk,Complex.real_smul]
      rfl
  have hIff := integrableOn_twoParameter_image_iff Q₁ Q₂ (fun _ => k₁) (fun _ => k₂)
    (S₁ := Icc c₁ d₁) (S₂ := Icc c₂ d₂)
    measurableSet_Icc measurableSet_Icc
    (fun q _ => hasDerivAt_affineIntervalParameter a₁ b₁ c₁ d₁ q)
    (fun q _ => hasDerivAt_affineIntervalParameter a₂ b₂ c₂ d₂ q)
    (injective_affineIntervalParameter hab₁ hcd₁.ne).injOn
    (injective_affineIntervalParameter hab₂ hcd₂.ne).injOn F
  rw [show Q₁ '' Icc c₁ d₁=uIcc a₁ b₁ from affineInterval_image_Icc hcd₁,
    show Q₂ '' Icc c₂ d₂=uIcc a₂ b₂ from affineInterval_image_Icc hcd₂] at hIff
  exact hIff.mpr hJac

end
end AggarwalHuang
