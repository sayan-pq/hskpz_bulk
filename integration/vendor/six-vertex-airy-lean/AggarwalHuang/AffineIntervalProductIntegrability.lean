import AggarwalHuang.TwoParameterJacobian
import AggarwalHuang.PiecewiseAffineNullCrossing
import AggarwalHuang.DysonOrientedAffineNativeArc

/-! # Genuine joint integrability under two oriented affine interval changes -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem surjective_affineIntervalParameter {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    Function.Surjective (affineIntervalParameter a b c d) := by
  intro y
  refine ⟨c+(d-c)*(y-a)/(b-a),?_⟩
  unfold affineIntervalParameter
  field_simp [sub_ne_zero.mpr hab.symm,sub_ne_zero.mpr hcd.symm]
  ring

theorem integrableOn_affineInterval_product_pullback
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (hab₁ : a₁ ≠ b₁) (hcd₁ : c₁ < d₁) (hab₂ : a₂ ≠ b₂) (hcd₂ : c₂ < d₂)
    (F : ℝ×ℝ → ℂ)
    (hF : IntegrableOn F (uIcc a₁ b₁ ×ˢ uIcc a₂ b₂) (volume.prod volume)) :
    IntegrableOn (fun p : ℝ×ℝ => (((b₁-a₁)/(d₁-c₁)*(b₂-a₂)/(d₂-c₂):ℝ):ℂ)*
      F (affineIntervalParameter a₁ b₁ c₁ d₁ p.1,affineIntervalParameter a₂ b₂ c₂ d₂ p.2))
      (Icc c₁ d₁ ×ˢ Icc c₂ d₂) (volume.prod volume) := by
  let Q₁ := affineIntervalParameter a₁ b₁ c₁ d₁
  let Q₂ := affineIntervalParameter a₂ b₂ c₂ d₂
  let k₁ := (b₁-a₁)/(d₁-c₁)
  let k₂ := (b₂-a₂)/(d₂-c₂)
  let S := uIcc a₁ b₁ ×ˢ uIcc a₂ b₂
  let H := S.indicator F
  have hH : Integrable H (volume.prod volume) := hF.integrable_indicator (measurableSet_uIcc.prod measurableSet_uIcc)
  have hImage₁ : Q₁ '' (univ : Set ℝ)=univ := by
    simpa only [Set.image_univ,Q₁] using Set.range_eq_univ.mpr (surjective_affineIntervalParameter hab₁ hcd₁.ne)
  have hImage₂ : Q₂ '' (univ : Set ℝ)=univ := by
    simpa only [Set.image_univ,Q₂] using Set.range_eq_univ.mpr (surjective_affineIntervalParameter hab₂ hcd₂.ne)
  have hRaw := (integrableOn_twoParameter_image_iff Q₁ Q₂ (fun _ => k₁) (fun _ => k₂)
    MeasurableSet.univ MeasurableSet.univ (fun r _ => hasDerivAt_affineIntervalParameter a₁ b₁ c₁ d₁ r)
    (fun r _ => hasDerivAt_affineIntervalParameter a₂ b₂ c₂ d₂ r)
    (injective_affineIntervalParameter hab₁ hcd₁.ne).injOn (injective_affineIntervalParameter hab₂ hcd₂.ne).injOn H)
  have hJac : Integrable (fun p : ℝ×ℝ => |k₁*k₂| • H (twoParameterMap Q₁ Q₂ p)) (volume.prod volume) := by
    rw [hImage₁,hImage₂,univ_prod_univ,integrableOn_univ,integrableOn_univ] at hRaw
    exact hRaw.mp hH
  have hk₁ : k₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab₁.symm) (sub_ne_zero.mpr hcd₁.ne')
  have hk₂ : k₂ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab₂.symm) (sub_ne_zero.mpr hcd₂.ne')
  have hk : |k₁*k₂| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hk₁ hk₂)
  have hScaled := (hJac.const_mul (((k₁*k₂)/|k₁*k₂|:ℝ):ℂ)).integrableOn (s := Icc c₁ d₁ ×ˢ Icc c₂ d₂)
  apply hScaled.congr_fun_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have hIn : twoParameterMap Q₁ Q₂ p ∈ S :=
    ⟨affineIntervalParameter_mapsTo_uIcc hcd₁ hp.1,affineIntervalParameter_mapsTo_uIcc hcd₂ hp.2⟩
  dsimp only [H]
  rw [Set.indicator_of_mem hIn]
  simp only [Complex.real_smul]
  have hScalar : (((k₁*k₂)/|k₁*k₂|:ℝ):ℂ)*((|k₁*k₂|:ℝ):ℂ)=((k₁*k₂:ℝ):ℂ) := by
    rw [←Complex.ofReal_mul,div_mul_cancel₀ _ hk]
  change (((k₁*k₂)/|k₁*k₂|:ℝ):ℂ)*(((|k₁*k₂|:ℝ):ℂ)*F (Q₁ p.1,Q₂ p.2))=_
  rw [←mul_assoc,hScalar]
  congr 1
  dsimp only [k₁,k₂]
  push_cast
  ring

end
end AggarwalHuang
