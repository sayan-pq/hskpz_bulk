import AggarwalHuang.GaussianShiftedPoleIntegral
import AggarwalHuang.DysonCircularPhaseResidue
import AggarwalHuang.VerticalGraphEntire
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The mass of a truncated pole at transverse circle crossings

Tonelli's theorem removes the imaginary translation of each vertical
slice.  On each open semicircle, the real-coordinate change of variables
has Jacobian `|r sin θ|`.  Thus transversality controls the full mass by
twice the planar truncated-pole mass.
-/

namespace AggarwalHuang

open Set Complex MeasureTheory
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

private theorem transverse_cos_lintegral_half {r c R κ : ℝ}
    (hκ : 0 < κ) (F : ℝ → ℝ≥0∞) (hSupport : ∀ x, R ≤ |x| → F x = 0)
    (hTrans : ∀ θ ∈ Icc (-Real.pi) Real.pi, |c-r*Real.cos θ| < R → κ ≤ |r*Real.sin θ|)
    (S : Set ℝ) (hS : MeasurableSet S) (hRange : S ⊆ Icc (-Real.pi) Real.pi)
    (hInj : InjOn (fun θ => c-r*Real.cos θ) S) :
    (∫⁻ θ in S, F (c-r*Real.cos θ)) ≤ (ENNReal.ofReal κ)⁻¹*(∫⁻ x, F x) := by
  have hk0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.mpr hκ).ne'
  have hDeriv (θ : ℝ) : HasDerivAt (fun θ => c-r*Real.cos θ) (r*Real.sin θ) θ := by
    convert ((Real.hasDerivAt_cos θ).const_mul r).const_sub c using 1
    ring
  have hDom : (∫⁻ θ in S, ENNReal.ofReal κ*F (c-r*Real.cos θ)) ≤
      ∫⁻ θ in S, ENNReal.ofReal (|r*Real.sin θ|)*F (c-r*Real.cos θ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with θ hθ
    by_cases hg : |c-r*Real.cos θ| < R
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hTrans θ (hRange hθ) hg)) _
    · rw [hSupport _ (le_of_not_gt hg),mul_zero,mul_zero]
  calc
    _ = (ENNReal.ofReal κ)⁻¹*(∫⁻ θ in S, ENNReal.ofReal κ*F (c-r*Real.cos θ)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,
        ENNReal.inv_mul_cancel hk0 ENNReal.ofReal_ne_top,one_mul]
    _ ≤ (ENNReal.ofReal κ)⁻¹*(∫⁻ θ in S,
        ENNReal.ofReal (|r*Real.sin θ|)*F (c-r*Real.cos θ)) := mul_le_mul_right hDom _
    _ = (ENNReal.ofReal κ)⁻¹*(∫⁻ x in (fun θ => c-r*Real.cos θ) '' S, F x) := by
      rw [lintegral_image_eq_lintegral_abs_deriv_mul hS
        (fun θ _ => (hDeriv θ).hasDerivWithinAt) hInj]
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

theorem lintegral_circle_cos_le_of_transverse_support {r c R κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (F : ℝ → ℝ≥0∞)
    (hSupport : ∀ x, R ≤ |x| → F x = 0)
    (hTrans : ∀ θ ∈ Icc (-Real.pi) Real.pi, |c-r*Real.cos θ| < R → κ ≤ |r*Real.sin θ|) :
    (∫⁻ θ in Ioc (-Real.pi) Real.pi, F (c-r*Real.cos θ)) ≤
      2*((ENNReal.ofReal κ)⁻¹*(∫⁻ x, F x)) := by
  let S₁ := Ioo (-Real.pi) 0
  let S₂ := Ioo 0 Real.pi
  have hInj₂ : InjOn (fun θ => c-r*Real.cos θ) S₂ := by
    intro θ hθ φ hφ hEq
    apply Real.strictAntiOn_cos.injOn ⟨hθ.1.le,hθ.2.le⟩ ⟨hφ.1.le,hφ.2.le⟩
    nlinarith only [hEq,hr]
  have hInj₁ : InjOn (fun θ => c-r*Real.cos θ) S₁ := by
    intro θ hθ φ hφ hEq
    have hCos : Real.cos (-θ)=Real.cos (-φ) := by
      simp only [Real.cos_neg]
      nlinarith only [hEq,hr]
    have hNeg := Real.strictAntiOn_cos.injOn
      (show -θ∈Icc 0 Real.pi from ⟨by linarith only [hθ.2],by linarith only [hθ.1]⟩)
      (show -φ∈Icc 0 Real.pi from ⟨by linarith only [hφ.2],by linarith only [hφ.1]⟩) hCos
    linarith only [hNeg]
  have h₁ := transverse_cos_lintegral_half hκ F hSupport hTrans S₁ measurableSet_Ioo
    (fun θ hθ => ⟨hθ.1.le,by linarith only [hθ.2,Real.pi_pos]⟩) hInj₁
  have h₂ := transverse_cos_lintegral_half hκ F hSupport hTrans S₂ measurableSet_Ioo
    (fun θ hθ => ⟨by linarith only [hθ.1,Real.pi_pos],hθ.2.le⟩) hInj₂
  have hAE : (Ioc (-Real.pi) Real.pi : Set ℝ) =ᵐ[(volume : Measure ℝ)] (S₁∪S₂ : Set ℝ) := by
    filter_upwards [(countable_singleton (0:ℝ)).ae_notMem (volume : Measure ℝ),
      (countable_singleton Real.pi).ae_notMem (volume : Measure ℝ)] with θ h0 hπ
    simp only [mem_singleton_iff] at h0 hπ
    change (-Real.pi < θ ∧ θ ≤ Real.pi) ↔
      ((-Real.pi < θ ∧ θ < 0) ∨ (0 < θ ∧ θ < Real.pi))
    constructor
    · intro hθ
      rcases lt_or_gt_of_ne h0 with hNeg | hPos
      · exact Or.inl ⟨hθ.1,hNeg⟩
      · exact Or.inr ⟨hPos,lt_of_le_of_ne hθ.2 hπ⟩
    · rintro (hθ|hθ)
      · exact ⟨hθ.1,by linarith only [hθ.2,Real.pi_pos]⟩
      · exact ⟨by linarith only [hθ.1,Real.pi_pos],hθ.2.le⟩
  rw [Measure.restrict_congr_set hAE]
  exact (lintegral_union_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

theorem integrable_circleVerticalTruncatedPole_and_integral_le {r c R κ : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hκ : 0 < κ)
    (hTrans : ∀ θ ∈ Icc (-Real.pi) Real.pi, |c-r*Real.cos θ| < R → κ ≤ |r*Real.sin θ|) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let J (p : ℝ×ℝ) := truncatedComplexPole R 0 (verticalLinePoint c p.2-circleMap 0 r p.1)
    Integrable J (μ.prod volume) ∧
      (∫ p : ℝ×ℝ, J p ∂μ.prod volume) ≤ 4*Real.pi*R/κ := by
  intro μ J
  let P (p : ℝ×ℝ) := truncatedComplexPole R 0 (Complex.measurableEquivRealProd.symm p)
  let F (x : ℝ) := ∫⁻ a : ℝ, ENNReal.ofReal (P (x,a))
  have hPoleM : Measurable (truncatedComplexPole R 0) := by
    unfold truncatedComplexPole
    apply Measurable.ite
    · exact measurableSet_lt (by fun_prop) measurable_const
    · fun_prop
    · exact measurable_const
  have hPM : Measurable P := hPoleM.comp Complex.measurableEquivRealProd.symm.measurable
  have hJM : Measurable J := hPoleM.comp (by unfold verticalLinePoint; fun_prop)
  have hJn (p : ℝ×ℝ) : 0 ≤ J p := by unfold J truncatedComplexPole; split_ifs <;> positivity
  have hPn (p : ℝ×ℝ) : 0 ≤ P p := by unfold P truncatedComplexPole; split_ifs <;> positivity
  have hSupport (x : ℝ) (hx : R ≤ |x|) : F x=0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro a
    have hNorm : R ≤ ‖Complex.measurableEquivRealProd.symm (x,a)‖ :=
      hx.trans (by simpa using Complex.abs_re_le_norm (Complex.measurableEquivRealProd.symm (x,a)))
    simp only [P,truncatedComplexPole,sub_zero,if_neg (not_lt.mpr hNorm),ENNReal.ofReal_zero,
      Pi.zero_apply]
  have hTotal : (∫⁻ x, F x) = ENNReal.ofReal (2*Real.pi*R) := by
    change (∫⁻ x, ∫⁻ a, ENNReal.ofReal (P (x,a))) = _
    rw [lintegral_lintegral hPM.ennreal_ofReal.aemeasurable]
    change (∫⁻ p : ℝ×ℝ, ENNReal.ofReal (P p) ∂((volume : Measure ℝ).prod volume)) = _
    have hMP : MeasurePreserving Complex.measurableEquivRealProd.symm
        ((volume : Measure ℝ).prod volume) (volume : Measure ℂ) := by
      simpa only [←Measure.volume_eq_prod] using Complex.volume_preserving_equiv_real_prod.symm
    rw [show (∫⁻ p : ℝ×ℝ, ENNReal.ofReal (P p) ∂((volume : Measure ℝ).prod volume)) =
        ∫⁻ z : ℂ, ENNReal.ofReal (truncatedComplexPole R 0 z) from
      hMP.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
        (fun z : ℂ => ENNReal.ofReal (truncatedComplexPole R 0 z))]
    rw [←ofReal_integral_eq_lintegral_ofReal (integrable_truncatedComplexPole hR 0)
      (ae_of_all _ (fun z => by unfold truncatedComplexPole; split_ifs <;> positivity)),
      integral_truncatedComplexPole hR 0]
  have hSlice (θ : ℝ) : (∫⁻ a, ENNReal.ofReal (J (θ,a))) = F (c-r*Real.cos θ) := by
    have hEq (a : ℝ) : J (θ,a)=P (c-r*Real.cos θ,a-r*Real.sin θ) := by
      unfold J P
      congr 1
      apply Complex.ext
      · simp [verticalLinePoint,re_circleMap_zero]
      · simp [verticalLinePoint,im_circleMap_zero]
    simp_rw [hEq]
    exact lintegral_sub_right_eq_self
      (fun a : ℝ => ENNReal.ofReal (P (c-r*Real.cos θ,a))) (r*Real.sin θ)
  have hBound : (∫⁻ p : ℝ×ℝ, ENNReal.ofReal (J p) ∂μ.prod volume) ≤
      ENNReal.ofReal (4*Real.pi*R/κ) := by
    rw [lintegral_prod _ hJM.ennreal_ofReal.aemeasurable]
    simp_rw [hSlice]
    refine (lintegral_circle_cos_le_of_transverse_support hr hκ F hSupport hTrans).trans_eq ?_
    rw [hTotal,←ENNReal.ofReal_inv_of_pos hκ,←ENNReal.ofReal_mul (by positivity),
      show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  have hJI : Integrable J (μ.prod volume) :=
    (lintegral_ofReal_ne_top_iff_integrable hJM.aestronglyMeasurable (ae_of_all _ hJn)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
  refine ⟨hJI,?_⟩
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [←ofReal_integral_eq_lintegral_ofReal hJI (ae_of_all _ hJn),
    ENNReal.toReal_ofReal (integral_nonneg hJn),
    ENNReal.toReal_ofReal (by positivity)] at hReal
  exact hReal

end
end AggarwalHuang
