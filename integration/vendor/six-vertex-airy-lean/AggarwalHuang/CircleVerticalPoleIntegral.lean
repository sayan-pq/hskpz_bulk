import AggarwalHuang.VerticalPoleLogSlice
import AggarwalHuang.CircleCosLogIntegral
import AggarwalHuang.DysonCircularPhaseResidue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform integrability where a vertical line meets a circle
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem ae_ne_circle_cos {r : ℝ} (hr : 0<r) (c : ℝ) :
    ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)), c≠r*Real.cos θ := by
  let S : Set ℝ := {θ | θ∈Icc 0 Real.pi ∧ c=r*Real.cos θ}
  have hS : S.Subsingleton := by
    intro θ hθ φ hφ
    apply Real.strictAntiOn_cos.injOn hθ.1 hφ.1
    exact mul_left_cancel₀ hr.ne' (hθ.2.symm.trans hφ.2)
  let T := S∪Neg.neg '' S
  have hT : T.Countable := hS.countable.union (hS.countable.image Neg.neg)
  filter_upwards [ae_restrict_of_ae (hT.ae_notMem (volume : Measure ℝ)),
    ae_restrict_mem (μ:=volume) measurableSet_Ioc] with θ hθ hRange
  intro hEq
  have hAbs : |θ|∈S := by
    refine ⟨⟨abs_nonneg _,abs_le.mpr ⟨hRange.1.le,hRange.2⟩⟩,?_⟩
    simpa only [Real.cos_abs] using hEq
  apply hθ
  by_cases hPos : 0≤θ
  · exact Or.inl (by simpa only [abs_of_nonneg hPos] using hAbs)
  · exact Or.inr ⟨|θ|,hAbs,by rw [abs_of_neg (lt_of_not_ge hPos),neg_neg]⟩

theorem integrable_circle_vertical_compact_pole_and_integral_le {r c : ℝ}
    (hr : (1/2:ℝ)≤r) (hrHi : r≤2) (hc : |c|≤2) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let ν := (volume : Measure ℝ).restrict (Ioc (-2:ℝ) 2)
    let J (p : ℝ×ℝ) := ‖(verticalLinePoint c p.2-circleMap 0 r p.1)⁻¹‖
    Integrable J (μ.prod ν) ∧ (∫ p : ℝ×ℝ, J p ∂μ.prod ν)≤216 := by
  intro μ ν J
  let G (θ : ℝ) := 2+2*Real.log (8/|c-r*Real.cos θ|)
  have hrP : 0<r := by linarith only [hr]
  have hM : StronglyMeasurable J := by
    apply Measurable.stronglyMeasurable
    unfold J verticalLinePoint
    fun_prop
  have hCross := ae_ne_circle_cos hrP c
  have hSlice (θ : ℝ) (hθ : c≠r*Real.cos θ) :
      Integrable (fun a : ℝ => J (θ,a)) ν ∧ (∫ a : ℝ, J (θ,a) ∂ν)≤G θ := by
    let z := circleMap (0:ℂ) r θ
    have hz : ‖z‖=r := by simp only [z,norm_circleMap_zero,abs_of_pos hrP]
    have hIm : |z.im|≤2 := (Complex.abs_im_le_norm z).trans (hz.le.trans hrHi)
    have hReal : |c-z.re|≤4 := (abs_sub _ _).trans (by
      have hRe := (Complex.abs_re_le_norm z).trans (hz.le.trans hrHi)
      linarith only [hc,hRe])
    have hGap : c≠z.re := by simpa only [z,re_circleMap_zero] using hθ
    obtain ⟨hI,hB⟩ := integrable_shifted_verticalPoleSlice_and_integral_le hGap hIm hReal
    refine ⟨hI,hB.trans ?_⟩
    have hPos : 0 < |c-z.re| := abs_pos.mpr (sub_ne_zero.mpr hGap)
    have hLog : Real.log (4/|c-z.re|)≤Real.log (8/|c-z.re|) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hPos.le)
    dsimp only [G]
    rw [←re_circleMap_zero r θ]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hLog (by norm_num : (0:ℝ)≤2)) 2
  have hGI : Integrable G μ := by
    have hLog := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi)).mp
      (intervalIntegrable_log_div_abs_sub_mul_cos r c (-Real.pi) Real.pi)
    exact (integrable_const (2:ℝ)).add (hLog.const_mul 2)
  have hOuterM : AEStronglyMeasurable (fun θ : ℝ => ∫ a : ℝ, ‖J (θ,a)‖ ∂ν) μ :=
    hM.norm.integral_prod_right'.aestronglyMeasurable
  have hOuterI : Integrable (fun θ : ℝ => ∫ a : ℝ, ‖J (θ,a)‖ ∂ν) μ := by
    apply hGI.mono' hOuterM
    filter_upwards [hCross] with θ hθ
    rw [Real.norm_of_nonneg (integral_nonneg (fun a => norm_nonneg (J (θ,a))))]
    have hNonneg (a : ℝ) : ‖J (θ,a)‖=J (θ,a) := by
      apply Real.norm_of_nonneg
      dsimp only [J]
      exact norm_nonneg _
    simp_rw [hNonneg]
    exact (hSlice θ hθ).2
  have hJI : Integrable J (μ.prod ν) := (integrable_prod_iff hM.aestronglyMeasurable).2
    ⟨hCross.mono (fun θ hθ => (hSlice θ hθ).1),hOuterI⟩
  refine ⟨hJI,?_⟩
  rw [integral_prod J hJI]
  have hOuter : Integrable (fun θ : ℝ => ∫ a : ℝ, J (θ,a) ∂ν) μ := hJI.integral_prod_left
  have hBound : (∫ θ : ℝ, ∫ a : ℝ, J (θ,a) ∂ν ∂μ)≤∫ θ : ℝ, G θ ∂μ :=
    integral_mono_ae hOuter hGI (hCross.mono (fun θ hθ => (hSlice θ hθ).2))
  apply hBound.trans
  have hLogI := intervalIntegrable_log_div_abs_sub_mul_cos r c (-Real.pi) Real.pi
  have hLog := integral_log_div_abs_sub_mul_cos_le hr c
  change (∫ θ in Ioc (-Real.pi) Real.pi, G θ)≤216
  rw [←intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi)]
  unfold G
  rw [intervalIntegral.integral_add intervalIntegrable_const (hLogI.const_mul 2),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  nlinarith only [hLog,Real.pi_lt_four]

end
end AggarwalHuang
