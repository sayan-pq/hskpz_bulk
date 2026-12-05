module

public import HalfSpaceKPZ.Polymer.WhittakerComplexBumpStade
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity of finite independent log-gamma laws in the shapes -/

public section

open Filter Finset Real MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem integrable_logGamma_unnormalized {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ exp (-a*x-exp (-x))) := by
  have h := (integrable_complexLogInverseGammaWeight (z := (a:ℂ)) ha).norm
  simp only [complexLogInverseGammaWeight,Complex.norm_exp,Complex.sub_re,Complex.mul_re,
    Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  convert h using 1
  ext x
  congr 1
  ring

/-- Bounded tests against a finite product of logarithmic inverse-gamma
laws vary continuously with the shapes, uniformly away from zero. -/
theorem tendsto_integral_logGammaPi_of_shapes {ι : Type*} [Fintype ι]
    {shape : ℕ → ι → ℝ} {a : ι → ℝ} {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (ha : ∀ i, a i ∈ Icc l u) (hs : ∀ i, Tendsto (fun n ↦ shape n i) atTop (𝓝 (a i)))
    (hBox : ∀ᶠ n in atTop, ∀ i, shape n i ∈ Icc l u)
    (T : (ι → ℝ) → ℝ) (mT : Measurable T) (hT : ∀ x, ‖T x‖ ≤ 1) :
    Tendsto (fun n ↦ ∫ x, T x ∂((Measure.pi (fun i ↦ inverseGammaMeasure (shape n i))).map
      (fun w i ↦ log (w i)))) atTop
      (𝓝 (∫ x, T x ∂((Measure.pi (fun i ↦ inverseGammaMeasure (a i))).map (fun w i ↦ log (w i))))) := by
  let D (s x : ℝ) := (Real.Gamma s)⁻¹*exp (-s*x-exp (-x))
  let f (s : ι → ℝ) (x : ι → ℝ) := (∏ i, D (s i) (x i))*T x
  have hPos (v : ℝ) (hv : v ∈ Icc l u) : 0 < Real.Gamma v := Real.Gamma_pos_of_pos (hl.trans_le hv.1)
  have hΓ : ContinuousOn (fun v : ℝ ↦ (Real.Gamma v)⁻¹) (Icc l u) := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    have h : DifferentiableAt ℝ Real.Gamma v := by
      apply Real.differentiableAt_Gamma
      intro m hm
      linarith [Nat.cast_nonneg (α := ℝ) m,hl.trans_le hv.1]
    exact h.continuousAt.inv₀ (hPos v hv).ne'
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hΓ
  let B := 1+|C|
  have hB : 0 < B := by unfold B; positivity
  let g (x : ℝ) := B*(exp (-l*x-exp (-x))+exp (-u*x-exp (-x)))
  have hg : Integrable g := ((integrable_logGamma_unnormalized hl).add
    (integrable_logGamma_unnormalized (hl.trans_le hlu))).const_mul B
  have hD (v : ℝ) (hv : v ∈ Icc l u) (x : ℝ) : 0 ≤ D v x ∧ D v x ≤ g x := by
    constructor
    · unfold D
      exact mul_nonneg (inv_nonneg.mpr (hPos v hv).le) (exp_nonneg _)
    · have hΓv : (Real.Gamma v)⁻¹ ≤ B :=
        (hC (mem_image_of_mem _ hv)).trans (by unfold B; linarith [le_abs_self C])
      unfold D g
      refine (mul_le_mul_of_nonneg_right hΓv (exp_nonneg _)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hB.le
      rcases le_total 0 x with hx | hx
      · exact (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hv.1 hx])).trans
          (le_add_of_nonneg_right (exp_nonneg _))
      · exact (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonpos_right hv.2 hx])).trans
          (le_add_of_nonneg_left (exp_nonneg _))
  have hLaw (s : ι → ℝ) (hSn : ∀ i, s i ∈ Icc l u) :
      (∫ x, T x ∂((Measure.pi (fun i ↦ inverseGammaMeasure (s i))).map (fun w i ↦ log (w i)))) =
        ∫ x, f s x := by
    have hmap := map_log_scale_inverseGammaPi s (fun _ ↦ 1)
      (fun i ↦ hl.trans_le (hSn i).1) (fun _ ↦ one_pos)
    simp only [one_mul] at hmap
    rw [hmap]
    have hM : Measurable (fun x : ι → ℝ ↦ ∏ i, logInverseGammaDensity (s i) 1 (x i)) :=
      Finset.measurable_prod univ fun i _ ↦
        (measurable_logInverseGammaDensity (s i) 1).comp (measurable_pi_apply i)
    have hTop : ∀ᵐ x : ι → ℝ ∂volume, (∏ i, logInverseGammaDensity (s i) 1 (x i)) < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.prod_lt_top (fun i _ ↦ ENNReal.ofReal_lt_top)
    rw [integral_withDensity_eq_integral_toReal_smul hM hTop]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only [f]
    rw [ENNReal.toReal_prod,smul_eq_mul]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [logInverseGammaDensity,Real.one_rpow,one_div,one_mul,ENNReal.toReal_ofReal]
    exact (hD (s i) (hSn i) (x i)).1
  have mF (s : ι → ℝ) : Measurable (f s) := by
    unfold f
    apply Measurable.mul _ mT
    exact Finset.measurable_prod _ fun i _ ↦ by unfold D; fun_prop
  have hF : Tendsto (fun n ↦ ∫ x, f (shape n) x) atTop (𝓝 (∫ x, f a x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ι → ℝ ↦ ∏ i, g (x i))
      (Eventually.of_forall fun n ↦ (mF (shape n)).aestronglyMeasurable) ?_
      (Integrable.fintype_prod fun _ ↦ hg) ?_
    · filter_upwards [hBox] with n hn
      apply ae_of_all
      intro x
      unfold f
      rw [norm_mul,norm_prod]
      simp_rw [Real.norm_of_nonneg (hD _ (hn _) _).1]
      exact (mul_le_of_le_one_right (prod_nonneg fun i _ ↦ (hD _ (hn i) _).1) (hT x)).trans
        (prod_le_prod₀ (fun i _ ↦ (hD _ (hn i) _).1) (fun i _ ↦ (hD _ (hn i) _).2))
    · apply ae_of_all
      intro x
      unfold f
      refine (tendsto_finsetProd _ (fun i _ ↦ ?_)).mul tendsto_const_nhds
      have h₀ : Tendsto (fun n ↦ (Real.Gamma (shape n i))⁻¹) atTop (𝓝 (Real.Gamma (a i))⁻¹) := by
        have hc : Tendsto (shape · i) atTop (𝓝[Icc l u] (a i)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hs i,hBox.mono fun n hn ↦ hn i⟩
        exact (hΓ (a i) (ha i)).tendsto.comp hc
      exact h₀.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (((hs i).neg.mul_const (x i)).sub tendsto_const_nhds))
  rw [hLaw a ha]
  exact hF.congr' (hBox.mono fun n hn ↦ (hLaw _ hn).symm)

end HalfSpaceKPZ.Polymer
