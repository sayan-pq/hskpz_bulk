module

public import HalfSpaceKPZ.Polymer.AiryContraction
public import HalfSpaceKPZ.Polymer.AiryKernelTrace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Exact Airy synthesis energy and the Airy kernel projection -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped FourierTransform Topology

namespace HalfSpaceKPZ.Polymer

private abbrev AiryComplexL2 := Lp ℂ 2 (volume : Measure ℝ)

private theorem norm_sq_toLp_sub {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖hf.toLp f - hg.toLp g‖^2 = ∫ x : ℝ, ‖f x - g x‖^2 := by
  rw [← hf.toLp_sub hg, complexLp_norm_sq]
  exact integral_congr_ae ((hf.sub hg).coeFn_toLp.mono fun _ hx ↦
    congrArg (fun z : ℂ ↦ ‖z‖^2) hx)

private theorem tendsto_toLp_of_sq_sub {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ n, MemLp (f n) 2) (hg : MemLp g 2)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, ← norm_sq_toLp_sub (hf _) hg, sqrt_sq (norm_nonneg _), sqrt_zero] using
    (continuous_sqrt.tendsto (0 : ℝ)).comp h

private theorem norm_airyTiltedInput_le {v : ℝ → ℝ} (hv : ∀ x ≤ 0, v x = 0)
    {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : ‖airyTiltedInput a v x‖ ≤ ‖v x‖ := by
  rcases le_total x 0 with hx | hx
  · simp [airyTiltedInput, hv x hx]
  · rw [airyTiltedInput, Complex.norm_real, norm_mul, Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha hx]))

private theorem aestronglyMeasurable_airyTiltedInput {v : ℝ → ℝ}
    (hv : AEStronglyMeasurable v volume) (a : ℝ) :
    AEStronglyMeasurable (airyTiltedInput a v) volume :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable
    ((by fun_prop : Continuous (fun x : ℝ ↦ exp (-a*x))).aestronglyMeasurable.mul hv)

private theorem tendsto_airyTiltedInput_sq_sub {v : ℝ → ℝ} (hv : MemLp v 2)
    (hSupport : ∀ x ≤ 0, v x = 0) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (ha₀ : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖airyTiltedInput (a n) v x - airyTiltedInput 0 v x‖^2)
      atTop (𝓝 0) := by
  have hV : Integrable (fun x ↦ 4 * ‖v x‖^2) :=
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul _
  have h := tendsto_integral_of_dominated_convergence (fun x ↦ 4 * ‖v x‖^2)
    (F := fun n x ↦ ‖airyTiltedInput (a n) v x - airyTiltedInput 0 v x‖^2)
    (f := fun _ ↦ (0 : ℝ)) ?_ hV ?_ ?_
  · simpa only [integral_zero] using h
  · exact fun n ↦ ((aestronglyMeasurable_airyTiltedInput hv.aestronglyMeasurable (a n)).sub
      (aestronglyMeasurable_airyTiltedInput hv.aestronglyMeasurable 0)).norm.pow 2
  · intro n
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx := (norm_sub_le (airyTiltedInput (a n) v x) (airyTiltedInput 0 v x)).trans
      (add_le_add (norm_airyTiltedInput_le hSupport (ha n) x) (norm_airyTiltedInput_le hSupport le_rfl x))
    exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by ring)
  · apply ae_of_all
    intro x
    have hc : Continuous (fun b : ℝ ↦ ‖airyTiltedInput b v x - airyTiltedInput 0 v x‖^2) := by
      unfold airyTiltedInput
      fun_prop
    simpa only [Function.comp_def, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hc.tendsto 0).comp ha₀

private theorem fourier_sub_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g := by
  funext ξ
  simp only [Pi.sub_apply, Real.fourier_real_eq_integral_exp_smul, smul_sub]
  let k (x : ℝ) := Complex.exp ((↑(-2 * π * x * ξ) : ℂ) * Complex.I)
  have mk : AEStronglyMeasurable k volume := by unfold k; fun_prop
  have hk : ∀ᵐ x ∂volume, ‖k x‖ ≤ 1 := ae_of_all _ fun x ↦ by simp [k, Complex.norm_exp]
  exact integral_sub (hf.bdd_smul 1 mk hk) (hg.bdd_smul 1 mk hk)

private theorem norm_airyFourierMultiplier_le_oneThird {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ξ : ℝ) : ‖airyFourierMultiplier a ξ‖ ≤ exp (1/3) := by
  refine (norm_airyFourierMultiplier_le ha ξ).trans (exp_le_exp.mpr ?_)
  have h := pow_le_pow_left₀ ha ha' 3
  norm_num at h ⊢
  linarith

private theorem tendsto_airyFourierMultiplier_mul_sq_sub {g : ℝ → ℂ} (hg : MemLp g 2)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha' : ∀ n, a n ≤ 1) (ha₀ : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖(airyFourierMultiplier (a n) x - airyFourierMultiplier 0 x) * g x‖^2)
      atTop (𝓝 0) := by
  have hG : Integrable (fun x ↦ (2*exp (1/3))^2 * ‖g x‖^2) :=
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).const_mul _
  have h := tendsto_integral_of_dominated_convergence (fun x ↦ (2*exp (1/3))^2 * ‖g x‖^2)
    (F := fun n x ↦ ‖(airyFourierMultiplier (a n) x - airyFourierMultiplier 0 x) * g x‖^2)
    (f := fun _ ↦ (0 : ℝ)) ?_ hG ?_ ?_
  · simpa only [integral_zero] using h
  · intro n
    exact ((((continuous_airyFourierMultiplier (a n)).sub
      (continuous_airyFourierMultiplier 0)).aestronglyMeasurable).mul hg.aestronglyMeasurable).norm.pow 2
  · intro n
    apply ae_of_all
    intro x
    have hx := (norm_sub_le (airyFourierMultiplier (a n) x) (airyFourierMultiplier 0 x)).trans
      (add_le_add (norm_airyFourierMultiplier_le_oneThird (ha n) (ha' n) x)
        (norm_airyFourierMultiplier_le_oneThird le_rfl zero_le_one x))
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by ring)) (sq_nonneg _)
  · apply ae_of_all
    intro x
    have hc : Continuous (fun b : ℝ ↦ ‖(airyFourierMultiplier b x -
        airyFourierMultiplier 0 x) * g x‖^2) :=
      (((continuous_airyFourierMultiplier_height x).sub continuous_const).mul_const _).norm.pow 2
    simpa only [Function.comp_def, sub_self, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hc.tendsto 0).comp ha₀


/-- The Airy synthesis map preserves square-integrable energy for an
integrable input supported on the positive half-line. -/
theorem integral_sq_airySynthesis_eq {v : ℝ → ℝ} (hv₁ : Integrable v) (hv₂ : MemLp v 2)
    (hSupport : ∀ x ≤ 0, v x = 0) :
    Integrable (fun x ↦ airySynthesis v x ^ 2) ∧
      (∫ x, airySynthesis v x ^ 2) = ∫ x, v x ^ 2 := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ha' (n : ℕ) : a n ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ) + 1)).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have ha₀ : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g (b : ℝ) := airyTiltedInput b v
  have hg₁ (b : ℝ) (hb : 0 ≤ b) : Integrable (g b) :=
    hv₁.norm.mono' (aestronglyMeasurable_airyTiltedInput hv₁.aestronglyMeasurable b)
      (ae_of_all _ (norm_airyTiltedInput_le hSupport hb))
  have hg₂ (b : ℝ) (hb : 0 ≤ b) : MemLp (g b) 2 :=
    hv₂.of_le (aestronglyMeasurable_airyTiltedInput hv₂.aestronglyMeasurable b)
      (ae_of_all _ (norm_airyTiltedInput_le hSupport hb))
  let F (b : ℝ) := 𝓕 (g b)
  have hF (b : ℝ) (hb : 0 ≤ b) : MemLp (F b) 2 := memLp_fourier_integral (hg₁ b hb) (hg₂ b hb)
  let W (b ξ : ℝ) := airyFourierMultiplier b ξ
  let H (b ξ : ℝ) := W b ξ * F b ξ
  have hcH (b : ℝ) (hb : 0 ≤ b) : Continuous (H b) :=
    (continuous_airyFourierMultiplier b).mul (continuous_fourier_of_integrable (hg₁ b hb))
  have hH₁ (b : ℝ) (hb : 0 < b) : Integrable (H b) := by
    refine ((integrable_airyFourierMultiplier hb).norm.mul_const (∫ u, ‖g b u‖)).mono'
      (hcH b hb.le).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [show ‖H b ξ‖ = ‖W b ξ‖ * ‖F b ξ‖ from norm_mul _ _]
    exact mul_le_mul_of_nonneg_left (norm_fourier_le_integral_norm (g b) ξ) (norm_nonneg _)
  have hH₂ (b : ℝ) (hb : 0 ≤ b) : MemLp (H b) 2 := by
    refine ((hF b hb).const_mul (exp (b^3/3) : ℂ)).of_le (hcH b hb).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    change ‖W b ξ * F b ξ‖ ≤ ‖(exp (b^3/3) : ℂ) * F b ξ‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (norm_airyFourierMultiplier_le hb ξ) (norm_nonneg _)
  have hFLim : Tendsto (fun n ↦ ∫ ξ, ‖F (a n) ξ - F 0 ξ‖^2) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ ξ, ‖F (a n) ξ - F 0 ξ‖^2) =
        ∫ x, ‖g (a n) x - g 0 x‖^2 := by
      have h := integral_norm_sq_fourier_eq ((hg₁ _ (ha n).le).sub (hg₁ 0 le_rfl))
        ((hg₂ _ (ha n).le).sub (hg₂ 0 le_rfl))
      rw [fourier_sub_integrable (hg₁ _ (ha n).le) (hg₁ 0 le_rfl)] at h
      exact h
    simp_rw [he]
    exact tendsto_airyTiltedInput_sq_sub hv₂ hSupport a (fun n ↦ (ha n).le) ha₀
  have hWLim := tendsto_airyFourierMultiplier_mul_sq_sub (hF 0 le_rfl) a
    (fun n ↦ (ha n).le) ha' ha₀
  let C := exp (1/3)
  have hHLim : Tendsto (fun n ↦ ∫ ξ, ‖H (a n) ξ - H 0 ξ‖^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) (by simpa only [mul_zero, add_zero] using
        (hFLim.const_mul (2*C^2)).add (hWLim.const_mul 2))
    let f (ξ : ℝ) := (2*C^2) * ‖F (a n) ξ - F 0 ξ‖^2
    let w (ξ : ℝ) := 2 * ‖(W (a n) ξ - W 0 ξ) * F 0 ξ‖^2
    have iF : Integrable f := by
      have h := (hF (a n) (ha n).le).sub (hF 0 le_rfl)
      exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).const_mul _
    have iW : Integrable w := by
      let q (ξ : ℝ) := (W (a n) ξ - W 0 ξ) * F 0 ξ
      have hq : MemLp q 2 := by
        refine ((hF 0 le_rfl).const_mul ((2*C : ℝ) : ℂ)).of_le
          (((continuous_airyFourierMultiplier (a n)).sub
            (continuous_airyFourierMultiplier 0)).aestronglyMeasurable.mul
              (hF 0 le_rfl).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
        have h := (norm_sub_le (W (a n) ξ) (W 0 ξ)).trans (add_le_add
          (norm_airyFourierMultiplier_le_oneThird (ha n).le (ha' n) ξ)
          (norm_airyFourierMultiplier_le_oneThird le_rfl zero_le_one ξ))
        simp only [q, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2*C)]
        exact mul_le_mul_of_nonneg_right (h.trans_eq (by ring)) (norm_nonneg _)
      exact ((memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq).const_mul _
    calc
      _ ≤ ∫ ξ, f ξ + w ξ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (iF.add iW) (ae_of_all _ fun ξ ↦ ?_)
        have he : H (a n) ξ - H 0 ξ = W (a n) ξ * (F (a n) ξ - F 0 ξ) +
            (W (a n) ξ - W 0 ξ) * F 0 ξ := by unfold H; ring
        change ‖H (a n) ξ - H 0 ξ‖^2 ≤ f ξ + w ξ
        rw [he]
        have hn : ‖W (a n) ξ * (F (a n) ξ - F 0 ξ)‖ ≤ C * ‖F (a n) ξ - F 0 ξ‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_airyFourierMultiplier_le_oneThird (ha n).le (ha' n) ξ) (norm_nonneg _)
        have ht := (norm_add_le (W (a n) ξ * (F (a n) ξ - F 0 ξ))
          ((W (a n) ξ - W 0 ξ) * F 0 ξ)).trans (add_le_add hn le_rfl)
        refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
        dsimp only [f, w]
        nlinarith only [sq_nonneg (C * ‖F (a n) ξ - F 0 ξ‖ - ‖(W (a n) ξ - W 0 ξ) * F 0 ξ‖)]
      _ = _ := by
        rw [integral_add iF iW]
        simp only [f, w, W, integral_const_mul]
  let L (n : ℕ) : AiryComplexL2 := (hH₂ (a n) (ha n).le).toLp (H (a n))
  let L₀ : AiryComplexL2 := (hH₂ 0 le_rfl).toLp (H 0)
  have hL : Tendsto L atTop (𝓝 L₀) :=
    tendsto_toLp_of_sq_sub (fun n ↦ hH₂ (a n) (ha n).le) (hH₂ 0 le_rfl) hHLim
  have hFourier : Tendsto (fun n ↦ 𝓕 (L n)) atTop (𝓝 (𝓕 L₀)) := by
    exact ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto L₀).comp hL
  have hAeₙ (n : ℕ) :
      (fun x ↦ (exp (a n*x) : ℂ) * (airySynthesis v x : ℂ)) =ᵐ[volume]
        ((𝓕 (L n) : AiryComplexL2) : ℝ → ℂ) := by
    refine (ae_fourier_integral_eq_Lp (hH₁ (a n) (ha n)) (hH₂ (a n) (ha n).le)).mono
      (fun x he ↦ ?_)
    change (exp (a n*x) : ℂ) * (airySynthesis v x : ℂ) = 𝓕 (L n) x
    rw [← he, ofReal_airySynthesis_eq (ha n) v (hg₁ (a n) (ha n).le), ← mul_assoc,
      ← Complex.ofReal_mul, ← exp_add, show a n*x + -(a n)*x = 0 by ring, exp_zero,
      Complex.ofReal_one, one_mul]
  obtain ⟨ns, hns, hT⟩ := (tendstoInMeasure_of_tendsto_Lp hFourier).exists_seq_tendsto_ae
  have hAe : (fun x ↦ (airySynthesis v x : ℂ)) =ᵐ[volume]
      ((𝓕 L₀ : AiryComplexL2) : ℝ → ℂ) := by
    filter_upwards [hT, ae_all_iff.mpr hAeₙ] with x hx hxEq
    have htilt : Continuous (fun b : ℝ ↦ (exp (b*x) : ℂ) * (airySynthesis v x : ℂ)) := by fun_prop
    have hlim := (htilt.tendsto 0).comp (ha₀.comp hns.tendsto_atTop)
    have hlim' : Tendsto (fun n ↦ (exp (a (ns n)*x) : ℂ) * (airySynthesis v x : ℂ))
        atTop (𝓝 (airySynthesis v x : ℂ)) := by
      simpa only [Function.comp_def, zero_mul, exp_zero, Complex.ofReal_one, one_mul] using hlim
    simp_rw [hxEq] at hlim'
    exact tendsto_nhds_unique hlim' hx
  have hMem := (Lp.memLp (𝓕 L₀)).ae_eq hAe.symm
  have heNorm (x : ℝ) : ‖(airySynthesis v x : ℂ)‖^2 = airySynthesis v x^2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨by simpa only [heNorm] using (memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).mp hMem, ?_⟩
  calc
    (∫ x, airySynthesis v x^2) = ∫ x, ‖(𝓕 L₀ : AiryComplexL2) x‖^2 := by
      simp_rw [← heNorm]
      exact integral_congr_ae (hAe.mono fun _ hx ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) hx)
    _ = ‖L₀‖^2 := by rw [← complexLp_norm_sq, Lp.norm_fourier_eq]
    _ = ∫ ξ, ‖H 0 ξ‖^2 := by
      rw [complexLp_norm_sq]
      exact integral_congr_ae ((hH₂ 0 le_rfl).coeFn_toLp.mono fun _ hx ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) hx)
    _ = ∫ ξ, ‖F 0 ξ‖^2 := by
      simp only [H, W, norm_mul, norm_airyFourierMultiplier, zero_pow (by decide : (3 : ℕ) ≠ 0),
        zero_div, exp_zero, neg_zero, zero_mul, one_mul]
    _ = ∫ x, v x ^ 2 := by
      rw [show (∫ ξ, ‖F 0 ξ‖^2) = ∫ x, ‖g 0 x‖^2 from
        integral_norm_sq_fourier_eq (hg₁ 0 le_rfl) (hg₂ 0 le_rfl)]
      simp only [g, airyTiltedInput, neg_zero, zero_mul, exp_zero, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The squared norm of an Airy kernel row equals its diagonal entry. -/
theorem integral_airyKernel_row_sq (x : ℝ) :
    Integrable (fun y ↦ airyKernel x y ^ 2) ∧
      (∫ y, airyKernel x y ^ 2) = airyKernel x x := by
  let v := (Ioi (0:ℝ)).indicator (fun u ↦ airyAi (x+u))
  have hI : Integrable v := by
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    refine ((integrableOn_exp_neg_Ioi 0).const_mul (airyBoundConstant * exp (-x))).mono'
      ((continuous_airyAi.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun u ↦ (norm_airyAi_le (x+u)).trans_eq (by
      rw [show -(x + u) = -x + -u by ring, exp_add, mul_assoc])
  have h₂ : MemLp v 2 :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
      ((Lp.memLp (airyFeature x)).ae_eq (coeFn_airyFeature x))
  have hs (u : ℝ) (hu : u ≤ 0) : v u = 0 := indicator_of_notMem (not_lt.mpr hu) _
  have he (y : ℝ) : airySynthesis v y = airyKernel x y := by
    unfold airySynthesis airyKernel
    have he' (u : ℝ) : airyAi (y+u)*v u =
        (Ioi (0:ℝ)).indicator (fun s ↦ airyAi (x+s)*airyAi (y+s)) u := by
      by_cases hu : u ∈ Ioi (0:ℝ) <;> simp [v, hu, mul_comm]
    simp_rw [he', integral_indicator measurableSet_Ioi]
  have h := integral_sq_airySynthesis_eq hI h₂ hs
  simp_rw [he] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hv (u : ℝ) : v u ^ 2 = (Ioi (0:ℝ)).indicator (fun s ↦ airyAi (x+s)^2) u := by
    by_cases hu : u ∈ Ioi (0:ℝ) <;> simp [v, hu]
  simp only [airyKernel, hv, integral_indicator measurableSet_Ioi, pow_two]

/-- The square of the Airy kernel is integrable when the first variable
is restricted to an upper ray. -/
theorem integrable_airyKernel_sq_upperRay_prod (b : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ airyKernel p.1 p.2 ^ 2)
      ((volume.restrict (Ioi b)).prod volume) := by
  refine (integrable_prod_iff (measurable_airyKernel.pow_const 2).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun x ↦ (integral_airyKernel_row_sq x).1), ?_⟩
  change IntegrableOn (fun x : ℝ ↦ ∫ y : ℝ, ‖airyKernel x y ^ 2‖) (Ioi b)
  have he (x : ℝ) : (∫ y, ‖airyKernel x y ^ 2‖) = airyKernel x x := by
    simp only [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))]
    exact (integral_airyKernel_row_sq x).2
  simp_rw [he]
  exact integrableOn_airyKernel_diagonal b

/-- The difference between the trace and the squared-kernel trace of the
upper-ray compression equals the kernel energy across the cutoff. -/
theorem airyKernel_upperRay_trace_sub_sq_eq (b : ℝ) :
    (∫ x in Ioi b, airyKernel x x) - (∫ x in Ioi b, ∫ y in Ioi b, airyKernel x y ^ 2) =
      ∫ x in Ioi b, ∫ y in Iic b, airyKernel x y ^ 2 := by
  have hProd :
      Integrable (fun p : ℝ × ℝ ↦ airyKernel p.1 p.2 ^ 2)
        ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi b))) :=
    (integrable_airyKernel_sq_upperRay_prod b).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_sub (integrableOn_airyKernel_diagonal b) hProd.integral_prod_left]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    have h := integral_add_compl (measurableSet_Ioi (a := b)) (integral_airyKernel_row_sq x).1
    rw [compl_Ioi, (integral_airyKernel_row_sq x).2] at h
    change airyKernel x x - (∫ y in Ioi b, airyKernel x y ^ 2) =
      ∫ y in Iic b, airyKernel x y ^ 2
    linarith only [h]

end HalfSpaceKPZ.Polymer
