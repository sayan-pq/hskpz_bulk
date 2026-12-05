module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaLocalCLT
public import HalfSpaceKPZ.Polymer.GammaLogScaling
import Mathlib.Analysis.Calculus.MeanValue

/-! # Odd blocks of the parity-centered free log-gamma walk -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The single centered increment. `forward = true` is even-to-odd: the
original increment is `-log W` and subtracting `log a` from the odd
height gives `-log (a*W)`. The odd-to-even case negates this increment. -/
@[expose] def centeredFreeLogGammaStep (a : ℝ) (forward : Bool) : Measure ℝ :=
  (gammaMeasure a 1).map (fun x => (if forward then 1 else -1)*Real.log (x/a))

theorem centeredFreeLogGammaStep_eq_inverseGamma {a : ℝ} (ha : 0 < a) (forward : Bool) :
    centeredFreeLogGammaStep a forward = (inverseGammaMeasure a).map
      (fun w => (if forward then -1 else 1)*Real.log (a*w)) := by
  unfold centeredFreeLogGammaStep inverseGammaMeasure
  have hm : Measurable (fun w : ℝ => (if forward then -1 else 1)*Real.log (a*w)) := by fun_prop
  rw [Measure.map_map hm measurable_inv]
  apply Measure.map_congr
  filter_upwards [gammaMeasure_ae_pos a] with x hx
  have hlog : Real.log (a*x⁻¹) = -Real.log (x/a) := by
    rw [← div_eq_mul_inv,Real.log_div ha.ne' hx.ne',Real.log_div hx.ne' ha.ne']
    ring
  simp only [Function.comp_apply,hlog]
  cases forward <;> ring_nf <;> simp

theorem centeredFreeLogGammaStep_isProbabilityMeasure {a : ℝ} (ha : 0 < a) (forward : Bool) :
    IsProbabilityMeasure (centeredFreeLogGammaStep a forward) := by
  let _ := isProbabilityMeasure_gammaMeasure ha one_pos
  unfold centeredFreeLogGammaStep
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private theorem integral_abs_centeredFreeLogGammaStep_eq {a : ℝ} (forward : Bool) :
    (∫ x, |x| ∂centeredFreeLogGammaStep a forward) = ∫ y, |Real.log (y/a)| ∂gammaMeasure a 1 := by
  unfold centeredFreeLogGammaStep
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  cases forward <;> simp

private theorem integral_abs_gamma_log_le_sqrt {a : ℝ} (ha : 2 < a) :
    (∫ y, |log (y/a)| ∂gammaMeasure a 1) ≤ √(∫ y, (log (y/a))^2 ∂gammaMeasure a 1) := by
  let μ := gammaMeasure a 1
  let f (x : ℝ) := log (x/a)
  let _ := isProbabilityMeasure_gammaMeasure (show 0 < a by linarith) one_pos
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gammaMeasure a 1))
  have hf : MemLp f (ENNReal.ofReal 2) μ := by simpa using memLp_gamma_log_relative ha
  have hg : MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  simpa only [f,Real.norm_eq_abs,abs_one,mul_one,integral_const,Measure.real,
    measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul,one_pow,Real.sqrt_one,
    Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using h

/-- Under either orientation the residual centered odd increment goes to
zero in mean absolute value. -/
theorem tendsto_integral_abs_centeredFreeLogGammaStep (forward : Bool) :
    Tendsto (fun a : ℝ => ∫ x, |x| ∂centeredFreeLogGammaStep a forward) atTop (𝓝 0) := by
  have hs : Tendsto (fun a : ℝ => ∫ y, (log (y/a))^2 ∂gammaMeasure a 1) atTop (𝓝 0) := by
    have h := tendsto_gamma_log_relative_second.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    change a*(∫ y, (log (y/a))^2 ∂gammaMeasure a 1)*a⁻¹ = _
    rw [mul_comm a _,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  rw [Real.sqrt_zero] at hroot
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_ hroot
  filter_upwards [eventually_gt_atTop (2:ℝ)] with a ha
  rw [integral_abs_centeredFreeLogGammaStep_eq]
  exact integral_abs_gamma_log_le_sqrt ha

private theorem integrable_abs_centeredFreeLogGammaStep {a : ℝ} (ha : 2 < a) (forward : Bool) :
    Integrable (fun x : ℝ => |x|) (centeredFreeLogGammaStep a forward) := by
  let _ := isProbabilityMeasure_gammaMeasure (show 0 < a by linarith) one_pos
  have hf := ((memLp_gamma_log_relative ha).integrable (by norm_num)).norm
  unfold centeredFreeLogGammaStep
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).2
  apply hf.congr
  exact Eventually.of_forall fun x => by cases forward <;> simp [Real.norm_eq_abs,Function.comp_apply]

/-- The odd block consists of complete pairs and the one extra centered
increment, with its sign determined by the first site. -/
@[expose] def freeLogGammaOddBlock (a : ℝ) (m : ℕ) (forward : Bool) : Measure ℝ :=
  centeredFreeLogGammaStep a forward ∗ freeLogGammaPairs a m

@[expose] def freeLogGammaOddBlockDensity (a : ℝ) (m : ℕ) (forward : Bool) : ℝ → ℝ :=
  convolutionRealDensity (centeredFreeLogGammaStep a forward) (freeLogGammaPairsDensity a m)

theorem continuous_freeLogGammaOddBlockDensity {a : ℝ} (ha : 0 < a) (m : ℕ) (forward : Bool) :
    Continuous (freeLogGammaOddBlockDensity a m forward) := by
  let _ := centeredFreeLogGammaStep_isProbabilityMeasure ha forward
  exact continuous_convolutionRealDensity _ (continuous_freeLogGammaPairsDensity ha m)
    (freeLogGammaPairsDensity_norm_le ha m)

theorem freeLogGammaOddBlockDensity_pos {a : ℝ} (ha : 0 < a) (m : ℕ) (forward : Bool) (x : ℝ) :
    0 < freeLogGammaOddBlockDensity a m forward x := by
  let _ := centeredFreeLogGammaStep_isProbabilityMeasure ha forward
  exact convolutionRealDensity_pos _ (continuous_freeLogGammaPairsDensity ha m)
    (freeLogGammaPairsDensity_pos ha m) (freeLogGammaPairsDensity_norm_le ha m) x

theorem freeLogGammaOddBlockDensity_norm_le {a : ℝ} (ha : 0 < a) (m : ℕ) (forward : Bool) (x : ℝ) :
    ‖freeLogGammaOddBlockDensity a m forward x‖ ≤ Real.exp (a*Real.log a-a)/Real.Gamma a := by
  let ν := centeredFreeLogGammaStep a forward
  let _ : IsProbabilityMeasure ν := centeredFreeLogGammaStep_isProbabilityMeasure ha forward
  change ‖∫ y, freeLogGammaPairsDensity a m (x-y) ∂ν‖ ≤ _
  simpa using (norm_integral_le_of_norm_le_const (μ := ν)
    (Eventually.of_forall fun y => freeLogGammaPairsDensity_norm_le ha m (x-y)))

theorem freeLogGammaOddBlock_eq_withDensity {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) (forward : Bool) :
    freeLogGammaOddBlock a m forward = volume.withDensity
      (fun z => ENNReal.ofReal (freeLogGammaOddBlockDensity a m forward z)) := by
  let _ := centeredFreeLogGammaStep_isProbabilityMeasure ha forward
  have hp := freeLogGammaPairs_isProbabilityMeasure ha m
  have hEq := freeLogGammaPairs_eq_withDensity ha hm
  have : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (freeLogGammaPairsDensity a m z))) :=
    hEq ▸ hp
  rw [freeLogGammaOddBlock,hEq]
  exact convolution_eq_withDensity_convolutionRealDensity _ (continuous_freeLogGammaPairsDensity ha m)
    (freeLogGammaPairsDensity_nonneg ha m) (freeLogGammaPairsDensity_norm_le ha m)

theorem exists_gaussianPDFReal_sub_le_lipschitz {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      ‖gaussianPDFReal 0 ⟨d,hd.le⟩ y-gaussianPDFReal 0 ⟨d,hd.le⟩ x‖ ≤ C*‖y-x‖ := by
  let f := gaussianPDFReal 0 ⟨d,hd.le⟩
  let A := (√(2*π*d))⁻¹
  let C := A*√d/d
  have hA : 0 < A := by dsimp [A]; positivity
  have hf : f = fun x : ℝ => A*Real.exp (-x^2/(2*d)) :=
    (gaussianPDFReal_def 0 ⟨d,hd.le⟩).trans (funext fun x => by
      rw [sub_zero]
      rfl)
  have hDeriv (x : ℝ) : HasDerivAt f (A*Real.exp (-x^2/(2*d))*(-x/d)) x := by
    have hx : HasDerivAt (fun y : ℝ => -y^2/(2*d)) (-x/d) x := by
      convert ((hasDerivAt_id x).fun_pow 2).neg.div_const (2*d) using 1
      · funext y
        rfl
      · norm_num
        ring
    rw [hf]
    convert hx.exp.const_mul A using 1
    ring
  refine ⟨C,by dsimp [C]; positivity, fun x y => ?_⟩
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun x _ => (hDeriv x).differentiableAt) (fun x _ => ?_) convex_univ (mem_univ x) (mem_univ y)
  let u := |x|/√d
  have hS : 0 < √d := by positivity
  have hu : u^2/2 = x^2/(2*d) := by dsimp [u]; rw [div_pow,sq_abs,Real.sq_sqrt hd.le]; ring
  have hX : |x| ≤ √d*Real.exp (x^2/(2*d)) := by
    have h := (show u ≤ u^2/2+1 by nlinarith [sq_nonneg (u-1)]).trans (Real.add_one_le_exp (u^2/2))
    rw [hu] at h
    exact ((div_le_iff₀ hS).mp h).trans_eq (mul_comm _ _)
  have hM := mul_le_mul_of_nonneg_right hX (Real.exp_nonneg (-x^2/(2*d)))
  have he : √d*Real.exp (x^2/(2*d))*Real.exp (-x^2/(2*d)) = √d := by
    rw [mul_assoc,← Real.exp_add]
    rw [show x^2/(2*d)+(-x^2/(2*d))=0 by ring,Real.exp_zero,mul_one]
  rw [he] at hM
  rw [(hDeriv x).deriv,norm_mul,norm_mul,Real.norm_of_nonneg hA.le,
    Real.norm_of_nonneg (Real.exp_nonneg _),norm_div,norm_neg,Real.norm_of_nonneg hd.le,Real.norm_eq_abs]
  change A*Real.exp (-x^2/(2*d))*(|x|/d) ≤ A*√d/d
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hA.le) hd.le
  convert hh using 1
  ring

/-- Uniform local CLT also holds for parity-centered odd blocks. The sign
can vary arbitrarily along the scaling sequence. -/
theorem eventually_freeLogGammaOddBlockDensity_gaussian_uniform {J : Type*} {l : Filter J}
    [l.IsCountablyGenerated] (a : J → ℝ) (m : J → ℕ) (ha : Tendsto a l atTop)
    {d : ℝ} (hd : 0 < d) (hm : Tendsto (fun j => (m j:ℝ)/a j) l (𝓝 (d/2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ (forward : Bool) (z : ℝ),
      |freeLogGammaOddBlockDensity (a j) (m j) forward z-
        gaussianPDFReal 0 ⟨d,hd.le⟩ z| < ε := by
  intro ε hε
  obtain ⟨C,hC,hLip⟩ := exists_gaussianPDFReal_sub_le_lipschitz hd
  have hsmall : ∀ᶠ j in l, ∀ forward : Bool,
      ∫ x, |x| ∂centeredFreeLogGammaStep (a j) forward < ε/(2*C) := by
    apply Filter.eventually_all.mpr
    intro forward
    exact ((tendsto_integral_abs_centeredFreeLogGammaStep forward).comp ha).eventually_lt_const
      (by positivity)
  filter_upwards [eventually_freeLogGammaPairsDensity_gaussian_uniform a m ha hd hm (ε/2) (half_pos hε),
    ha.eventually_gt_atTop (2:ℝ),hsmall] with j hj hja hsmall forward z
  let ν := centeredFreeLogGammaStep (a j) forward
  let f := freeLogGammaPairsDensity (a j) (m j)
  let g := gaussianPDFReal 0 ⟨d,hd.le⟩
  have haj : 0 < a j := by linarith
  let _ : IsProbabilityMeasure ν := centeredFreeLogGammaStep_isProbabilityMeasure haj forward
  have hf : Integrable (fun x => f (z-x)) ν := (integrable_const _).mono'
    (((continuous_freeLogGammaPairsDensity haj _).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x => freeLogGammaPairsDensity_norm_le haj _ (z-x))
  have hG : (∫ _ : ℝ, g z ∂ν) = g z := by simp
  have hI : Integrable (fun x => ε/2+C*|x|) ν :=
    (integrable_const (ε/2)).add ((integrable_abs_centeredFreeLogGammaStep hja forward).const_mul C)
  have hNorm (x : ℝ) : ‖f (z-x)-g z‖ ≤ ε/2+C*|x| := by
    have h₁ : ‖f (z-x)-g (z-x)‖ ≤ ε/2 := by rw [Real.norm_eq_abs]; exact (hj (z-x)).le
    have h₂ : ‖g (z-x)-g z‖ ≤ C*|x| := by
      have h := hLip z (z-x)
      rw [show z-x-z = -x by ring,norm_neg,Real.norm_eq_abs] at h
      exact h
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  rw [← Real.norm_eq_abs]
  change ‖(∫ x, f (z-x) ∂ν)-g z‖ < ε
  rw [← hG,← integral_sub hf (integrable_const _)]
  refine (norm_integral_le_of_norm_le hI (Eventually.of_forall hNorm)).trans_lt ?_
  rw [integral_add (integrable_const _)
    ((integrable_abs_centeredFreeLogGammaStep hja forward).const_mul C),integral_const_mul,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul]
  have hh := mul_lt_mul_of_pos_left (hsmall forward) hC
  rw [show C*(ε/(2*C)) = ε/2 by field_simp [hC.ne']] at hh
  linarith

end HalfSpaceKPZ.Polymer
