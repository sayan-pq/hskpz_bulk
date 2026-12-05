module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterApproximation
import Mathlib.MeasureTheory.Function.L2Space

/-! # Concentration of the normalized log-Gamma law used by virtual Baxter steps -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped ENNReal Topology

set_option maxHeartbeats 550000

namespace HalfSpaceKPZ.Polymer

@[expose] def whittakerGammaLogDensity (p y : ℝ) : ℝ :=
  (Gamma p)⁻¹ * exp (p*log p) * exp (-(p*exp y)+p*y)

theorem whittakerGammaLogDensity_nonneg {p : ℝ} (hp : 0 < p) (y : ℝ) :
    0 ≤ whittakerGammaLogDensity p y := by
  unfold whittakerGammaLogDensity
  positivity [Real.Gamma_pos_of_pos hp]

theorem measurable_whittakerGammaLogDensity (p : ℝ) : Measurable (whittakerGammaLogDensity p) := by
  unfold whittakerGammaLogDensity
  fun_prop

theorem whittakerNormalizedGammaLogWeight_eq_density (p y : ℝ) :
    whittakerNormalizedGammaLogWeight p y = (whittakerGammaLogDensity p y:ℂ) :=
  whittakerNormalizedGammaLogWeight_eq_ofReal p y

@[expose] def whittakerGammaLogMeasure (p : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (whittakerGammaLogDensity p y))

private theorem integrable_whittakerGammaLogDensity {p : ℝ} (hp : 0 < p) :
    Integrable (whittakerGammaLogDensity p) := by
  have hi := (integrable_whittakerNormalizedGammaLogWeight hp).re
  simpa only [RCLike.re_eq_complex_re,whittakerNormalizedGammaLogWeight_eq_density,Complex.ofReal_re] using hi

theorem isProbabilityMeasure_whittakerGammaLogMeasure {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (whittakerGammaLogMeasure p) := by
  constructor
  unfold whittakerGammaLogMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_whittakerGammaLogDensity hp)
      (ae_of_all _ (whittakerGammaLogDensity_nonneg hp))]
  have he : (∫ y, whittakerGammaLogDensity p y) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_one]
    simp_rw [← whittakerNormalizedGammaLogWeight_eq_density]
    exact integral_whittakerNormalizedGammaLogWeight hp
  simp only [he,ENNReal.ofReal_one]

/-- The exponential moment exists exactly in the positive-shape domain. -/
theorem whittakerGammaLogMeasure_exp_moment {p : ℝ} (hp : 0 < p) (s : ℝ)
    (hs : 0 < p+s) :
    Integrable (fun y ↦ exp (s*y)) (whittakerGammaLogMeasure p) ∧
      Complex.ofReal (∫ y, exp (s*y) ∂whittakerGammaLogMeasure p) =
        Complex.exp (-(log p:ℂ)*(s:ℂ))*Complex.Gamma ((p:ℂ)+(s:ℂ))/Complex.Gamma (p:ℂ) := by
  obtain ⟨hi,hj⟩ := integral_whittakerNormalizedGammaLogWeight_mul_character hp (s:ℂ)
    (by simpa only [Complex.add_re,Complex.ofReal_re] using hs)
  have hEq (y : ℝ) : whittakerNormalizedGammaLogWeight p y*Complex.exp ((s:ℂ)*(y:ℂ)) =
      ((whittakerGammaLogDensity p y*exp (s*y):ℝ):ℂ) := by
    rw [whittakerNormalizedGammaLogWeight_eq_density,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul]
  let D (y : ℝ) := ENNReal.ofReal (whittakerGammaLogDensity p y)
  have mD : Measurable D := (measurable_whittakerGammaLogDensity p).ennreal_ofReal
  have hD : ∀ᵐ y ∂(volume : Measure ℝ), D y < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hDre (y : ℝ) : (D y).toReal = whittakerGammaLogDensity p y :=
    ENNReal.toReal_ofReal (whittakerGammaLogDensity_nonneg hp y)
  constructor
  · change Integrable _ (volume.withDensity D)
    apply (integrable_withDensity_iff_integrable_smul' mD hD).mpr
    simp_rw [hDre,smul_eq_mul]
    have ht := hi.re
    simpa only [hEq,RCLike.re_eq_complex_re,Complex.ofReal_re] using ht
  · change Complex.ofReal (∫ y, exp (s*y) ∂volume.withDensity D) = _
    rw [integral_withDensity_eq_integral_toReal_smul mD hD (fun y : ℝ ↦ exp (s*y)),← integral_complex_ofReal]
    simp_rw [hDre,smul_eq_mul,← hEq]
    exact hj

theorem eventually_whittakerGammaLogMeasure_positive_shape (s : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < (N:ℝ)+1+s := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|s|+1)
  filter_upwards [eventually_ge_atTop k] with N hN
  have : (k:ℝ) ≤ N := by exact_mod_cast hN
  linarith [neg_abs_le s]

/-- Each fixed real Mellin moment of the normalized gamma variable
converges to its value at one. -/
theorem tendsto_whittakerGammaLogMeasure_exp_moment (s : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ y, exp (s*y) ∂whittakerGammaLogMeasure ((N:ℝ)+1)) atTop (𝓝 1) := by
  have h := (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_whittakerNormalizedGammaRatio (s:ℂ)))
  have h' : Tendsto (fun N : ℕ ↦ (Complex.exp (-(log ((N:ℝ)+1):ℂ)*(s:ℂ))*
      Complex.Gamma ((N:ℂ)+1+(s:ℂ))/Complex.Gamma ((N:ℂ)+1)).re) atTop (𝓝 1) := by
    change Tendsto (fun N : ℕ ↦ (Complex.exp (-(log ((N:ℝ)+1):ℂ)*(s:ℂ))*
      Complex.Gamma ((N:ℂ)+1+(s:ℂ))/Complex.Gamma ((N:ℂ)+1)).re) atTop
      (𝓝 ((1:ℂ).re)) at h
    simpa only [Complex.one_re] using h
  refine h'.congr' ?_
  filter_upwards [eventually_whittakerGammaLogMeasure_positive_shape s] with N hN
  have hp : 0 < (N:ℝ)+1 := by positivity
  have he := (whittakerGammaLogMeasure_exp_moment hp s hN).2
  push_cast at he
  simpa only [Complex.ofReal_re] using (congrArg Complex.re he).symm

/-- Every fixed real power of the normalized gamma variable converges to
one in mean absolute deviation, allowing both positive and negative powers. -/
theorem tendsto_whittakerGammaLogMeasure_exp_deviation (s : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ y, |exp (s*y)-1| ∂whittakerGammaLogMeasure ((N:ℝ)+1))
      atTop (𝓝 0) := by
  let μ (N : ℕ) := whittakerGammaLogMeasure ((N:ℝ)+1)
  let D (y : ℝ) := exp (s*y)-1
  let C (N : ℕ) := ∫ y, D y^2 ∂μ N
  have he : ∀ᶠ N : ℕ in atTop, C N =
      (∫ y, exp ((2*s)*y) ∂μ N) - 2*(∫ y, exp (s*y) ∂μ N) + 1 := by
    filter_upwards [eventually_whittakerGammaLogMeasure_positive_shape s,
      eventually_whittakerGammaLogMeasure_positive_shape (2*s)] with N hs₁ hs₂
    have hp : 0 < (N:ℝ)+1 := by positivity
    have : IsProbabilityMeasure (μ N) := isProbabilityMeasure_whittakerGammaLogMeasure hp
    have hI₁ := (whittakerGammaLogMeasure_exp_moment hp s hs₁).1
    have hI₂ := (whittakerGammaLogMeasure_exp_moment hp (2*s) hs₂).1
    have hh (y : ℝ) : D y^2 = exp ((2*s)*y)-2*exp (s*y)+1 := by
      unfold D
      rw [show (2*s)*y = s*y+s*y by ring,exp_add]
      ring
    unfold C
    simp_rw [hh]
    have hi₁ : Integrable (fun y : ℝ ↦ 2*exp (s*y)) (μ N) := hI₁.const_mul 2
    have hi₂ : Integrable (fun y : ℝ ↦ exp ((2*s)*y)) (μ N) := hI₂
    calc
      _ = (∫ y : ℝ, exp ((2*s)*y)-2*exp (s*y) ∂μ N) + (∫ _ : ℝ, 1 ∂μ N) :=
        integral_add (hi₂.sub hi₁) (integrable_const _)
      _ = _ := by
        rw [integral_sub hi₂ hi₁,integral_const_mul]
        simp
  have hC : Tendsto C atTop (𝓝 0) := by
    have ht := ((tendsto_whittakerGammaLogMeasure_exp_moment (2*s)).sub
      ((tendsto_whittakerGammaLogMeasure_exp_moment s).const_mul 2)).add_const 1
    have ht' : Tendsto (fun N : ℕ ↦ (∫ y : ℝ, exp ((2*s)*y) ∂μ N) -
        2*(∫ y : ℝ, exp (s*y) ∂μ N)+1) atTop (𝓝 0) := by
      simpa only [show (1:ℝ)-2*1+1 = 0 from by norm_num] using ht
    exact ht'.congr' (he.mono fun _ h ↦ h.symm)
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hC
  rw [Real.sqrt_zero] at hS
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)) ?_ hS
  filter_upwards [eventually_whittakerGammaLogMeasure_positive_shape s,
    eventually_whittakerGammaLogMeasure_positive_shape (2*s)] with N hs₁ hs₂
  have hp : 0 < (N:ℝ)+1 := by positivity
  have : IsProbabilityMeasure (μ N) := isProbabilityMeasure_whittakerGammaLogMeasure hp
  have hI₁ := (whittakerGammaLogMeasure_exp_moment hp s hs₁).1
  have hI₂ := (whittakerGammaLogMeasure_exp_moment hp (2*s) hs₂).1
  have hh (y : ℝ) : D y^2 = exp ((2*s)*y)-2*exp (s*y)+1 := by
    unfold D
    rw [show (2*s)*y = s*y+s*y by ring,exp_add]
    ring
  have hD : MemLp D 2 (μ N) := by
    refine (memLp_two_iff_integrable_sq (by unfold D; fun_prop)).mpr ?_
    simp_rw [hh]
    exact (hI₂.sub (hI₁.const_mul 2)).add (integrable_const _)
  have hTwo : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h' := integral_mul_norm_le_Lp_mul_Lq (μ := μ N) hTwo
    (f := D) (g := fun _ : ℝ ↦ (1:ℝ)) (by simpa using hD) (by simpa using memLp_const (1:ℝ))
  change _ ≤ sqrt (C N)
  simpa only [C,D,Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,sq_abs,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,one_pow,sqrt_one,Real.one_rpow,← Real.sqrt_eq_rpow] using h'

private theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |exp (-a)-exp (-b)| ≤ |a-b| := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      |exp (-a)-exp (-b)| ≤ |a-b| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
    have he : exp (-a)-exp (-b) = exp (-a)*(1-exp (-(b-a))) := by
      rw [mul_sub,mul_one,← exp_add,show -a+ -(b-a) = -b by ring]
    rw [he]
    have hExp := Real.one_sub_le_exp_neg (b-a)
    have hL : 1-exp (-(b-a)) ≤ b-a := by linarith
    have hE : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    exact (mul_le_mul_of_nonneg_left hL (exp_nonneg _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hab))
  rcases le_total a b with h | h
  · exact aux a b ha h
  · rw [abs_sub_comm (exp (-a)),abs_sub_comm a]
    exact aux b a hb h

/-- A fixed Mellin tilt and a convergent nonnegative Laplace coefficient
can be passed through the concentrating normalized log-Gamma expectation. -/
theorem tendsto_whittakerGammaLogMeasure_mellin_laplace (s : ℝ) {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : ∀ N, 0 ≤ a N) (ha₀ : 0 ≤ a₀) (hA : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun N : ℕ ↦ ∫ y, exp (s*y)*exp (-a N*exp (-y))
      ∂whittakerGammaLogMeasure ((N:ℝ)+1)) atTop (𝓝 (exp (-a₀))) := by
  let μ (N : ℕ) := whittakerGammaLogMeasure ((N:ℝ)+1)
  let f (N : ℕ) (y : ℝ) := exp (s*y)*exp (-a N*exp (-y))
  let J (s : ℝ) (N : ℕ) := ∫ y, |exp (s*y)-1| ∂μ N
  have hJ (s : ℝ) : Tendsto (J s) atTop (𝓝 0) := tendsto_whittakerGammaLogMeasure_exp_deviation s
  have hDelta : Tendsto (fun N ↦ |a N-a₀|) atTop (𝓝 0) := by
    simpa using (hA.sub_const a₀).abs
  have hBound : Tendsto (fun N ↦ J s N + a N*J (-1) N + |a N-a₀|) atTop (𝓝 0) := by
    simpa using ((hJ s).add (hA.mul (hJ (-1)))).add hDelta
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hBound)
  filter_upwards [eventually_whittakerGammaLogMeasure_positive_shape s,
    eventually_whittakerGammaLogMeasure_positive_shape (-1)] with N hs hOne
  have hp : 0 < (N:ℝ)+1 := by positivity
  have : IsProbabilityMeasure (μ N) := isProbabilityMeasure_whittakerGammaLogMeasure hp
  have he (y : ℝ) : exp (-a N*exp (-y)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha N)) (exp_nonneg _))
  have hF : Integrable (f N) (μ N) := (whittakerGammaLogMeasure_exp_moment hp s hs).1.mono'
    (by unfold f; fun_prop) (ae_of_all _ fun y ↦ by
      unfold f
      rw [norm_of_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _))]
      exact mul_le_of_le_one_right (exp_nonneg _) (he y))
  have hI := (hF.sub (integrable_const (exp (-a₀)))).norm
  have hJint (q : ℝ) (hq : 0 < (N:ℝ)+1+q) :
      Integrable (fun y ↦ |exp (q*y)-1|) (μ N) :=
    (((whittakerGammaLogMeasure_exp_moment hp q hq).1).sub (integrable_const _)).abs
  have hSum : Integrable (fun y ↦ |exp (s*y)-1| + a N*|exp ((-1:ℝ)*y)-1| + |a N-a₀|) (μ N) :=
    (((hJint s hs).add ((hJint (-1) hOne).const_mul _)).add (integrable_const _))
  have hDom (y : ℝ) : |f N y-exp (-a₀)| ≤
      |exp (s*y)-1| + a N*|exp ((-1:ℝ)*y)-1| + |a N-a₀| := by
    have hpT : 0 ≤ a N*exp (-y) := mul_nonneg (ha N) (exp_nonneg _)
    have h1 := abs_exp_neg_sub_exp_neg_le hpT ha₀
    have h2 : |a N*exp (-y)-a₀| ≤ a N*|exp (-y)-1|+|a N-a₀| := by
      have hh : a N*exp (-y)-a₀ = a N*(exp (-y)-1)+(a N-a₀) := by ring
      rw [hh]
      simpa only [abs_mul,abs_of_nonneg (ha N)] using
        abs_add_le (a N*(exp (-y)-1)) (a N-a₀)
    have h3 : |(exp (s*y)-1)*exp (-a N*exp (-y))| ≤ |exp (s*y)-1| := by
      rw [abs_mul,abs_of_nonneg (exp_nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (he y)
    have heq : f N y-exp (-a₀) =
        (exp (s*y)-1)*exp (-a N*exp (-y))+
          (exp (-(a N*exp (-y)))-exp (-a₀)) := by
      unfold f
      rw [neg_mul]
      ring
    rw [heq,neg_one_mul]
    exact (abs_add_le _ _).trans (by linarith [h1.trans h2,h3])
  change dist (∫ y, f N y ∂μ N) (exp (-a₀)) ≤ _
  have hc : (∫ _ : ℝ, exp (-a₀) ∂μ N) = exp (-a₀) := by simp
  rw [Real.dist_eq,← hc,← integral_sub hF (integrable_const _)]
  calc
    _ ≤ ∫ y, |f N y-exp (-a₀)| ∂μ N := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ N) (fun y : ℝ ↦ f N y-exp (-a₀))
    _ ≤ ∫ y, (|exp (s*y)-1|+a N*|exp ((-1:ℝ)*y)-1|+|a N-a₀|) ∂μ N :=
      integral_mono hI hSum hDom
    _ = _ := by
      have hI₁ := hJint s hs
      have hI₂ : Integrable (fun y : ℝ ↦ a N*|exp ((-1:ℝ)*y)-1|) (μ N) :=
        (hJint (-1) hOne).const_mul _
      calc
        _ = (∫ y : ℝ, |exp (s*y)-1|+a N*|exp ((-1:ℝ)*y)-1| ∂μ N) +
          (∫ _ : ℝ, |a N-a₀| ∂μ N) := integral_add (hI₁.add hI₂) (integrable_const _)
        _ = _ := by
          rw [integral_add hI₁ hI₂,integral_const_mul]
          simp [J]

end HalfSpaceKPZ.Polymer
