import SixVertexJams.ReferenceMeasure
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The moment measure of the Izergin kernel

This file uses the common base measure in (2.29) and identifies the
Laplace transform and moments of the actual weighted measure.
-/

namespace SixVertexJams.Spectral

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

/-- The support parametrization for the antiferroelectric base measure. -/
def evenSite (j : ℤ) : ℝ := 2 * (j : ℝ)

theorem measurable_evenSite : Measurable evenSite :=
  measurable_of_countable evenSite

/-- The measure `dm` from (2.29), counting each even integer with mass two in AF. -/
def baseMeasure (P : Parameters) : Measure ℝ :=
  if P.regime = .antiferroelectric then
    (2 : ℝ≥0∞) • (Measure.count : Measure ℤ).map evenSite
  else volume

/-- The positive moment measure `dμ = w dm` in (2.29). -/
def momentMeasure (P : Parameters) : Measure ℝ :=
  (baseMeasure P).withDensity fun x => ENNReal.ofReal (Reference.density P x)

/-- Integrating with respect to the moment measure is integration against the density. -/
theorem integral_momentMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Parameters) (f : ℝ → E) :
    (∫ x, f x ∂momentMeasure P) = ∫ x, Reference.density P x • f x ∂baseMeasure P := by
  rw [momentMeasure, integral_withDensity_eq_integral_toReal_smul
    (Reference.measurable_density P).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Reference.density_pos P _).le]

theorem integrable_momentMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Parameters) (f : ℝ → E) :
    Integrable f (momentMeasure P) ↔
      Integrable (fun x => Reference.density P x • f x) (baseMeasure P) := by
  rw [momentMeasure, integrable_withDensity_iff_integrable_smul'
    (Reference.measurable_density P).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Reference.density_pos P _).le]

private theorem critical_tilted_integrable (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (tiltedDensity P u) := by
  have hAbove : EqOn (tiltedDensity P u) (fun x => Real.exp ((u - P.gammaMinus) * x))
      (Ioi 0) := by
    intro x hx
    unfold tiltedDensity
    rw [← Real.exp_add, abs_of_pos hx]
    congr 1
    ring
  have hBelow : EqOn (tiltedDensity P u) (fun x => Real.exp ((P.gammaPlus + u) * x))
      (Iic 0) := by
    intro x hx
    unfold tiltedDensity
    rw [← Real.exp_add, abs_of_nonpos hx]
    congr 1
    ring
  rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ)), compl_Ioi, integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Ioi (sub_neg.mpr hu.2) 0).congr_fun hAbove.symm
      measurableSet_Ioi,
    (integrableOn_exp_mul_Iic (by linarith [hu.1] : 0 < P.gammaPlus + u) 0).congr_fun
      hBelow.symm measurableSet_Iic⟩

private theorem density_mul_exp_of_ne_disordered (P : Parameters)
    (h : P.regime ≠ .disordered) (u : ℝ) :
    (fun x => Reference.density P x * Real.exp (u * x)) = tiltedDensity P u := by
  funext x
  rw [Reference.density_eq_tiltedDensity P h]
  simp [tiltedDensity, mul_comm]

private theorem density_mul_exp_disordered (P : Parameters)
    (h : P.regime = .disordered) (u : ℝ) :
    (fun x => Reference.density P x * Real.exp (u * x)) =ᵐ[(volume : Measure ℝ)]
      disorderedTiltedDensity P u := by
  filter_upwards [Reference.density_eq_disorderedTiltedDensity_ae P h] with x hx
  rw [hx]
  unfold disorderedTiltedDensity
  rw [mul_right_comm, ← Real.exp_add]
  congr 1
  congr 1
  ring

private theorem tiltedDensity_pos (P : Parameters) (u x : ℝ) :
    0 < tiltedDensity P u x := mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem tiltedDensity_hasSum_evenSites (P : Parameters)
    (h : P.regime = .antiferroelectric) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    HasSum (fun j : ℤ => 2 * tiltedDensity P u (evenSite j)) (P.kernel u) := by
  apply (RCLike.hasSum_ofReal (𝕜 := ℂ)).mp
  change HasSum (fun j : ℤ => ((2 * tiltedDensity P u (evenSite j) : ℝ) : ℂ))
    (P.kernel u : ℂ)
  simpa only [evenSite, Complex.ofReal_mul, Complex.ofReal_ofNat,
    complexTiltedDensity_ofReal, complexKernel_ofReal] using
    antiferroelectric_laplace_complex P h (z := (u : ℂ)) hu

private theorem integrable_tiltedDensity_count (P : Parameters)
    (h : P.regime = .antiferroelectric) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (tiltedDensity P u ∘ evenSite) (Measure.count : Measure ℤ) := by
  rw [integrable_count_iff]
  simp_rw [Function.comp_apply, Real.norm_of_nonneg (tiltedDensity_pos P u _).le]
  have hSum := (tiltedDensity_hasSum_evenSites P h hu).summable.div_const (2 : ℝ)
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hSum

private theorem integrable_tiltedDensity_antiferroelectric (P : Parameters)
    (h : P.regime = .antiferroelectric) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (tiltedDensity P u) (baseMeasure P) := by
  rw [baseMeasure, if_pos h, integrable_smul_measure (by norm_num) (by simp)]
  have hm : Measurable (tiltedDensity P u) := by unfold tiltedDensity; fun_prop
  exact (integrable_map_measure hm.aestronglyMeasurable
    measurable_evenSite.aemeasurable).mpr (integrable_tiltedDensity_count P h hu)

/-- Integrability of real Laplace tilts throughout the strip. -/
theorem integrable_exp_momentMeasure (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (fun x => Real.exp (u * x)) (momentMeasure P) := by
  rw [integrable_momentMeasure_iff P]
  change Integrable (fun x => Reference.density P x * Real.exp (u * x)) (baseMeasure P)
  cases h : P.regime with
  | critical =>
    rw [density_mul_exp_of_ne_disordered P (by simp [h]), baseMeasure, if_neg (by simp [h])]
    exact critical_tilted_integrable P hu
  | disordered =>
    rw [baseMeasure, if_neg (by simp [h])]
    exact (disordered_laplace_eval P h hu).1.congr (density_mul_exp_disordered P h u).symm
  | antiferroelectric =>
    rw [density_mul_exp_of_ne_disordered P (by simp [h])]
    exact integrable_tiltedDensity_antiferroelectric P h hu

/-- Equation (2.30) on the real strip for the measure in (2.29). -/
theorem mgf_momentMeasure (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    mgf id (momentMeasure P) u = P.kernel u := by
  rw [mgf, integral_momentMeasure P]
  change (∫ x, Reference.density P x * Real.exp (u * x) ∂baseMeasure P) = _
  cases h : P.regime with
  | critical =>
    rw [density_mul_exp_of_ne_disordered P (by simp [h]), baseMeasure, if_neg (by simp [h])]
    exact critical_laplace_eval P h hu
  | disordered =>
    rw [baseMeasure, if_neg (by simp [h]), integral_congr_ae
      (density_mul_exp_disordered P h u)]
    exact (disordered_laplace_eval P h hu).2
  | antiferroelectric =>
    rw [density_mul_exp_of_ne_disordered P (by simp [h]), baseMeasure, if_pos h,
      integral_smul_measure]
    have hm : Measurable (tiltedDensity P u) := by unfold tiltedDensity; fun_prop
    rw [integral_map measurable_evenSite.aemeasurable hm.aestronglyMeasurable]
    rw [integral_countable (show Integrable (fun j => tiltedDensity P u (evenSite j))
      (Measure.count : Measure ℤ) from integrable_tiltedDensity_count P h hu)]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul, one_mul]
    rw [← tsum_mul_left]
    exact (tiltedDensity_hasSum_evenSites P h hu).tsum_eq

theorem mem_interior_integrableExpSet_momentMeasure (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    u ∈ interior (integrableExpSet id (momentMeasure P)) := by
  apply interior_maximal (t := Ioo (-P.gammaPlus) P.gammaMinus) _ isOpen_Ioo hu
  exact fun _ hx => integrable_exp_momentMeasure P hx

/-- Every derivative in the confluent determinant is the corresponding
power moment with its exponential tilt. -/
theorem iteratedDeriv_kernel_eq_moment (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    iteratedDeriv n P.kernel u = ∫ x, x ^ n * Real.exp (u * x) ∂momentMeasure P := by
  have hEq : P.kernel =ᶠ[𝓝 u] mgf id (momentMeasure P) :=
    (isOpen_Ioo.eventually_mem hu).mono fun _ h => (mgf_momentMeasure P h).symm
  rw [hEq.iteratedDeriv_eq n]
  exact iteratedDeriv_mgf (mem_interior_integrableExpSet_momentMeasure P hu) n

theorem integrable_pow_mul_exp_momentMeasure (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    Integrable (fun x => x ^ n * Real.exp (u * x)) (momentMeasure P) :=
  integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_momentMeasure P hu) n

theorem analyticAt_kernel_of_mem_strip (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    AnalyticAt ℝ P.kernel u := by
  apply (analyticAt_mgf (mem_interior_integrableExpSet_momentMeasure P hu)).congr
  exact (isOpen_Ioo.eventually_mem hu).mono fun _ h => (mgf_momentMeasure P h)

private theorem complexSine_ne_zero_of_re_pos (r : Regime) (z : ℂ)
    (hz : 0 < z.re) (hπ : r = .disordered → z.re < Real.pi) :
    complexSine r z ≠ 0 := by
  cases r with
  | critical =>
    intro h
    have he := congrArg Complex.re h
    exact hz.ne' he
  | antiferroelectric =>
    change (Complex.exp z - Complex.exp (-z)) / 2 ≠ 0
    apply div_ne_zero _ (by norm_num)
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    simp only [Complex.norm_exp, Complex.neg_re] at he
    exact (Real.exp_lt_exp.mpr (by linarith)).ne' he
  | disordered =>
    change Complex.sin z ≠ 0
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have hπ := hπ rfl
    have he : z.re = (k : ℝ) * Real.pi := by simpa using congrArg Complex.re hk
    by_cases h : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast h
      linarith [mul_nonpos_of_nonpos_of_nonneg hk' Real.pi_pos.le]
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le]

private theorem differentiable_complexSine (r : Regime) :
    Differentiable ℂ (complexSine r) := by
  cases r <;> unfold complexSine <;> fun_prop

/-- Open vertical strip of the Laplace transform in (2.30). -/
def laplaceStrip (P : Parameters) : Set ℂ :=
  Complex.re ⁻¹' Ioo (-P.gammaPlus) P.gammaMinus

theorem analyticOnNhd_complexKernel (P : Parameters) :
    AnalyticOnNhd ℂ (complexKernel P) (laplaceStrip P) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_Ioo.preimage Complex.continuous_re)
  intro z hz
  have h : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus := hz
  have hA : complexSine P.regime ((P.gammaMinus : ℂ) - z) ≠ 0 := by
    apply complexSine_ne_zero_of_re_pos
    · simpa using sub_pos.mpr h.2
    · intro hr
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [h.1, P.gammaSum_lt_pi hr]
  have hB : complexSine P.regime ((P.gammaPlus : ℂ) + z) ≠ 0 := by
    apply complexSine_ne_zero_of_re_pos
    · simp only [Complex.add_re, Complex.ofReal_re]
      linarith [h.1]
    · intro hr
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [h.2, P.gammaSum_lt_pi hr]
  have hSin := differentiable_complexSine P.regime
  have hA' : DifferentiableAt ℂ (fun w => complexSine P.regime ((P.gammaMinus : ℂ) - w)) z :=
    hSin.differentiableAt.comp z (by fun_prop)
  have hB' : DifferentiableAt ℂ (fun w => complexSine P.regime ((P.gammaPlus : ℂ) + w)) z :=
    hSin.differentiableAt.comp z (by fun_prop)
  exact ((differentiableAt_const (complexSine P.regime ((P.gammaMinus : ℂ) + P.gammaPlus))).div
    (hA'.mul hB') (mul_ne_zero hA hB)).differentiableWithinAt

/-- Equation (2.30) on the full complex strip, for the measure in (2.29). -/
theorem complexMGF_momentMeasure (P : Parameters) :
    EqOn (complexMGF id (momentMeasure P)) (complexKernel P) (laplaceStrip P) := by
  have hMGF : AnalyticOnNhd ℂ (complexMGF id (momentMeasure P)) (laplaceStrip P) :=
    analyticOnNhd_complexMGF.mono fun _ hz => mem_interior_integrableExpSet_momentMeasure P hz
  have hConnected : IsPreconnected (laplaceStrip P) :=
    ((convex_Ioo (-P.gammaPlus) P.gammaMinus).linear_preimage Complex.reLm).isPreconnected
  have hZero : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨neg_lt_zero.mpr P.gammaPlus_pos, P.gammaMinus_pos⟩
  have hZeroComplex : (0 : ℂ) ∈ laplaceStrip P := by
    change (0 : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus
    simpa only [Complex.zero_re] using hZero
  refine hMGF.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_complexKernel P) hConnected
    hZeroComplex ?_
  have hReal : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      complexMGF id (momentMeasure P) (t : ℂ) = complexKernel P (t : ℂ) := by
    filter_upwards [(isOpen_Ioo.eventually_mem hZero).filter_mono nhdsWithin_le_nhds] with t ht
    rw [complexMGF_ofReal, complexKernel_ofReal, mgf_momentMeasure P ht]
  have hTendsto : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact hTendsto.frequently hReal.frequently

end

end SixVertexJams.Spectral
