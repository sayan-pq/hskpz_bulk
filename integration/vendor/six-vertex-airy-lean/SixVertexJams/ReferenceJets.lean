import SixVertexJams.ReferenceKernel
import SixVertexJams.MomentMeasure
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Derivatives of the reference kernel and reference Laplace transforms

The analytic control at zero identifies the first nonzero coefficient of
each transform and of each residual in (3.7). The measure statements
identify the remaining derivatives of the reference kernel with moments.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators Nat

namespace SixVertexJams.Spectral.Reference

noncomputable section

/-- The reference measure `dμ_ref = w_ref dm`, with the same base measure
as the six-vertex moment measure. -/
def referenceMeasure (P : Parameters) : Measure ℝ :=
  (baseMeasure P).withDensity fun x => ENNReal.ofReal (referenceDensity P x)

theorem integral_referenceMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Parameters) (f : ℝ → E) :
    (∫ x, f x ∂referenceMeasure P) = ∫ x, referenceDensity P x • f x ∂baseMeasure P := by
  rw [referenceMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_referenceDensity P).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (referenceDensity_pos P _).le]

theorem integrable_referenceMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Parameters) (f : ℝ → E) :
    Integrable f (referenceMeasure P) ↔
      Integrable (fun x => referenceDensity P x • f x) (baseMeasure P) := by
  rw [referenceMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_referenceDensity P).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (referenceDensity_pos P _).le]

/-- The original and reference exponential moment domains agree by Lemma 3.1. -/
theorem integrable_exp_referenceMeasure (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (fun x : ℝ => Real.exp (u * x)) (referenceMeasure P) := by
  obtain ⟨C, hC, hB⟩ := exists_density_comparison P
  have hC' : 0 < C := by linarith
  have hI := (integrable_momentMeasure_iff P _).mp (integrable_exp_momentMeasure P hu)
  apply (integrable_referenceMeasure_iff P _).mpr
  have hM : Measurable (fun x : ℝ => referenceDensity P x • Real.exp (u * x)) :=
    (measurable_referenceDensity P).smul (by fun_prop)
  refine (hI.const_mul C).mono' hM.aestronglyMeasurable (.of_forall fun x => ?_)
  have hQ := (hB x).1
  rw [← div_eq_inv_mul] at hQ
  have hBound : referenceDensity P x ≤ C * density P x :=
    (mul_comm _ _).trans_ge ((div_le_iff₀ hC').mp hQ)
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (referenceDensity_pos P x).le (Real.exp_pos _).le)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hBound (Real.exp_pos _).le

theorem mem_interior_integrableExpSet_referenceMeasure (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    u ∈ interior (integrableExpSet id (referenceMeasure P)) := by
  apply interior_maximal (t := Ioo (-P.gammaPlus) P.gammaMinus) _ isOpen_Ioo hu
  intro v hv
  exact integrable_exp_referenceMeasure P hv

theorem complexMGF_referenceMeasure_eq_continuousKernel (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    complexMGF id (referenceMeasure P) z = continuousKernel P z := by
  rw [complexMGF, integral_referenceMeasure, baseMeasure, if_neg h]
  simp_rw [Complex.real_smul, id_eq, mul_comm ((referenceDensity P _) : ℂ)]
  exact (continuous_reference_laplace P hz).2

theorem iteratedDeriv_continuousKernel_eq_moment (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    iteratedDeriv n (continuousKernel P) z =
      ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (z * x) ∂referenceMeasure P := by
  have hopen : IsOpen (Complex.re ⁻¹' Ioo (-P.gammaPlus) P.gammaMinus) :=
    isOpen_Ioo.preimage Complex.continuous_re
  have heq : continuousKernel P =ᶠ[𝓝 z] complexMGF id (referenceMeasure P) :=
    (hopen.eventually_mem hz).mono fun _ hw => (complexMGF_referenceMeasure_eq_continuousKernel P h hw).symm
  rw [heq.iteratedDeriv_eq n]
  exact iteratedDeriv_complexMGF (mem_interior_integrableExpSet_referenceMeasure P hz) n

/-- Extract the first nonzero coefficient of a function given as a monomial
times an analytic factor. -/
theorem iteratedDeriv_monomial_mul_at_zero {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (k m : ℕ) (hk : k ≤ m) :
    iteratedDeriv k (fun z : ℂ => z ^ m * g z) 0 =
      if k = m then (k ! : ℂ) * g 0 else 0 := by
  induction k generalizing m g with
  | zero =>
    cases m <;> simp [iteratedDeriv_zero]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let h : ℂ → ℂ := fun z => (m + 1 : ℂ) * g z + z * deriv g z
    have hh : AnalyticAt ℂ h 0 :=
      (analyticAt_const.mul hg).add (analyticAt_id.mul hg.deriv)
    have heq : deriv (fun z : ℂ => z ^ (m + 1) * g z) =ᶠ[𝓝 0]
        fun z : ℂ => z ^ m * h z := by
      filter_upwards [hg.eventually_analyticAt] with z hz
      have hp := (hasDerivAt_id z).pow (m + 1)
      change deriv ((id : ℂ → ℂ) ^ (m + 1) * g) z = _
      rw [(hp.mul hz.differentiableAt.hasDerivAt).deriv]
      simp only [h, Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one, mul_one, pow_succ]
      ring
    rw [iteratedDeriv_succ', heq.iteratedDeriv_eq k, ih hh m (by omega)]
    by_cases hkm : k = m
    · subst m
      simp [h, Nat.factorial_succ, mul_left_comm, mul_comm]
    · simp [hkm]

theorem analyticAt_continuousH (P : Parameters) (z : ℂ) :
    AnalyticAt ℂ (continuousH P) z := by
  unfold continuousH
  exact (Complex.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)).div analyticAt_const
    (Complex.ofReal_ne_zero.mpr (kappa_pos P).ne')

theorem analyticAt_continuousPhi (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    AnalyticAt ℂ (continuousPhi P) z := by
  unfold continuousPhi
  exact (analyticAt_continuousH P z).div
    ((analyticAt_continuousH P _).comp (analyticAt_const.add analyticAt_id))
    (continuousH_gammaPlus_add_ne_zero P hz)

theorem analyticAt_continuousKernel (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    AnalyticAt ℂ (continuousKernel P) z := by
  rw [show continuousKernel P = fun u => (continuousH P ((P.gammaPlus : ℂ) + u))⁻¹ from
    funext (continuousKernel_eq_inv_H P)]
  exact ((analyticAt_continuousH P _).comp (analyticAt_const.add analyticAt_id)).inv
    (continuousH_gammaPlus_add_ne_zero P hz)

theorem analyticAt_continuousLaplace (P : Parameters) (n : ℕ) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    AnalyticAt ℂ (continuousLaplace P n) z :=
  (analyticAt_const.mul ((analyticAt_continuousPhi P hz).pow n)).mul
    (analyticAt_continuousKernel P hz)

theorem hasDerivAt_continuousH_zero (P : Parameters) : HasDerivAt (continuousH P) 1 0 := by
  have hκ : (kappa P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos P).ne'
  have hLin : HasDerivAt (fun z : ℂ => (kappa P : ℂ) * z) (kappa P : ℂ) 0 := by
    simpa only [id_eq, mul_one] using! (hasDerivAt_id (0 : ℂ)).const_mul (kappa P : ℂ)
  simpa only [continuousH, Function.comp_apply, mul_zero, Complex.cos_zero, one_mul, div_self hκ]
    using! ((Complex.hasDerivAt_sin ((kappa P : ℂ) * 0)).comp 0 hLin).div_const (kappa P : ℂ)

theorem hasDerivAt_continuousPhi_zero (P : Parameters) :
    HasDerivAt (continuousPhi P) (continuousH P (P.gammaPlus : ℂ))⁻¹ 0 := by
  have hD : DifferentiableAt ℂ (fun z : ℂ => continuousH P ((P.gammaPlus : ℂ) + z)) 0 :=
    ((analyticAt_continuousH P _).comp (analyticAt_const.add analyticAt_id)).differentiableAt
  have hNz : continuousH P ((P.gammaPlus : ℂ) + 0) ≠ 0 := by
    simpa only [add_zero] using continuousH_gammaPlus_ne_zero P
  have h := (hasDerivAt_continuousH_zero P).div hD.hasDerivAt hNz
  rwa [one_mul, continuousH_zero, zero_mul, sub_zero, add_zero, sq, div_mul_cancel_left₀
    (continuousH_gammaPlus_ne_zero P)] at h

private theorem continuousPhi_eq_mul_dslope (P : Parameters) (z : ℂ) :
    continuousPhi P z = z * dslope (continuousPhi P) 0 z := by
  have h := sub_smul_dslope (continuousPhi P) 0 z
  simpa only [sub_zero, smul_eq_mul, continuousPhi_zero] using h.symm

private theorem analyticAt_dslope_continuousPhi (P : Parameters) :
    AnalyticAt ℂ (dslope (continuousPhi P) 0) 0 := by
  have h0 : (0 : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨by simpa using neg_neg_of_pos P.gammaPlus_pos, by simpa using P.gammaMinus_pos⟩
  obtain ⟨q, hq⟩ := analyticAt_continuousPhi P h0
  exact hq.has_fpower_series_dslope_fslope.analyticAt

theorem iteratedDeriv_continuousLaplace_zero (P : Parameters) (n k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (continuousLaplace P n) 0 =
      if k = n then continuousNorm P n else 0 := by
  have h0 : (0 : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨by simpa using neg_neg_of_pos P.gammaPlus_pos, by simpa using P.gammaMinus_pos⟩
  let g : ℂ → ℂ := fun z =>
    continuousScale P n * dslope (continuousPhi P) 0 z ^ n * continuousKernel P z
  have hg : AnalyticAt ℂ g 0 :=
    (analyticAt_const.mul ((analyticAt_dslope_continuousPhi P).pow n)).mul
      (analyticAt_continuousKernel P h0)
  have heq : continuousLaplace P n = fun z => z ^ n * g z := by
    funext z
    unfold continuousLaplace g
    rw [continuousPhi_eq_mul_dslope, mul_pow]
    ring
  rw [heq, iteratedDeriv_monomial_mul_at_zero hg k n hk]
  by_cases hkn : k = n
  · subst k
    simp only [if_true, g, dslope_same, (hasDerivAt_continuousPhi_zero P).deriv,
      continuousNorm, continuousScale, inv_pow, div_eq_mul_inv]
    ring
  · simp [hkn]

/-- Differentiating the right side of (3.7) at the origin gives (3.6). -/
theorem iteratedDeriv_continuousResidual_zero (P : Parameters) (n : ℕ) {v : ℂ}
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    iteratedDeriv n (fun u : ℂ =>
      (continuousPhi P u * continuousPhi P v) ^ n * continuousKernel P (u + v)) 0 =
      continuousLaplace P n v := by
  let g : ℂ → ℂ := fun u =>
    (dslope (continuousPhi P) 0 u * continuousPhi P v) ^ n * continuousKernel P (u + v)
  have hShift : AnalyticAt ℂ (fun u : ℂ => continuousKernel P (u + v)) 0 := by
    have ha : AnalyticAt ℂ (fun u : ℂ => u + v) 0 :=
      analyticAt_id.add analyticAt_const
    have hb : AnalyticAt ℂ (continuousKernel P) ((fun u : ℂ => u + v) 0) := by
      simpa using analyticAt_continuousKernel P hv
    exact hb.comp (f := fun u : ℂ => u + v) (x := (0 : ℂ)) ha
  have hg : AnalyticAt ℂ g 0 :=
    (((analyticAt_dslope_continuousPhi P).mul analyticAt_const).pow n).mul hShift
  have heq : (fun u : ℂ => (continuousPhi P u * continuousPhi P v) ^ n *
      continuousKernel P (u + v)) = fun u => u ^ n * g u := by
    funext u
    unfold g
    rw [continuousPhi_eq_mul_dslope P u, mul_assoc, mul_pow, mul_assoc]
  rw [heq, iteratedDeriv_monomial_mul_at_zero hg n n le_rfl]
  simp only [if_true, g, dslope_same, (hasDerivAt_continuousPhi_zero P).deriv,
    continuousLaplace, continuousScale, zero_add, mul_pow, inv_pow, div_eq_mul_inv]
  ring

end

end SixVertexJams.Spectral.Reference
