import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A scale-uniform Gaussian bound for the conjugate-saddle count remainder
-/

namespace AggarwalHuang

open MeasureTheory Set Real

noncomputable section

/-- Above the cubic saddle scale, a linear prefactor can be absorbed
into half of the Gaussian loss. -/
theorem saddle_linear_prefactor_gaussian_le {N v : ℝ} (hN : 0<N) (hv : 0<v)
    (hNv : 1≤N*v^3) (q : ℝ) :
    (v+|q|)*Real.exp (-(N*v/40)*q^2) ≤
      42*v*Real.exp (-(N*v/80)*q^2) := by
  let s := N*v*q^2/80
  have hs : 0≤s := by unfold s; positivity
  have hExp : 1+s≤Real.exp s := by simpa only [add_comm] using Real.add_one_le_exp s
  have hExp1 : 1≤Real.exp s := Real.one_le_exp hs
  have hQ : q^2 ≤ N*v^3*q^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hNv (sq_nonneg q)
  have hAbs : v+|q| ≤ 2*v+40*v*s := by
    have hSq := sq_nonneg (|q|-v)
    have hAbsSq : |q|^2=q^2 := sq_abs q
    apply (mul_le_mul_iff_right₀ (show 0<2*v by positivity)).mp
    unfold s
    nlinarith only [hSq,hQ,hAbsSq]
  have hBound : v+|q|≤42*v*Real.exp s := by
    have h1 := mul_le_mul_of_nonneg_left hExp (show 0≤42*v by positivity)
    have hvs := mul_nonneg hv.le hs
    nlinarith only [hAbs,h1,hvs,hv]
  calc
    _ ≤ (42*v*Real.exp s)*Real.exp (-(N*v/40)*q^2) :=
      mul_le_mul_of_nonneg_right hBound (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      unfold s
      ring

/-- The Gaussian majorant of the local count remainder is integrable,
with a universal integral bound throughout the resolvable bulk regime. -/
theorem integral_saddle_pair_gaussian_le {N v : ℝ} (hN : 0<N) (hv : 0<v)
    (hNv : 1≤N*v^3) :
    let μ := (volume : Measure ℝ).prod volume
    let F (p : ℝ × ℝ) := N*(v+|p.1|)*Real.exp (-(N*v/40)*(p.1^2+p.2^2))
    Integrable F μ ∧ (∫ p : ℝ × ℝ, F p ∂μ) ≤ 3360*Real.pi := by
  intro μ F
  let a := N*v/80
  let B (p : ℝ × ℝ) := 42*N*v*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))
  have ha : 0<a := by unfold a; positivity
  have hB : Integrable B μ :=
    ((integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)).const_mul (42*N*v)
  have hBound (p : ℝ × ℝ) : ‖F p‖≤B p := by
    have h := saddle_linear_prefactor_gaussian_le hN hv hNv p.1
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold F; positivity)]
    unfold F B a
    rw [show -(N*v/40)*(p.1^2+p.2^2) =
      -(N*v/40)*p.1^2+-(N*v/40)*p.2^2 by ring,Real.exp_add]
    calc
      _ ≤ 42*N*v*(Real.exp (-(N*v/80)*p.1^2)*Real.exp (-(N*v/40)*p.2^2)) := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h hN.le) (Real.exp_nonneg (-(N*v/40)*p.2^2))
        convert hh using 1 <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        apply Real.exp_le_exp.mpr
        have hz := mul_nonneg (mul_pos hN hv).le (sq_nonneg p.2)
        nlinarith only [hz]
  have hFI : Integrable F μ := hB.mono'
    (by unfold F; fun_prop) (ae_of_all _ hBound)
  refine ⟨hFI,(integral_mono_ae hFI hB (ae_of_all _ fun p =>
    (le_abs_self (F p)).trans (by simpa only [Real.norm_eq_abs] using hBound p))).trans ?_⟩
  have hInt : (∫ p : ℝ × ℝ, B p ∂μ)=3360*Real.pi := by
    unfold μ
    rw [show B=(fun p : ℝ × ℝ => 42*N*v*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))) from rfl,
      integral_const_mul,integral_prod_mul (μ:=volume) (ν:=volume)
        (fun q : ℝ => Real.exp (-a*q^2)) (fun q : ℝ => Real.exp (-a*q^2))]
    rw [integral_gaussian a]
    rw [← pow_two,Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]
    unfold a
    field_simp [hN.ne',hv.ne']
    norm_num
  exact hInt.le

/-- A measurable complex-valued integrand controlled by the local
Gaussian count majorant has a uniformly bounded integral. -/
theorem norm_integral_le_of_saddle_pair_gaussian {N v C : ℝ} (hN : 0<N) (hv : 0<v)
    (hNv : 1≤N*v^3) (hC : 0≤C) (f : ℝ × ℝ → ℂ)
    (hf : AEStronglyMeasurable f ((volume : Measure ℝ).prod volume))
    (hBound : ∀ᵐ p ∂((volume : Measure ℝ).prod volume),
      ‖f p‖≤C*(N*(v+|p.1|)*Real.exp (-(N*v/40)*(p.1^2+p.2^2)))) :
    Integrable f ((volume : Measure ℝ).prod volume) ∧
      ‖∫ p : ℝ × ℝ, f p ∂((volume : Measure ℝ).prod volume)‖ ≤ C*(3360*Real.pi) := by
  let F (p : ℝ × ℝ) := N*(v+|p.1|)*Real.exp (-(N*v/40)*(p.1^2+p.2^2))
  obtain ⟨hFI,hInt⟩ := integral_saddle_pair_gaussian_le hN hv hNv
  have hI : Integrable f ((volume : Measure ℝ).prod volume) :=
    (hFI.const_mul C).mono' hf hBound
  refine ⟨hI,(norm_integral_le_of_norm_le (hFI.const_mul C) hBound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hInt hC

end
end AggarwalHuang
