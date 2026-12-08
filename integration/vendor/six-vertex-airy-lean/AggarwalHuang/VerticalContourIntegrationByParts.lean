import AggarwalHuang.VerticalContourDoublePole
import AggarwalHuang.DysonCircularPhaseResidue

/-!
# Reducing the order of the count-contour pole
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory Polynomial
open scoped Interval Topology

noncomputable section

/-- The polynomial numerator after differentiating the Gaussian factor. -/
def gaussianInverseHeatDerivativePolynomial (p : Polynomial ℂ) (t y : ℝ) : Polynomial ℂ :=
  p.derivative+C ((t:ℂ)⁻¹)*(X-C (y:ℂ))*p

theorem hasDerivAt_gaussianInverseHeatIntegrand (p : Polynomial ℂ)
    {t : ℝ} (ht : 0<t) (y : ℝ) (w : ℂ) :
    HasDerivAt (gaussianInverseHeatIntegrand p t y)
      (gaussianInverseHeatIntegrand (gaussianInverseHeatDerivativePolynomial p t y) t y w) w := by
  have hQ := (((hasDerivAt_id w).sub_const (y:ℂ)).pow 2).div_const ((2*t:ℝ):ℂ)
  have h := (p.hasDerivAt w).mul hQ.cexp
  unfold gaussianInverseHeatIntegrand gaussianInverseHeatDerivativePolynomial
  convert h using 1
  · rfl
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_X,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

theorem deriv_gaussianInverseHeatIntegrand_eq (p : Polynomial ℂ)
    {t : ℝ} (ht : 0<t) (y : ℝ) :
    deriv (gaussianInverseHeatIntegrand p t y) =
      gaussianInverseHeatIntegrand (gaussianInverseHeatDerivativePolynomial p t y) t y := by
  funext w
  exact (hasDerivAt_gaussianInverseHeatIntegrand p ht y w).deriv

/-- Gaussian-polynomial vertical numerators divided by a pole at a
positive horizontal distance are integrable. -/
theorem integrable_gaussianInverseHeatIntegrand_div_vertical (p : Polynomial ℂ)
    {t : ℝ} (ht : 0<t) (y c : ℝ) (z : ℂ) (hc : c≠z.re) (k : ℕ) :
    Integrable (fun a : ℝ => gaussianInverseHeatIntegrand p t y ((c:ℂ)+(a:ℂ)*I)/
      (((c:ℂ)+(a:ℂ)*I)-z)^k) := by
  let A (a : ℝ) := ((c:ℂ)+(a:ℂ)*I)-z
  have hNe (a : ℝ) : A a≠0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [A,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,
      Complex.zero_re] at h
    exact hc (sub_eq_zero.mp h)
  have hC : Continuous (fun a : ℝ => gaussianInverseHeatIntegrand p t y ((c:ℂ)+(a:ℂ)*I)/(A a)^k) := by
    apply Continuous.div
    · exact (differentiable_gaussianInverseHeatIntegrand p t y).continuous.comp (by fun_prop)
    · unfold A
      fun_prop
    · intro a
      exact pow_ne_zero _ (hNe a)
  have hNorm (a : ℝ) : |c-z.re|≤‖A a‖ := by
    simpa only [A,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
      using Complex.abs_re_le_norm (A a)
  have hI := (integrable_gaussianInverseHeatIntegrand_vertical p ht y c).norm.div_const
    ((|c-z.re|:ℝ)^k)
  refine hI.mono' hC.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  rw [norm_div,norm_pow]
  exact div_le_div₀ (norm_nonneg _) le_rfl
    (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hc)) k)
    (pow_le_pow_left₀ (abs_nonneg _) (hNorm a) k)

/-- Integration by parts replaces the squared pole with a simple pole
and a numerator that vanishes at each saddle of the phase. -/
theorem integral_gaussianInverseHeatIntegrand_doublePole_eq_deriv_singlePole
    (p : Polynomial ℂ) {t : ℝ} (ht : 0<t) (y c : ℝ) (z : ℂ) (hc : c≠z.re) :
    (∫ a : ℝ, gaussianInverseHeatIntegrand p t y ((c:ℂ)+(a:ℂ)*I)/
      (((c:ℂ)+(a:ℂ)*I)-z)^2) =
    ∫ a : ℝ, deriv (gaussianInverseHeatIntegrand p t y) ((c:ℂ)+(a:ℂ)*I)/
      (((c:ℂ)+(a:ℂ)*I)-z) := by
  let F := gaussianInverseHeatIntegrand p t y
  let A (a : ℝ) := (c:ℂ)+(a:ℂ)*I
  let V (a : ℝ) := F (A a)/(A a-z)^2
  let W (a : ℝ) := deriv F (A a)/(A a-z)
  have hNe (a : ℝ) : A a-z≠0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [A,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,
      Complex.zero_re] at h
    exact hc (sub_eq_zero.mp h)
  have hVI : Integrable V :=
    integrable_gaussianInverseHeatIntegrand_div_vertical p ht y c z hc 2
  have hWI : Integrable W := by
    unfold W F
    rw [deriv_gaussianInverseHeatIntegrand_eq p ht y]
    simpa only [pow_one] using integrable_gaussianInverseHeatIntegrand_div_vertical
      (gaussianInverseHeatDerivativePolynomial p t y) ht y c z hc 1
  have hD (a : ℝ) : HasDerivAt (fun a : ℝ => F (A a)/(A a-z)) (I*(W a-V a)) a := by
    have hA : HasDerivAt A I a := by
      have hh := (((hasDerivAt_id a).ofReal_comp).mul_const I).const_add (c:ℂ)
      simpa only [id_eq,Complex.ofReal_one,one_mul,A] using hh
    have hDF : HasDerivAt (fun a => F (A a)) (I*deriv F (A a)) a := by
      simpa only [Function.comp_def, smul_eq_mul] using
        ((differentiable_gaussianInverseHeatIntegrand p t y (A a)).hasDerivAt.scomp a hA)
    have hh := hDF.div (hA.sub_const z) (hNe a)
    convert hh using 1
    unfold W V
    field_simp [hNe a]
  have hDerivInt : Integrable (fun a => I*(W a-V a)) := (hWI.sub hVI).const_mul I
  have hFTC (n : ℕ) : (∫ a : ℝ in -(n:ℝ)..(n:ℝ), I*(W a-V a)) =
      F (A n)/(A n-z)-F (A (-(n:ℝ)))/(A (-(n:ℝ))-z) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hD a) hDerivInt.intervalIntegrable
  obtain ⟨g,hgi,hNeg,hPos,hBound⟩ := exists_gaussianInverseHeatIntegrand_strip_bound p ht y c c
  have hDiv (q : ℕ → ℝ) (hq : Tendsto q atTop atTop ∨ Tendsto q atTop atBot) :
      Tendsto (fun n => F (A (q n))/(A (q n)-z)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun n => g (q n)/|c-z.re|)
    · intro n
      rw [norm_div]
      have hNorm : |c-z.re|≤‖A (q n)-z‖ := by
        simpa only [A,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
          using Complex.abs_re_le_norm (A (q n)-z)
      exact div_le_div₀ ((norm_nonneg _).trans (hBound c left_mem_uIcc (q n)))
        (hBound c left_mem_uIcc (q n)) (abs_pos.mpr (sub_ne_zero.mpr hc)) hNorm
    · have hg : Tendsto (g ∘ q) atTop (𝓝 0) := hq.elim (hPos.comp ·) (hNeg.comp ·)
      have hh : Tendsto (fun n => g (q n)/|c-z.re|) atTop (𝓝 ((0:ℝ)/|c-z.re|)) :=
        hg.div_const |c-z.re|
      simpa only [zero_div] using hh
  have hR := hDiv (fun n => (n:ℝ)) (Or.inl tendsto_natCast_atTop_atTop)
  have hL := hDiv (fun n => -(n:ℝ)) (Or.inr
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))
  have hLim : Tendsto (fun n : ℕ => ∫ a : ℝ in -(n:ℝ)..(n:ℝ), I*(W a-V a))
      atTop (𝓝 (∫ a : ℝ, I*(W a-V a))) := intervalIntegral_tendsto_integral hDerivInt
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simp_rw [hFTC] at hLim
  have hZero : (∫ a : ℝ, I*(W a-V a))=0 :=
    tendsto_nhds_unique hLim (by simpa using hR.sub hL)
  rw [integral_const_mul,integral_sub hWI hVI] at hZero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left Complex.I_ne_zero)).symm

end
end AggarwalHuang
