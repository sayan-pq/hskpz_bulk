import AggarwalHuang.DysonCountIntegratePhase

/-!
# The exact cross-half-line complex Laplace integral

Opposite real signs provide actual absolute integrability in the two
observation variables and yield the two resolvent denominators.
-/
namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section

lemma exp_neg_real_shift_eq_div (t s y : ℝ) (A : ℂ) :
    Complex.exp (-((y-s:ℝ):ℂ)*A/(t:ℂ))=
      Complex.exp ((-A/(t:ℂ))*(y:ℂ))/Complex.exp ((-A/(t:ℂ))*(s:ℂ)) := by
  rw [←Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem integrableOn_exp_complex_shift_Ioi {t : ℝ} (ht : 0 < t) (s : ℝ) {A : ℂ}
    (hA : 0 < A.re) :
    IntegrableOn (fun y : ℝ => Complex.exp (-((y-s:ℝ):ℂ)*A/(t:ℂ))) (Ioi s) := by
  have ha : (-A/(t:ℂ)).re < 0 := by
    rw [Complex.div_ofReal_re,Complex.neg_re]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hA) ht
  simpa only [IntegrableOn, exp_neg_real_shift_eq_div] using
    (integrableOn_exp_mul_complex_Ioi ha s).div_const (Complex.exp ((-A/(t:ℂ))*(s:ℂ)))

theorem integrableOn_exp_complex_shift_Iic {t : ℝ} (ht : 0 < t) (s : ℝ) {B : ℂ}
    (hB : B.re < 0) :
    IntegrableOn (fun z : ℝ => Complex.exp (-((z-s:ℝ):ℂ)*B/(t:ℂ))) (Iic s) := by
  have hb : 0 < (-B/(t:ℂ)).re := by
    rw [Complex.div_ofReal_re,Complex.neg_re]
    exact div_pos (neg_pos.mpr hB) ht
  simpa only [IntegrableOn, exp_neg_real_shift_eq_div] using
    (integrableOn_exp_mul_complex_Iic hb s).div_const (Complex.exp ((-B/(t:ℂ))*(s:ℂ)))

theorem integral_exp_complex_shift_Ioi {t : ℝ} (ht : 0 < t) (s : ℝ) {A : ℂ}
    (hA : 0 < A.re) :
    (∫ y : ℝ in Ioi s,Complex.exp (-((y-s:ℝ):ℂ)*A/(t:ℂ)))=(t:ℂ)/A := by
  have h := integral_exp_dysonPhase_shift_Ioi ht s (w := A) (z := 0) (by simpa using hA)
  simpa only [sub_zero] using h

theorem integral_exp_complex_shift_Iic {t : ℝ} (ht : 0 < t) (s : ℝ) {B : ℂ}
    (hB : B.re < 0) :
    (∫ z : ℝ in Iic s,Complex.exp (-((z-s:ℝ):ℂ)*B/(t:ℂ)))= -(t:ℂ)/B := by
  let b : ℂ := -B/(t:ℂ)
  have hb : 0 < b.re := by
    rw [show b= -B/(t:ℂ) from rfl,Complex.div_ofReal_re,Complex.neg_re]
    exact div_pos (neg_pos.mpr hB) ht
  have hb0 : b ≠ 0 := by intro h;rw [h,Complex.zero_re] at hb;exact (lt_irrefl 0) hb
  have hB0 : B ≠ 0 := by intro h;rw [h,Complex.zero_re] at hB;exact (lt_irrefl 0) hB
  simp_rw [exp_neg_real_shift_eq_div]
  rw [integral_div,integral_exp_mul_complex_Iic hb]
  change Complex.exp (b*(s:ℂ))/b/Complex.exp (b*(s:ℂ))= -(t:ℂ)/B
  field_simp [Complex.exp_ne_zero,hb0,hB0,Complex.ofReal_ne_zero.mpr ht.ne']
  dsimp [b]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

lemma exp_cross_halfline_factor (t s : ℝ) (A B : ℂ) (p : ℝ × ℝ) :
    Complex.exp (-((p.1-s:ℝ):ℂ)*A/(t:ℂ)-((p.2-s:ℝ):ℂ)*B/(t:ℂ))=
      Complex.exp (-((p.1-s:ℝ):ℂ)*A/(t:ℂ))*
        Complex.exp (-((p.2-s:ℝ):ℂ)*B/(t:ℂ)) := by
  rw [←Complex.exp_add]
  congr 1
  ring

theorem integrableOn_exp_cross_halfline {t : ℝ} (ht : 0 < t) (s : ℝ) {A B : ℂ}
    (hA : 0 < A.re) (hB : B.re < 0) :
    IntegrableOn (fun p : ℝ × ℝ =>
      Complex.exp (-((p.1-s:ℝ):ℂ)*A/(t:ℂ)-((p.2-s:ℝ):ℂ)*B/(t:ℂ)))
      ((Ioi s) ×ˢ (Iic s)) ((volume : Measure ℝ).prod volume) := by
  have h := (integrableOn_exp_complex_shift_Ioi ht s hA).mul_prod
    (integrableOn_exp_complex_shift_Iic ht s hB)
  rw [Measure.prod_restrict] at h
  simpa only [IntegrableOn, exp_cross_halfline_factor] using h

theorem integral_exp_cross_halfline {t : ℝ} (ht : 0 < t) (s : ℝ) {A B : ℂ}
    (hA : 0 < A.re) (hB : B.re < 0) :
    (∫ p : ℝ × ℝ in (Ioi s) ×ˢ (Iic s),
      Complex.exp (-((p.1-s:ℝ):ℂ)*A/(t:ℂ)-((p.2-s:ℝ):ℂ)*B/(t:ℂ))
        ∂((volume : Measure ℝ).prod volume))= -(t:ℂ)^2/(A*B) := by
  rw [←Measure.prod_restrict]
  simp_rw [exp_cross_halfline_factor]
  rw [integral_prod_mul
    (fun y : ℝ => Complex.exp (-((y-s:ℝ):ℂ)*A/(t:ℂ)))
    (fun z : ℝ => Complex.exp (-((z-s:ℝ):ℂ)*B/(t:ℂ))),
    integral_exp_complex_shift_Ioi ht s hA,
    integral_exp_complex_shift_Iic ht s hB]
  rw [div_mul_div_comm]
  congr 1
  ring

theorem integrableOn_const_mul_exp_cross_halfline {t : ℝ} (ht : 0 < t) (s : ℝ) {A B : ℂ}
    (hA : 0 < A.re) (hB : B.re < 0) (C : ℂ) :
    IntegrableOn (fun p : ℝ × ℝ => C*
      Complex.exp (-((p.1-s:ℝ):ℂ)*A/(t:ℂ)-((p.2-s:ℝ):ℂ)*B/(t:ℂ)))
      ((Ioi s) ×ˢ (Iic s)) ((volume : Measure ℝ).prod volume) :=
  (integrableOn_exp_cross_halfline ht s hA hB).const_mul C

theorem integral_const_mul_exp_cross_halfline {t : ℝ} (ht : 0 < t) (s : ℝ) {A B : ℂ}
    (hA : 0 < A.re) (hB : B.re < 0) (C : ℂ) :
    (∫ p : ℝ × ℝ in (Ioi s) ×ˢ (Iic s),C*
      Complex.exp (-((p.1-s:ℝ):ℂ)*A/(t:ℂ)-((p.2-s:ℝ):ℂ)*B/(t:ℂ))
        ∂((volume : Measure ℝ).prod volume))= C*(-(t:ℂ)^2/(A*B)) := by
  rw [integral_const_mul,integral_exp_cross_halfline ht s hA hB]

end
end AggarwalHuang
