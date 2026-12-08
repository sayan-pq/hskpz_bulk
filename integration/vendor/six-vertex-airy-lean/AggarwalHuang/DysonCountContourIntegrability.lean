import AggarwalHuang.DysonCountIntegratePhase
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrable domination for the deformed half-line count on separated contours
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory Metric Polynomial
open scoped Interval

noncomputable section

/-- The deformed phase kernel on the observation half-line, in real
coordinates for the vertical line and circular contour. -/
def dysonSeparatedCountIntegrand {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (s c r y a θ : ℝ) : ℂ :=
  let w := (c:ℂ)+(a:ℂ)*I
  let z := circleMap (0:ℂ) r θ
  let P := dysonStartingPolynomial x
  (z*I)*(gaussianInverseHeatIntegrand P t s w*(gaussianInverseHeatIntegrand P t s z)⁻¹/(w-z))*
    Complex.exp (-((y-s:ℝ):ℂ)*(w-z)/(t:ℂ))

/-- The half-line observable and the two separated contours have a
common integrable bound. -/
theorem integrable_dysonSeparatedCountIntegrand {n : ℕ} {t c r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hc : r < c)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| < r) (s : ℝ) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => dysonSeparatedCountIntegrand t x s c r q.1 q.2.1 q.2.2)
      ((volume.restrict (Ioi s)).prod (volume.prod (volume.restrict (Ioc 0 (2*Real.pi))))) := by
  let μ := (volume : Measure ℝ).restrict (Ioi s)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let W (a : ℝ) := (c:ℂ)+(a:ℂ)*I
  let Z (θ : ℝ) := circleMap (0:ℂ) r θ
  let P := dysonStartingPolynomial x
  let F := gaussianInverseHeatIntegrand P t s
  let G (q : ℝ × (ℝ × ℝ)) := dysonSeparatedCountIntegrand t x s c r q.1 q.2.1 q.2.2
  have hCont : Continuous F := by unfold F gaussianInverseHeatIntegrand; fun_prop
  have hF : ∀ z ∈ sphere (0:ℂ) r, F z ≠ 0 := by
    intro z hz
    unfold F gaussianInverseHeatIntegrand
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    unfold P dysonStartingPolynomial
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    intro h
    have hn : ‖z‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    rw [h,Complex.norm_real,Real.norm_eq_abs] at hn
    exact (hx i).ne hn
  obtain ⟨b,hb⟩ := (isCompact_sphere (0:ℂ) r).bddAbove_image
    ((hCont.continuousOn.inv₀ hF).norm)
  let B := max b 0
  have hB₀ : 0 ≤ B := le_max_right _ _
  have hB (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ‖(F z)⁻¹‖ ≤ B :=
    (hb ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  have hZ (θ : ℝ) : ‖Z θ‖=r := by simp [Z,abs_of_pos hr]
  have hZS (θ : ℝ) : Z θ ∈ sphere (0:ℂ) r := by simpa [Metric.mem_sphere,dist_zero_right] using hZ θ
  have hδ : 0 < c-r := sub_pos.mpr hc
  have hSep (a θ : ℝ) : c-r ≤ (W a-Z θ).re ∧ c-r ≤ ‖W a-Z θ‖ := by
    have hU := (Complex.re_le_norm (Z θ)).trans_eq (hZ θ)
    have hRe : (W a-Z θ).re=c-(Z θ).re := by simp [W,Complex.sub_re,Complex.add_re,Complex.mul_re]
    rw [hRe]
    exact ⟨sub_le_sub_left hU _,(sub_le_sub_left hU _).trans (hRe ▸ Complex.re_le_norm _)⟩
  let k := (c-r)/t
  have hk : 0 < k := div_pos hδ ht
  let E (y : ℝ) := Real.exp (-k*(y-s))
  have hExp (y : ℝ) (hy : s < y) (a θ : ℝ) :
      ‖Complex.exp (-((y-s:ℝ):ℂ)*(W a-Z θ)/(t:ℂ))‖ ≤ E y := by
    rw [norm_exp_dysonPhase_shift,Real.exp_le_exp]
    unfold k
    have h := mul_le_mul_of_nonpos_left (hSep a θ).1 (neg_nonpos.mpr (sub_pos.mpr hy).le)
    exact (div_le_div_of_nonneg_right h ht.le).trans_eq (by ring)
  have hE : Integrable E μ := by
    have h (y : ℝ) : E y = Real.exp (k*s)*Real.exp (-k*y) := by
      unfold E
      rw [← Real.exp_add]
      congr 1
      ring
    rw [funext h]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) s).const_mul _
  have hFW : Integrable (fun a => ‖F (W a)‖) volume :=
    (integrable_gaussianInverseHeatIntegrand_vertical P ht s c).norm
  have hν : IsFiniteMeasure ν := ⟨by
    simp only [ν,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure ν := hν
  let K := r*B/(c-r)
  let D (q : ℝ × (ℝ × ℝ)) := E q.1*(K*‖F (W q.2.1)‖*(1:ℝ))
  have hD : Integrable D (μ.prod (volume.prod ν)) :=
    hE.mul_prod ((hFW.const_mul K).mul_prod (integrable_const _))
  have hMeas : Measurable G := by
    unfold G dysonSeparatedCountIntegrand gaussianInverseHeatIntegrand
    fun_prop
  apply hD.mono' hMeas.aestronglyMeasurable
  have hY : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂μ.prod (volume.prod ν), s < q.1 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst : Measurable (Prod.fst : ℝ × (ℝ × ℝ) → ℝ))
      measurableSet_Ioi)).2
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => ae_of_all _ fun _ => h)
  filter_upwards [hY] with q hq
  obtain ⟨y,⟨a,θ⟩⟩ := q
  change s < y at hq
  change ‖(Z θ*I)*(F (W a)*(F (Z θ))⁻¹/(W a-Z θ))*
      cexp (-((y-s:ℝ):ℂ)*(W a-Z θ)/(t:ℂ))‖ ≤ E y*(K*‖F (W a)‖*1)
  simp only [norm_mul,hZ,norm_I,mul_one,norm_div]
  have hL := mul_le_mul_of_nonneg_left (hB _ (hZS θ)) (norm_nonneg (F (W a)))
  have hR := (div_le_div_of_nonneg_right hL (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB₀) hδ (hSep a θ).2)
  have hM := mul_le_mul (mul_le_mul_of_nonneg_left hR hr.le) (hExp y hq a θ)
    (norm_nonneg _) (mul_nonneg hr.le (div_nonneg (mul_nonneg (norm_nonneg _) hB₀) hδ.le))
  exact hM.trans_eq (by unfold K; ring)

end
end AggarwalHuang
