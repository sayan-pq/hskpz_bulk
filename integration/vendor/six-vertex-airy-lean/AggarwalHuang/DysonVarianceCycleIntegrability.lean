import AggarwalHuang.DysonVarianceCycleLaplace
import AggarwalHuang.DysonCountContourIntegrability
import AggarwalHuang.DysonTwoSaddleGaussianFactor

/-!
# Absolute integrability of the physical variance cycle on separated contours

The physical variables have uniform exponential half-line decay. The
two vertical factors are genuine Gaussian-polynomial L¹ functions, and
the two circular inverse factors are bounded on their compact contour.
-/
namespace AggarwalHuang
open Set Filter Complex MeasureTheory Metric Polynomial
open scoped Topology
noncomputable section

abbrev DysonVarianceCycleParameters := (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))

def dysonVarianceCycleSeparatedIntegrand {n : ℕ} (x : Fin n → ℝ)
    (t _s cR cL r : ℝ) (q : DysonVarianceCycleParameters) : ℂ :=
  let w₁ := (cR:ℂ)+(q.2.1.1:ℂ)*I
  let w₂ := (cL:ℂ)+(q.2.2.1:ℂ)*I
  let z₁ := circleMap (0:ℂ) r q.2.1.2
  let z₂ := circleMap (0:ℂ) r q.2.2.2
  (z₁*I)*(z₂*I)*dysonVarianceCyclePhysicalIntegrand x t w₁ z₁ w₂ z₂ q.1

def dysonVarianceCycleSeparatedMeasure (s : ℝ) : Measure DysonVarianceCycleParameters :=
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  ((volume.restrict (Ioi s)).prod (volume.restrict (Iic s))).prod
    ((volume.prod ν).prod (volume.prod ν))

set_option maxHeartbeats 1000000 in
theorem integrable_dysonVarianceCycleSeparatedIntegrand {n : ℕ} {t cR cL r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| < r) (s : ℝ) :
    Integrable (dysonVarianceCycleSeparatedIntegrand x t s cR cL r)
      (dysonVarianceCycleSeparatedMeasure s) := by
  let μR := (volume : Measure ℝ).restrict (Ioi s)
  let μL := (volume : Measure ℝ).restrict (Iic s)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let WR (a : ℝ) := (cR:ℂ)+(a:ℂ)*I
  let WL (a : ℝ) := (cL:ℂ)+(a:ℂ)*I
  let Z (θ : ℝ) := circleMap (0:ℂ) r θ
  let P := dysonStartingPolynomial x
  let F := gaussianInverseHeatIntegrand P t s
  let G := dysonVarianceCycleSeparatedIntegrand x t s cR cL r
  have hFcont : Continuous F := by unfold F gaussianInverseHeatIntegrand;fun_prop
  have hFne : ∀ z ∈ sphere (0:ℂ) r,F z ≠ 0 := by
    intro z hz
    unfold F gaussianInverseHeatIntegrand
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    unfold P dysonStartingPolynomial
    apply Lagrange.eval_nodal_not_at_node
    intro i _ he
    have hNorm : ‖z‖=r := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hNorm
    exact (hx i).ne hNorm
  obtain ⟨b,hb⟩ := (isCompact_sphere (0:ℂ) r).bddAbove_image
    ((hFcont.continuousOn.inv₀ hFne).norm)
  let B := max b 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ‖(F z)⁻¹‖ ≤ B :=
    (hb ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  have hZ (θ : ℝ) : ‖Z θ‖=r := by simp [Z,abs_of_pos hr]
  have hZS (θ : ℝ) : Z θ ∈ sphere (0:ℂ) r := by
    simpa only [Metric.mem_sphere,dist_zero_right] using hZ θ
  have hZNode (θ : ℝ) (i : Fin n) : Z θ ≠ (x i:ℂ) := by
    intro h
    have hNorm := hZ θ
    rw [h,Complex.norm_real,Real.norm_eq_abs] at hNorm
    exact (hx i).ne hNorm
  have hWRNode (a : ℝ) (i : Fin n) : WR a ≠ (x i:ℂ) := by
    intro h
    have hRe := congrArg Complex.re h
    have hxR := (abs_lt.mp (hx i)).2
    simp only [WR,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] at hRe
    linarith
  have hWLNode (a : ℝ) (i : Fin n) : WL a ≠ (x i:ℂ) := by
    intro h
    have hRe := congrArg Complex.re h
    have hxL := (abs_lt.mp (hx i)).1
    simp only [WL,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] at hRe
    linarith
  let δR := cR-r
  let δL := -r-cL
  have hδR : 0 < δR := sub_pos.mpr hcR
  have hδL : 0 < δL := by dsimp [δL];linarith
  have hSepR (a θ : ℝ) : δR ≤ (WR a-Z θ).re ∧ δR ≤ ‖WR a-Z θ‖ := by
    have hU := (Complex.re_le_norm (Z θ)).trans_eq (hZ θ)
    have hRe : (WR a-Z θ).re=cR-(Z θ).re := by simp [WR,Complex.sub_re,Complex.add_re,Complex.mul_re]
    have hBound : δR ≤ (WR a-Z θ).re := by rw [hRe];dsimp [δR];linarith
    exact ⟨hBound,hBound.trans (Complex.re_le_norm _)⟩
  have hSepL (a θ : ℝ) : (WL a-Z θ).re ≤ -δL ∧ δL ≤ ‖WL a-Z θ‖ := by
    have hU := (Complex.abs_re_le_norm (Z θ)).trans_eq (hZ θ)
    have hRe : (WL a-Z θ).re=cL-(Z θ).re := by simp [WL,Complex.sub_re,Complex.add_re,Complex.mul_re]
    have hLower := (abs_le.mp hU).1
    have hBound : (WL a-Z θ).re ≤ -δL := by rw [hRe];dsimp [δL];linarith
    exact ⟨hBound,(show δL ≤ |(WL a-Z θ).re| by rw [abs_of_neg (hBound.trans_lt (neg_neg_of_pos hδL))];linarith).trans
      (Complex.abs_re_le_norm _)⟩
  let ER (y : ℝ) := Real.exp (-(δR/t)*(y-s))
  let EL (z : ℝ) := Real.exp ((δL/t)*(z-s))
  have hER : Integrable ER μR := by
    have hEq (y : ℝ) : ER y=Real.exp ((δR/t)*s)*Real.exp (-(δR/t)*y) := by
      unfold ER;rw [←Real.exp_add];congr 1;ring
    rw [funext hEq]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (div_pos hδR ht)) s).const_mul _
  have hEL : Integrable EL μL := by
    have hEq (z : ℝ) : EL z=Real.exp (-(δL/t)*s)*Real.exp ((δL/t)*z) := by
      unfold EL;rw [←Real.exp_add];congr 1;ring
    rw [funext hEq]
    exact (integrableOn_exp_mul_Iic (div_pos hδL ht) s).const_mul _
  have hExp (y z a₁ a₂ θ₁ θ₂ : ℝ) (hy : s < y) (hz : z ≤ s) :
      ‖Complex.exp (-((y-s:ℝ):ℂ)*(WR a₁-Z θ₂)/(t:ℂ)-
        ((z-s:ℝ):ℂ)*(WL a₂-Z θ₁)/(t:ℂ))‖ ≤ ER y*EL z := by
    rw [show Complex.exp (-((y-s:ℝ):ℂ)*(WR a₁-Z θ₂)/(t:ℂ)-
        ((z-s:ℝ):ℂ)*(WL a₂-Z θ₁)/(t:ℂ))=
      Complex.exp (-((y-s:ℝ):ℂ)*(WR a₁-Z θ₂)/(t:ℂ))*
      Complex.exp (-((z-s:ℝ):ℂ)*(WL a₂-Z θ₁)/(t:ℂ)) by rw [←Complex.exp_add];congr 1;ring,
      norm_mul,norm_exp_dysonPhase_shift,norm_exp_dysonPhase_shift]
    apply mul_le_mul _ _ (Real.exp_pos _).le (Real.exp_pos _).le
    · rw [Real.exp_le_exp]
      have h := mul_le_mul_of_nonpos_left (hSepR a₁ θ₂).1 (neg_nonpos.mpr (sub_pos.mpr hy).le)
      exact (div_le_div_of_nonneg_right h ht.le).trans_eq (by ring)
    · rw [Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left (hSepL a₂ θ₁).1 (neg_nonneg.mpr (sub_nonpos.mpr hz))
      exact (div_le_div_of_nonneg_right h ht.le).trans_eq (by ring)
  have hFWR : Integrable (fun a => ‖F (WR a)‖) volume :=
    (integrable_gaussianInverseHeatIntegrand_vertical P ht s cR).norm
  have hFWL : Integrable (fun a => ‖F (WL a)‖) volume :=
    (integrable_gaussianInverseHeatIntegrand_vertical P ht s cL).norm
  have hν : IsFiniteMeasure ν := ⟨by
    simp only [ν,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure ν := hν
  let K := r^2*B^2/(δR*δL)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos hδR hδL).le
  let D (q : DysonVarianceCycleParameters) :=
    (ER q.1.1*EL q.1.2)*(((K*‖F (WR q.2.1.1)‖)*(1:ℝ))*(‖F (WL q.2.2.1)‖*(1:ℝ)))
  have hD : Integrable D ((μR.prod μL).prod ((volume.prod ν).prod (volume.prod ν))) :=
    (hER.mul_prod hEL).mul_prod (((hFWR.const_mul K).mul_prod (integrable_const _)).mul_prod
      (hFWL.mul_prod (integrable_const _)))
  have hCommon (a₁ a₂ θ₁ θ₂ : ℝ) :
      Complex.exp (finiteDysonPhase t s x (WR a₁)-finiteDysonPhase t s x (Z θ₁)+
        finiteDysonPhase t s x (WL a₂)-finiteDysonPhase t s x (Z θ₂))=
      (F (WR a₁)*(F (Z θ₁))⁻¹)*(F (WL a₂)*(F (Z θ₂))⁻¹) := by
    rw [show finiteDysonPhase t s x (WR a₁)-finiteDysonPhase t s x (Z θ₁)+
      finiteDysonPhase t s x (WL a₂)-finiteDysonPhase t s x (Z θ₂)=
      (finiteDysonPhase t s x (WR a₁)-finiteDysonPhase t s x (Z θ₁))+
      (finiteDysonPhase t s x (WL a₂)-finiteDysonPhase t s x (Z θ₂)) by ring,
      Complex.exp_add,Complex.exp_sub,Complex.exp_sub,
      exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t s (WR a₁) (hWRNode a₁),
      exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t s (WL a₂) (hWLNode a₂),
      exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t s (Z θ₁) (hZNode θ₁),
      exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t s (Z θ₂) (hZNode θ₂)]
    rfl
  have hG (q : DysonVarianceCycleParameters) : G q=
      ((Z q.2.1.2*I)*(Z q.2.2.2*I))*
      (((F (WR q.2.1.1)*(F (Z q.2.1.2))⁻¹)*(F (WL q.2.2.1)*(F (Z q.2.2.2))⁻¹))/
        ((WR q.2.1.1-Z q.2.1.2)*(WL q.2.2.1-Z q.2.2.2)))*
      Complex.exp (-((q.1.1-s:ℝ):ℂ)*(WR q.2.1.1-Z q.2.2.2)/(t:ℂ)-
        ((q.1.2-s:ℝ):ℂ)*(WL q.2.2.1-Z q.2.1.2)/(t:ℂ)) := by
    dsimp only [G,dysonVarianceCycleSeparatedIntegrand]
    rw [dysonVarianceCyclePhysicalIntegrand_eq_common_phase x ht s,hCommon]
    ring
  have hMeas : Measurable G := by
    rw [funext hG]
    unfold F WR WL Z gaussianInverseHeatIntegrand
    fun_prop
  change Integrable G ((μR.prod μL).prod ((volume.prod ν).prod (volume.prod ν)))
  apply hD.mono' hMeas.aestronglyMeasurable
  have hPhys : ∀ᵐ p : ℝ × ℝ ∂μR.prod μL,s < p.1 ∧ p.2 ≤ s := by
    dsimp only [μR,μL]
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Iic))
  have hEvent : ∀ᵐ q : DysonVarianceCycleParameters
      ∂(μR.prod μL).prod ((volume.prod ν).prod (volume.prod ν)),s < q.1.1 ∧ q.1.2 ≤ s := by
    have hMeasSet : MeasurableSet {q : DysonVarianceCycleParameters | s < q.1.1 ∧ q.1.2 ≤ s} :=
      (measurableSet_Ioi.prod measurableSet_Iic).preimage measurable_fst
    exact (Measure.ae_prod_iff_ae_ae hMeasSet).2
      (hPhys.mono (fun p hp => ae_of_all _ fun _ => hp))
  filter_upwards [hEvent] with q hq
  rw [hG]
  simp only [norm_mul,norm_div,norm_I,mul_one,hZ]
  let U := ‖F (WR q.2.1.1)‖
  let V := ‖F (WL q.2.2.1)‖
  let J₁ := ‖(F (Z q.2.1.2))⁻¹‖
  let J₂ := ‖(F (Z q.2.2.2))⁻¹‖
  have hU : 0 ≤ U := norm_nonneg _
  have hV : 0 ≤ V := norm_nonneg _
  have hNum : (U*J₁)*(V*J₂) ≤ (U*V)*B^2 := by
    have h := mul_le_mul (hB _ (hZS q.2.1.2)) (hB _ (hZS q.2.2.2))
      (norm_nonneg _) hB0
    have hh := mul_le_mul_of_nonneg_left h (mul_nonneg hU hV)
    simpa only [J₁,J₂,U,V,pow_two,mul_assoc,mul_left_comm,mul_comm] using hh
  have hDen : δR*δL ≤ ‖WR q.2.1.1-Z q.2.1.2‖*‖WL q.2.2.1-Z q.2.2.2‖ :=
    mul_le_mul (hSepR _ _).2 (hSepL _ _).2 hδL.le (norm_nonneg _)
  have hRatio : (U*J₁)*(V*J₂)/(‖WR q.2.1.1-Z q.2.1.2‖*‖WL q.2.2.1-Z q.2.2.2‖) ≤
      ((U*V)*B^2)/(δR*δL) :=
    (div_le_div_of_nonneg_right hNum (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hU hV) (sq_nonneg _))
        (mul_pos hδR hδL) hDen)
  have hAmp := mul_le_mul_of_nonneg_left hRatio (mul_nonneg hr.le hr.le)
  have hFinal := mul_le_mul hAmp (hExp q.1.1 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2 hq.1 hq.2)
    (norm_nonneg _) (mul_nonneg (mul_nonneg hr.le hr.le)
      (div_nonneg (mul_nonneg (mul_nonneg hU hV) (sq_nonneg _)) (mul_pos hδR hδL).le))
  exact hFinal.trans_eq (by dsimp [D,K,U,V,J₁,J₂];ring)

end
end AggarwalHuang
