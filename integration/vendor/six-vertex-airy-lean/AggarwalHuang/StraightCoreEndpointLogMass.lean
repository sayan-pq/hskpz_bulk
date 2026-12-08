import AggarwalHuang.DysonStraightCrossCoreGeometry
import AggarwalHuang.CoreEndpointLogBudget
import AggarwalHuang.ReflectedEndpointComplexLogBound

/-! # Endpoint logarithms on a genuine straight positive-height core are integrable -/
namespace AggarwalHuang
open Complex Set MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

private theorem abs_log_distance_comparable_five {r d : ℝ} (hr : 0 < r)
    (hLo : r/5 ≤ d) (hHi : d ≤ 5*r) : |Real.log d| ≤ |Real.log r|+Real.log 5 := by
  have hd : 0 < d := (by positivity : 0 < r/5).trans_le hLo
  have hL := Real.log_le_log (by positivity : 0 < r/5) hLo
  have hU := Real.log_le_log hd hHi
  rw [Real.log_div hr.ne' (by norm_num : (5:ℝ)≠0)] at hL
  rw [Real.log_mul (by norm_num : (5:ℝ)≠0) hr.ne'] at hU
  have h5 : 0 ≤ Real.log (5:ℝ) := Real.log_nonneg (by norm_num)
  exact abs_le.mpr ⟨by linarith only [hL,neg_abs_le (Real.log r),h5],
    by linarith only [hU,le_abs_self (Real.log r)]⟩

theorem straight_core_endpoint_complex_log_bound
    {z₀ z₁ s : ℂ} {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (hsv : s.im=v)
    (hSmall : 6*r ≤ v)
    (hPath : ∀ q ∈ Icc (0:ℝ) 1,‖(straightDysonContourArc z₀ z₁).path q-s‖ ≤ 3*r)
    (hLo : r/5 ≤ ‖z₁-z₀‖) (hHi : ‖z₁-z₀‖ ≤ 5*r)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (left e f : Bool) :
    let x := if left then q else 1-q
    let zEnd := if left then z₀ else z₁
    ‖Complex.log (dysonConjugateIf e ((straightDysonContourArc z₀ z₁).path q)-dysonConjugateIf f zEnd)‖ ≤
      |Real.log x|+|Real.log r|+Real.log 5+|Real.log v|+Real.log 3+Real.pi := by
  intro x zEnd
  let z := (straightDysonContourArc z₀ z₁).path q
  have hx : 0 < x := by cases left <;> simp [x] <;> linarith only [hq.1,hq.2]
  have hD : 0 < ‖z₁-z₀‖ := (by positivity : 0 < r/5).trans_le hLo
  have hDist : ‖z-zEnd‖=x*‖z₁-z₀‖ := by
    cases left
    · have hEq : z-zEnd=((1-q:ℝ):ℂ)*(z₀-z₁) := by
        change z₀+(q:ℂ)*(z₁-z₀)-z₁=((1-q:ℝ):ℂ)*(z₀-z₁)
        push_cast
        ring
      rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith only [hq.2] : 0 < 1-q),norm_sub_rev]
      rfl
    · have hEq : z-zEnd=(q:ℂ)*(z₁-z₀) := by
        change z₀+(q:ℂ)*(z₁-z₀)-z₀=(q:ℂ)*(z₁-z₀)
        ring
      rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq.1]
      rfl
  have hSame : |Real.log ‖z-zEnd‖| ≤ |Real.log x|+|Real.log r|+Real.log 5 := by
    rw [hDist,Real.log_mul hx.ne' hD.ne']
    exact (abs_add_le _ _).trans (by linarith only [abs_log_distance_comparable_five hr hLo hHi])
  have hz : ‖z-s‖ ≤ 3*r := hPath q ⟨hq.1.le,hq.2.le⟩
  have hEnd : ‖zEnd-s‖ ≤ 3*r := by
    cases left
    · simpa only [zEnd,Bool.false_eq_true,ite_false,straightDysonContourArc_end] using hPath 1 ⟨by norm_num,le_rfl⟩
    · simpa only [zEnd,Bool.true_eq,ite_true,straightDysonContourArc_start] using hPath 0 ⟨le_rfl,by norm_num⟩
  have hImZ := (Complex.abs_im_le_norm (z-s)).trans hz
  have hImE := (Complex.abs_im_le_norm (zEnd-s)).trans hEnd
  simp only [Complex.sub_im,hsv] at hImZ hImE
  have hCrossLo : v ≤ ‖z-conj zEnd‖ := by
    have h := Complex.im_le_norm (z-conj zEnd)
    simp only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add] at h
    linarith only [h,(abs_le.mp hImZ).1,(abs_le.mp hImE).1,hSmall]
  have hMid : ‖s-conj s‖=2*v := by
    have hEq : s-conj s=((2*v:ℝ):ℂ)*I := by
      apply Complex.ext
      · simp
      · simp [Complex.sub_im,hsv]
        ring
    rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one,abs_of_pos (by positivity : 0 < 2*v)]
  have hCrossHi : ‖z-conj zEnd‖ ≤ 3*v := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub z s (conj zEnd)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub s (conj s) (conj zEnd)
    rw [hMid,←map_sub,Complex.norm_conj,norm_sub_rev s zEnd] at h₂
    linarith only [h₁,h₂,hz,hEnd,hSmall]
  have hCross := abs_log_norm_le_height_distance_budget hv hCrossLo hCrossHi
  let B := |Real.log x|+|Real.log r|+Real.log 5+|Real.log v|+Real.log 3
  have h5 : 0 ≤ Real.log (5:ℝ) := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hSameB : |Real.log ‖z-zEnd‖| ≤ B := by dsimp only [B];linarith only [hSame,abs_nonneg (Real.log v),h3]
  have hCrossB : |Real.log ‖z-conj zEnd‖| ≤ B := by
    dsimp only [B]
    linarith only [hCross,abs_nonneg (Real.log x),abs_nonneg (Real.log r),h5]
  have hBound := abs_log_norm_signed_sub_le hSameB hCrossB le_rfl e f
  have hLog := norm_complex_log_le_abs_real_log_norm_add_pi (dysonConjugateIf e z-dysonConjugateIf f zEnd)
  dsimp only [B] at hBound
  linarith only [hBound,hLog]

theorem straight_core_endpoint_log_kernel_integrable_norm_le
    {z₀ z₁ s : ℂ} {r v M : ℝ} (hr : 0 < r) (hv : 0 < v) (hsv : s.im=v)
    (hSmall : 6*r ≤ v)
    (hPath : ∀ q ∈ Icc (0:ℝ) 1,‖(straightDysonContourArc z₀ z₁).path q-s‖ ≤ 3*r)
    (hLo : r/5 ≤ ‖z₁-z₀‖) (hHi : ‖z₁-z₀‖ ≤ 5*r)
    (H : ℂ → ℂ) (hHM : Measurable H) (hM : 0 ≤ M)
    (hHB : ∀ q ∈ Icc (0:ℝ) 1,∀ e : Bool,
      ‖H (dysonConjugateIf e ((straightDysonContourArc z₀ z₁).path q))‖ ≤ M)
    (left e f : Bool) :
    let K := straightDysonContourArc z₀ z₁
    let zEnd := if left then z₀ else z₁
    let J := fun q => dysonConjugateIf e (K.velocity q)*H (dysonConjugateIf e (K.path q))*
      Complex.log (dysonConjugateIf e (K.path q)-dysonConjugateIf f zEnd)
    IntervalIntegrable J volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖J q‖) ≤ M*‖z₁-z₀‖*(1+|Real.log r|+Real.log 5+|Real.log v|+Real.log 3+Real.pi) := by
  intro K zEnd J
  let L := fun q : ℝ => |Real.log (if left then q else 1-q)|
  let B := |Real.log r|+Real.log 5+|Real.log v|+Real.log 3+Real.pi
  have hLI : IntervalIntegrable L volume 0 1 := by
    cases left
    · have h := ((intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).abs.comp_sub_left 1).symm
      simpa [L] using h
    · exact (intervalIntegral.intervalIntegrable_log').abs
  have hLB : (∫ q in (0:ℝ)..1,L q) ≤ 1 := by
    have hBase := integral_abs_log_zero_to_le (by norm_num : (0:ℝ)<1)
    simp only [Real.log_one,abs_zero,zero_add,one_mul] at hBase
    cases left
    · have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (fun q => |Real.log q|) 1
      simp only [sub_self,sub_zero] at h
      simpa [L] using h.trans_le hBase
    · exact hBase
  have hJM : Measurable J := by
    have hP : Measurable (fun q => dysonConjugateIf e (K.path q)) :=
      (continuous_dysonConjugateIf e).measurable.comp (by dsimp only [K,straightDysonContourArc];fun_prop)
    have hV : Measurable (fun q => dysonConjugateIf e (K.velocity q)) := by
      change Measurable (fun _ : ℝ => dysonConjugateIf e (z₁-z₀))
      exact measurable_const
    exact (hV.mul (hHM.comp hP)).mul (Complex.measurable_log.comp (hP.sub measurable_const))
  have hPoint (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : ‖J q‖ ≤ (M*‖z₁-z₀‖)*(L q+B) := by
    have hVel : ‖dysonConjugateIf e (K.velocity q)‖=‖z₁-z₀‖ := by
      cases e
      · rfl
      · change ‖conj (z₁-z₀)‖=‖z₁-z₀‖
        exact Complex.norm_conj _
    have hLog := straight_core_endpoint_complex_log_bound hr hv hsv hSmall hPath hLo hHi hq left e f
    change ‖Complex.log (dysonConjugateIf e (K.path q)-dysonConjugateIf f zEnd)‖ ≤ L q+|Real.log r|+Real.log 5+|Real.log v|+Real.log 3+Real.pi at hLog
    have hLog' : ‖Complex.log (dysonConjugateIf e (K.path q)-dysonConjugateIf f zEnd)‖ ≤ L q+B := by dsimp only [B];linarith only [hLog]
    dsimp only [J]
    rw [norm_mul,norm_mul,hVel]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hHB q ⟨hq.1.le,hq.2.le⟩ e) (norm_nonneg _))
      hLog' (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM)).trans_eq (by ring)
  have hEnv : IntervalIntegrable (fun q => (M*‖z₁-z₀‖)*(L q+B)) volume 0 1 := (hLI.add intervalIntegrable_const).const_mul _
  have hJI : IntervalIntegrable J volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ)≤1) enorm_ne_top).mpr
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ)≤1) enorm_ne_top).mp hEnv
    apply hI.mono' hJM.aestronglyMeasurable.restrict
    have hInside : ∀ᵐ q : ℝ ∂volume.restrict (Icc (0:ℝ) 1),q ∈ Ioo (0:ℝ) 1 := by
      rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hInside] with q hq
    exact hPoint q hq
  refine ⟨hJI,?_⟩
  calc
    _ ≤ ∫ q in (0:ℝ)..1,(M*‖z₁-z₀‖)*(L q+B) :=
      intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hJI.norm hEnv hPoint
    _ = (M*‖z₁-z₀‖)*((∫ q in (0:ℝ)..1,L q)+B) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hLI intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp only [sub_zero,one_smul]
    _ ≤ (M*‖z₁-z₀‖)*(1+B) := mul_le_mul_of_nonneg_left (add_le_add_left hLB _) (mul_nonneg hM (norm_nonneg _))
    _ = _ := by dsimp only [B];ring

end
end AggarwalHuang
