import AggarwalHuang.DysonContourArcs
import AggarwalHuang.ReflectedEndpointComplexLogBound
import AggarwalHuang.SmallShiftFirstPrimitiveBudget

/-! # A finite reflected Cauchy rectangle keeps only its two nonreal endpoints -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def complexCauchySecondPrimitive (z : ℂ) : ℂ := z*(Complex.log z-1)

theorem hasDerivAt_complexCauchySecondPrimitive {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt complexCauchySecondPrimitive (Complex.log z) z := by
  have h := (hasDerivAt_id z).mul ((Complex.hasDerivAt_log hz).sub_const 1)
  convert h using 1
  · rfl
  simp only [id_eq]
  rw [one_mul,mul_inv_cancel₀ (Complex.slitPlane_ne_zero hz)]
  ring

theorem DysonContourArc.double_cauchy_integral_eq_log_corners
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hSlit : ∀ p ∈ Icc a b,∀ q ∈ Icc c d,V.path q-U.path p ∈ Complex.slitPlane) :
    U.integral (fun z => V.integral (fun w => (w-z)⁻¹))=
      complexCauchySecondPrimitive (V.path c-U.path b)-complexCauchySecondPrimitive (V.path d-U.path b)-
        complexCauchySecondPrimitive (V.path c-U.path a)+complexCauchySecondPrimitive (V.path d-U.path a) := by
  let f := fun z => Complex.log (V.path d-z)-Complex.log (V.path c-z)
  let P := fun z => complexCauchySecondPrimitive (V.path c-z)-complexCauchySecondPrimitive (V.path d-z)
  have hEq : U.integral (fun z => V.integral (fun w => (w-z)⁻¹))=U.integral f := by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le hab] at hp
    change U.velocity p*V.integral (fun w => (w-U.path p)⁻¹)=U.velocity p*f (U.path p)
    rw [V.integral_simplePole_of_slit hcd (U.path p) 1 (by norm_num)
      (fun q hq => by simpa only [one_mul] using hSlit p hp q hq)]
    simp only [one_mul]
    rfl
  have hD : ∀ z ∈ U.path '' Icc a b,HasDerivAt P (f z) z := by
    rintro z ⟨p,hp,rfl⟩
    have hC := (hasDerivAt_complexCauchySecondPrimitive (hSlit p hp c ⟨le_rfl,hcd⟩)).comp (U.path p)
      ((hasDerivAt_const (U.path p) (V.path c)).sub (hasDerivAt_id (U.path p)))
    have hD := (hasDerivAt_complexCauchySecondPrimitive (hSlit p hp d ⟨hcd,le_rfl⟩)).comp (U.path p)
      ((hasDerivAt_const (U.path p) (V.path d)).sub (hasDerivAt_id (U.path p)))
    convert hC.sub hD using 1
    · rfl
    simp only [f,Function.comp_def,id_eq]
    ring
  have hC : ContinuousOn f (U.path '' Icc a b) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := hz
    exact (((Complex.hasDerivAt_log (hSlit p hp d ⟨hcd,le_rfl⟩)).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).sub
      ((Complex.hasDerivAt_log (hSlit p hp c ⟨le_rfl,hcd⟩)).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
  rw [hEq,U.integral_eq_sub_of_primitive hab hD hC]
  dsimp only [P]
  ring

def nativeReflectedCauchyRectangle {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d) : ℂ :=
  U.integral (fun z => V.integral (fun w => (w-z)⁻¹))-
    U.integral (fun z => V.conjugate.integral (fun w => (w-z)⁻¹))-
    U.conjugate.integral (fun z => V.integral (fun w => (w-z)⁻¹))+
    U.conjugate.integral (fun z => V.conjugate.integral (fun w => (w-z)⁻¹))

def reflectedCauchyCorner (w z : ℂ) : ℂ :=
  complexCauchySecondPrimitive (w-z)-complexCauchySecondPrimitive (conj w-z)-
    complexCauchySecondPrimitive (w-conj z)+complexCauchySecondPrimitive (conj w-conj z)

theorem DysonContourArc.reflected_cauchy_real_caps_eq_finite_corner
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hRealU : (U.path a).im=0) (hRealV : (V.path d).im=0)
    (hSlit : ∀ e f : Bool,∀ p ∈ Icc a b,∀ q ∈ Icc c d,
      (if f then conj (V.path q) else V.path q)-(if e then conj (U.path p) else U.path p) ∈ Complex.slitPlane) :
    nativeReflectedCauchyRectangle U V=reflectedCauchyCorner (V.path c) (U.path b) := by
  have h00 := U.double_cauchy_integral_eq_log_corners hab hcd V (hSlit false false)
  have h01 := U.double_cauchy_integral_eq_log_corners hab hcd V.conjugate (hSlit false true)
  have h10 := U.conjugate.double_cauchy_integral_eq_log_corners hab hcd V (hSlit true false)
  have h11 := U.conjugate.double_cauchy_integral_eq_log_corners hab hcd V.conjugate (hSlit true true)
  have hUa : conj (U.path a)=U.path a := by apply Complex.ext <;> simp [hRealU]
  have hVd : conj (V.path d)=V.path d := by apply Complex.ext <;> simp [hRealV]
  unfold nativeReflectedCauchyRectangle
  rw [h00,h01,h10,h11]
  simp only [DysonContourArc.conjugate,hUa,hVd]
  unfold reflectedCauchyCorner
  ring

theorem norm_complexCauchySecondPrimitive_le_polynomial_log {P : ℝ} (hP : 2 ≤ P)
    {z : ℂ} (hZ : ‖z‖ ≤ 6*P) :
    ‖complexCauchySecondPrimitive z‖ ≤ 200*P*Real.log P := by
  have hP0 : 0 < P := (by norm_num : (0:ℝ)<2).trans_le hP
  have hLog : (1/2:ℝ) ≤ Real.log P := dyson_log_two_le_log_count hP
  have hLog0 : 0 ≤ Real.log P := (by norm_num : (0:ℝ)≤1/2).trans hLog
  have hπ : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hBasic : ‖complexCauchySecondPrimitive z‖ ≤ ‖z‖*(|Real.log ‖z‖|+Real.pi+1) := by
    rw [complexCauchySecondPrimitive,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    exact (norm_sub_le (Complex.log z) 1).trans (by
      rw [norm_one]
      linarith only [norm_complex_log_le_abs_real_log_norm_add_pi z])
  by_cases hz : z=0
  · simp only [hz,complexCauchySecondPrimitive,zero_mul,norm_zero]
    positivity
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hOne : ‖z‖ ≤ 1
  · have hMul := mul_abs_log_le_one_of_pos_le_one hz0 hOne
    have hPi := mul_le_mul_of_nonneg_right hOne (by positivity : 0 ≤ Real.pi+1)
    have hBound : ‖complexCauchySecondPrimitive z‖ ≤ 6 := by nlinarith only [hBasic,hMul,hPi,hπ]
    have hPL : 1 ≤ P*Real.log P := by nlinarith only [hP,hLog]
    nlinarith only [hBound,hPL]
  · have hNorm1 : 1 ≤ ‖z‖ := (lt_of_not_ge hOne).le
    have hNormLog : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hNorm1
    have hSix : Real.log (6:ℝ) ≤ 3*Real.log P := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<6) (by norm_num : (6:ℝ)≤2^3)
      rw [Real.log_pow] at h
      have hTwo := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h,hTwo]
    have hNormLogUp := Real.log_le_log hz0 hZ
    rw [Real.log_mul (by norm_num) hP0.ne'] at hNormLogUp
    rw [abs_of_nonneg hNormLog] at hBasic
    have hFactor : Real.log ‖z‖+Real.pi+1 ≤ 14*Real.log P := by linarith only [hNormLogUp,hSix,hπ,hLog]
    have hB := mul_le_mul hZ hFactor (by positivity : 0 ≤ Real.log ‖z‖+Real.pi+1) (by positivity : 0 ≤ 6*P)
    nlinarith only [hBasic,hB,mul_nonneg hP0.le hLog0]

theorem norm_reflectedCauchyCorner_le_polynomial_log {P : ℝ} (hP : 2 ≤ P)
    (w z : ℂ) (hw : ‖w‖ ≤ 3*P) (hz : ‖z‖ ≤ 3*P) :
    ‖reflectedCauchyCorner w z‖ ≤ 800*P*Real.log P := by
  have h00 : ‖w-z‖ ≤ 6*P := (norm_sub_le w z).trans (by linarith only [hw,hz])
  have h01 : ‖conj w-z‖ ≤ 6*P := (norm_sub_le (conj w) z).trans (by rw [Complex.norm_conj];linarith only [hw,hz])
  have h10 : ‖w-conj z‖ ≤ 6*P := (norm_sub_le w (conj z)).trans (by rw [Complex.norm_conj];linarith only [hw,hz])
  have h11 : ‖conj w-conj z‖ ≤ 6*P := by simpa only [←map_sub,Complex.norm_conj] using h00
  have hB00 := norm_complexCauchySecondPrimitive_le_polynomial_log hP h00
  have hB01 := norm_complexCauchySecondPrimitive_le_polynomial_log hP h01
  have hB10 := norm_complexCauchySecondPrimitive_le_polynomial_log hP h10
  have hB11 := norm_complexCauchySecondPrimitive_le_polynomial_log hP h11
  unfold reflectedCauchyCorner
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hB00 hB01)) hB10)) hB11).trans
      (by ring_nf;exact le_rfl))

end
end AggarwalHuang
