import AggarwalHuang.StieltjesBoundaryVelocityEnergy
import AggarwalHuang.NonnegativeDerivativeLipschitz

/-!
# Quantitative regularity of the actual boundary height

The height cubed is globally Lipschitz, including at band edges and gaps.
Only positivity of the height is needed to differentiate: the derivative
bound extends across its zero set by continuity.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem stieltjesBoundaryObservation_im_nonneg
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    0 ≤ (stieltjesBoundaryObservationPath μ hμ hτ r).im := by
  simp only [stieltjesBoundaryObservationPath,stieltjesSubordination,Complex.ofReal_im,
    lt_self_iff_false,if_false,stieltjesBoundaryPoint,stieltjesSpectralPoint_im]
  exact stieltjesVerticalRoot_nonneg μ τ⁻¹ _

theorem stieltjesBoundaryObservation_velocity_norm_mul_height_sq_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {q : ℝ} (hq : 0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    2*(stieltjesBoundaryObservationPath μ hμ hτ q).im^2*
      ‖stieltjesBoundaryObservationVelocity μ hμ hτ q‖ ≤ τ*μ.real univ := by
  let w := stieltjesBoundaryObservationPath μ hμ hτ q
  let d := stieltjesBoundaryObservationVelocity μ hμ hτ q
  have hEnergy := stieltjesBoundaryObservation_velocity_height_energy_le μ hμ hτ hq
  have hNorm : 0 < ‖d‖ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    ((half_le_re_stieltjesBoundaryObservationVelocity μ hμ hτ hq).trans (Complex.re_le_norm d))
  have hMass : 0 ≤ τ*μ.real univ := mul_nonneg hτ.le measureReal_nonneg
  have hR := mul_le_mul_of_nonneg_left (Complex.re_le_norm d) hMass
  have h : (2*w.im^2*‖d‖)*‖d‖ ≤ (τ*μ.real univ)*‖d‖ := by
    change 2*w.im^2*‖d‖^2 ≤ τ*μ.real univ*d.re at hEnergy
    nlinarith only [hEnergy,hR]
  exact (mul_le_mul_iff_left₀ hNorm).mp h

theorem stieltjesBoundaryObservation_velocity_norm_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {q : ℝ} (hq : 0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    ‖stieltjesBoundaryObservationVelocity μ hμ hτ q‖ ≤
      τ*μ.real univ/(2*(stieltjesBoundaryObservationPath μ hμ hτ q).im^2) := by
  apply (le_div_iff₀ (by positivity)).mpr
  simpa only [mul_comm] using stieltjesBoundaryObservation_velocity_norm_mul_height_sq_le μ hμ hτ hq

theorem hasDerivAt_stieltjesBoundaryHeightCube
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {q : ℝ} (hq : 0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    HasDerivAt (fun r => (stieltjesBoundaryObservationPath μ hμ hτ r).im^3)
      (3*(stieltjesBoundaryObservationPath μ hμ hτ q).im^2*
        (stieltjesBoundaryObservationVelocity μ hμ hτ q).im) q := by
  simpa only [Nat.cast_ofNat,Nat.add_one_sub_one] using
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt q
      (hasDerivAt_stieltjesBoundaryObservationPath μ hμ hτ hq)).pow 3

theorem abs_stieltjesBoundaryHeightCube_derivative_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {q : ℝ} (hq : 0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    |3*(stieltjesBoundaryObservationPath μ hμ hτ q).im^2*
      (stieltjesBoundaryObservationVelocity μ hμ hτ q).im| ≤ (3/2:ℝ)*τ*μ.real univ := by
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_pow,sq_abs]
  have hIm := mul_le_mul_of_nonneg_left
    (Complex.abs_im_le_norm (stieltjesBoundaryObservationVelocity μ hμ hτ q))
    (by positivity : 0 ≤ 3*(stieltjesBoundaryObservationPath μ hμ hτ q).im^2)
  have h := stieltjesBoundaryObservation_velocity_norm_mul_height_sq_le μ hμ hτ hq
  nlinarith only [hIm,h]

theorem abs_stieltjesBoundaryHeightCube_sub_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (a b : ℝ) :
    |(stieltjesBoundaryObservationPath μ hμ hτ b).im^3-
      (stieltjesBoundaryObservationPath μ hμ hτ a).im^3| ≤
      (3/2:ℝ)*τ*μ.real univ*|b-a| := by
  let W := stieltjesBoundaryObservationPath μ hμ hτ
  have hNonneg (r : ℝ) : 0 ≤ (W r).im := stieltjesBoundaryObservation_im_nonneg μ hμ hτ r
  have hPos {r : ℝ} (hr : 0 < (W r).im^3) : 0 < (W r).im := by
    by_contra! hBad
    have hZero : (W r).im=0 := le_antisymm hBad (hNonneg r)
    rw [hZero,zero_pow (by decide)] at hr
    exact (lt_irrefl 0) hr
  exact abs_sub_le_mul_abs_sub_of_nonneg_derivative_on_pos
    (by positivity)
    (((Complex.continuous_im.comp (continuous_stieltjesBoundaryObservationPath μ hμ hτ)).pow 3))
    (fun r => pow_nonneg (hNonneg r) 3)
    (fun r hr => hasDerivAt_stieltjesBoundaryHeightCube μ hμ hτ (hPos hr))
    (fun r hr => abs_stieltjesBoundaryHeightCube_derivative_le μ hμ hτ (hPos hr)) a b

theorem norm_stieltjesBoundaryObservation_sub_le_of_height_lower
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {a b h : ℝ} (hh : 0 < h)
    (hHeight : ∀ q ∈ uIcc a b,h ≤ (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    ‖stieltjesBoundaryObservationPath μ hμ hτ b-stieltjesBoundaryObservationPath μ hμ hτ a‖ ≤
      (τ*μ.real univ/(2*h^2))*|b-a| := by
  let W := stieltjesBoundaryObservationPath μ hμ hτ
  let d := stieltjesBoundaryObservationVelocity μ hμ hτ
  have hD (q : ℝ) (hq : q ∈ uIcc a b) : HasDerivAt W (d q) q :=
    hasDerivAt_stieltjesBoundaryObservationPath μ hμ hτ (hh.trans_le (hHeight q hq))
  have hBound (q : ℝ) (hq : q ∈ uIcc a b) : ‖d q‖ ≤ τ*μ.real univ/(2*h^2) := by
    have hE := stieltjesBoundaryObservation_velocity_norm_mul_height_sq_le μ hμ hτ
      (hh.trans_le (hHeight q hq))
    apply (le_div_iff₀ (by positivity)).mpr
    have hSq : h^2 ≤ (W q).im^2 := by
      exact (sq_le_sq₀ hh.le (hh.trans_le (hHeight q hq)).le).mpr (hHeight q hq)
    have hMul := mul_le_mul_of_nonneg_right hSq (by positivity : 0 ≤ 2*‖d q‖)
    change 2*(W q).im^2*‖d q‖ ≤ τ*μ.real univ at hE
    nlinarith only [hMul,hE]
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (hD q hq).hasDerivWithinAt) hBound (left_mem_uIcc : a ∈ uIcc a b) right_mem_uIcc
  simpa only [Real.norm_eq_abs] using h

end
end AggarwalHuang
