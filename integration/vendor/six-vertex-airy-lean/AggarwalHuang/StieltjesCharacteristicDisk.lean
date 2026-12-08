import AggarwalHuang.StieltjesCharacteristicInverse
import AggarwalHuang.ComplexInverseDisk

/-!
# A uniform inverse disk around an interior Stieltjes characteristic
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

private theorem stieltjes_half_im_le {w z : ℂ}
    (hz : z ∈ Metric.ball w (w.im/2)) : w.im/2 ≤ z.im := by
  have hDist := Metric.mem_ball.mp hz
  rw [dist_eq_norm] at hDist
  have h := (Complex.abs_im_le_norm (z-w)).trans_lt hDist
  rw [Complex.sub_im] at h
  linarith only [(abs_lt.mp h).1]

private theorem norm_stieltjesPowerIntegral_three_le_near
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w z : ℂ} (hw : 0 < w.im)
    (hz : z ∈ Metric.ball w (w.im/2)) {τ : ℝ}
    (hEq : (∫ x, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) = τ⁻¹) :
    ‖stieltjesPowerIntegral μ 3 z‖ ≤ 8/(τ*w.im) := by
  have hzIm : 0 < z.im := (half_pos hw).trans_le (stieltjes_half_im_le hz)
  have hNorm (x : ℝ) : w.im ≤ ‖(x:ℂ)-w‖ := by
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw] using
      Complex.abs_im_le_norm ((x:ℂ)-w)
  have hSquare (x : ℝ) : (‖(x:ℂ)-w‖⁻¹)^2 = (stieltjesQuadraticDenominator w x)⁻¹ := by
    rw [inv_pow,Complex.sq_norm,normSq_sub_real_eq_stieltjesQuadraticDenominator]
  have hBound (x : ℝ) :
      ‖stieltjesPowerIntegrand 3 z x‖ ≤ (8*w.im⁻¹)*(stieltjesQuadraticDenominator w x)⁻¹ := by
    have hPos := hw.trans_le (hNorm x)
    have hPos' : 0 < ‖(x:ℂ)-z‖ := by
      have h := Complex.abs_im_le_norm ((x:ℂ)-z)
      rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hzIm] at h
      exact hzIm.trans_le h
    have hT := norm_sub_norm_le ((x:ℂ)-w) ((x:ℂ)-z)
    have hC : (x:ℂ)-w-((x:ℂ)-z)=z-w := by ring
    rw [hC] at hT
    have hZ := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at hZ
    have hHalf : ‖(x:ℂ)-w‖/2 ≤ ‖(x:ℂ)-z‖ := by linarith only [hT,hZ,hNorm x]
    have hInv := (inv_le_inv₀ hPos' (half_pos hPos)).mpr hHalf
    rw [div_eq_mul_inv, mul_inv_rev,inv_inv] at hInv
    unfold stieltjesPowerIntegrand
    rw [norm_pow,norm_inv]
    calc
      _ ≤ (2*‖(x:ℂ)-w‖⁻¹)^3 := pow_le_pow_left₀ (inv_nonneg.mpr hPos'.le) hInv 3
      _ = (8*‖(x:ℂ)-w‖⁻¹)*(stieltjesQuadraticDenominator w x)⁻¹ := by
        rw [← hSquare x]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hPos hw).mpr (hNorm x)) (by norm_num))
        (by rw [← hSquare x]; positivity)
  have hA : Integrable (fun x => (8*w.im⁻¹)*(stieltjesQuadraticDenominator w x)⁻¹) μ := by
    have hInt := (integrable_stieltjesPowerIntegrand μ 2 hw).norm
    have h (x : ℝ) : ‖stieltjesPowerIntegrand 2 w x‖ = (stieltjesQuadraticDenominator w x)⁻¹ := by
      rw [stieltjesPowerIntegrand,norm_pow,norm_inv,hSquare]
    simp_rw [h] at hInt
    exact hInt.const_mul _
  refine ((norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_stieltjesPowerIntegrand μ 3 hzIm).norm hA hBound)).trans_eq ?_
  rw [integral_const_mul,hEq,div_eq_mul_inv,mul_inv_rev]
  ring

theorem norm_stieltjes_characteristicDeriv_sub_le_near
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w z : ℂ} (hw : 0 < w.im)
    (hz : z ∈ Metric.ball w (w.im/2)) {τ : ℝ} (hτ : 0 < τ)
    (hIm : (stieltjesCharacteristic μ τ w).im = 0) :
    ‖(1-(τ:ℂ)*stieltjesInverseSquareIntegral μ z) -
      (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w)‖ ≤ (16/w.im)*‖z-w‖ := by
  let f (u : ℂ) := 1-(τ:ℂ)*stieltjesPowerIntegral μ 2 u
  let f' (u : ℂ) := -(τ:ℂ)*2*stieltjesPowerIntegral μ 3 u
  have hEq := stieltjes_integral_inv_denominator_eq_of_real_characteristic μ hw hτ hIm
  have hDeriv (u : ℂ) (hu : u ∈ Metric.ball w (w.im/2)) : HasDerivAt f (f' u) u := by
    have hU : 0 < u.im := (half_pos hw).trans_le (stieltjes_half_im_le hu)
    have h := ((hasDerivAt_stieltjesPowerIntegral μ 1 hU).const_mul (τ:ℂ)).const_sub 1
    convert h using 1
    simp only [f',Nat.one_add]
    ring
  have hBound (u : ℂ) (hu : u ∈ Metric.ball w (w.im/2)) : ‖f' u‖ ≤ 16/w.im := by
    simp only [f',norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hτ.le,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (norm_stieltjesPowerIntegral_three_le_near μ hw hu hEq)
      (by positivity)).trans_eq ?_
    field_simp [hw.ne',hτ.ne']
    norm_num
  have h := (convex_ball w (w.im/2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f) (f' := fun u => ContinuousLinearMap.toSpanSingleton ℂ (f' u))
    (fun u hu => (hDeriv u hu).hasFDerivAt.hasFDerivWithinAt)
    (fun u hu => by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact hBound u hu)
    (Metric.mem_ball_self (half_pos hw)) hz
  exact h

theorem exists_inverse_stieltjesCharacteristic_on_uniform_disk
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} {τ δ α : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) (hδw : δ ≤ w.im) (hα : 0 < α)
    (hReal : (stieltjesCharacteristic μ τ w).im = 0)
    (hStable : α*w.im^2 ≤ ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w‖) :
    let r := min (δ/2) (α*δ^3/32)
    let S := α*δ^2*r/4
    ∃ G : OpenPartialHomeomorph ℂ ℂ,
      (G : ℂ → ℂ) = stieltjesCharacteristic μ τ ∧
      G.source = Metric.ball w r ∧
      Metric.closedBall (stieltjesCharacteristic μ τ w) S ⊆ G.target ∧
      DifferentiableOn ℂ G.symm G.target := by
  intro r S
  let A := 1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w
  have hw : 0 < w.im := hδ.trans_le hδw
  have hr : 0 < r := lt_min (half_pos hδ) (by positivity)
  have hA : A ≠ 0 := norm_pos_iff.mp ((mul_pos hα (pow_pos hw 2)).trans_le hStable)
  have hSub : Metric.ball w r ⊆ Metric.ball w (w.im/2) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (div_le_div_of_nonneg_right hδw (by norm_num)))
  have hB (u : ℂ) (hu : u ∈ Metric.ball w r) :
      ‖(1-(τ:ℂ)*stieltjesInverseSquareIntegral μ u)-A‖ ≤ ‖A‖/2 := by
    have h := norm_stieltjes_characteristicDeriv_sub_le_near μ hw (hSub hu) hτ hReal
    refine h.trans ?_
    have hu' : ‖u-w‖ ≤ r := by simpa only [Metric.mem_ball,dist_eq_norm] using (show dist u w ≤ r from hu.le)
    have hf : 16/w.im*‖u-w‖ ≤ 16/δ*(α*δ^3/32) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hδ hδw)
        (hu'.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
    refine hf.trans ?_
    have he : 16/δ*(α*δ^3/32)=α*δ^2/2 := by field_simp [hδ.ne']; ring
    rw [he]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδw 2) hα.le).trans hStable) (by norm_num)
  obtain ⟨G,hG,hSrc,hTarget,hInv⟩ := exists_holomorphic_inverse_on_disk hr hA
    (F' := fun u => 1-(τ:ℂ)*stieltjesInverseSquareIntegral μ u)
    (fun u hu => hasDerivAt_stieltjesCharacteristic μ τ ((half_pos hw).trans_le (stieltjes_half_im_le (hSub hu)))) hB
  refine ⟨G,hG,hSrc,?_,hInv⟩
  refine (Metric.closedBall_subset_closedBall ?_).trans hTarget
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδw 2) hα.le).trans hStable) hr.le) (by norm_num)

end

end AggarwalHuang
