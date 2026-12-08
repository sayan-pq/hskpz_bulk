import AggarwalHuang.DysonSaddleMorseCoordinate
import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.DysonRadialCoreEndpointDistance
import AggarwalHuang.ConjugatedFourPoleDomination

/-! # A phase beyond one hundred cutoffs lies outside the physical small core -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_dyson_small_radial_ascent_sub_saddle_le_twice_abs {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    {p : ℝ} (hSmall : ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹) :
    ‖S p-stieltjesSpectralPoint u v‖ ≤ 2*|p| := by
  obtain ⟨hCoord,hNear⟩ := norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv hMass k hBand
    hP S hUpper hPhase hSmall
  have hs : stieltjesSpectralPoint u v ∈ ball (stieltjesSpectralPoint u v) (v/400) :=
    mem_ball_self (by positivity)
  have hz : S p ∈ ball (stieltjesSpectralPoint u v) (v/400) := by
    rw [mem_ball,dist_eq_norm]
    linarith only [hNear,hv]
  have h := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hz).2
  have hZero : dysonSaddleMorseCoordinate x t u v (stieltjesSpectralPoint u v)=0 :=
    (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  rw [hZero,sub_zero,hCoord] at h
  exact h

theorem dyson_far_phase_distance_from_saddle
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v r ε : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hr : 0 < r) (hSmall : 4*r ≤ v/400)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=ε)
    {z : ℂ}
    (hFar : 100*ε ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x z-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖) :
    4*r ≤ ‖z-stieltjesSpectralPoint u v‖ := by
  let s := stieltjesSpectralPoint u v
  let C := dysonSaddleMorseCoordinate x t u v
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hε : 0 < ε := by rw [←hScale];positivity
  by_contra hBad
  have hDist : ‖z-s‖ < 4*r := lt_of_not_ge hBad
  have hz : z ∈ ball s (v/400) := by rw [mem_ball,dist_eq_norm];exact hDist.trans_le hSmall
  have hs : s ∈ ball s (v/400) := mem_ball_self (by positivity)
  have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hC := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hz).1
  change ‖C z-C s‖ ≤ (9/8:ℝ)*‖z-s‖ at hC
  rw [hZero,sub_zero] at hC
  have hC' : ‖C z‖ ≤ (9/2:ℝ)*r := by linarith only [hC,hDist]
  have hzBig : z ∈ ball s (v/100) := by
    rw [mem_ball,dist_eq_norm]
    linarith only [hDist,hSmall,hv]
  have hPhase := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 z hzBig
  have hNorm : ‖finiteDysonPhase t (dysonGraphEdge t x u v) x z-
      finiteDysonPhase t (dysonGraphEdge t x u v) x s‖=
      ‖dysonSaddleHessian x u v‖*‖C z‖^2/2 := by
    change finiteDysonPhase t (dysonGraphEdge t x u v) x z-
      finiteDysonPhase t (dysonGraphEdge t x u v) x s =
      dysonSaddleHessian x u v*C z^2/2 at hPhase
    rw [hPhase]
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  have hSq := pow_le_pow_left₀ (norm_nonneg (C z)) hC' 2
  have hMul := mul_le_mul_of_nonneg_left hSq hκ.le
  rw [hNorm] at hFar
  nlinarith only [hFar,hMul,hScale,hε]

theorem dyson_far_phase_distance_from_small_radial_core {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    {p : ℝ} (hp : |p| ≤ dysonResidueRadialCutoff x u v P/30)
    {w : ℂ} (hw : 0 ≤ w.im)
    (hFar : 100*(P^2)⁻¹ ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖)
    (e f : Bool) :
    3*dysonResidueRadialCutoff x u v P ≤ ‖dysonConjugateIf e w-dysonConjugateIf f (S p)‖ := by
  let r := dysonResidueRadialCutoff x u v P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hBudget := phase_radius_budget_of_conditioning hP hκ hv hr.le hScale
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
      (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2)))
  have hSmall : ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹ := by
    have hAbs : |p| ≤ r := by linarith only [hp,hr]
    have hSq := pow_le_pow_left₀ (abs_nonneg p) hAbs 2
    rw [sq_abs] at hSq
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ.le) (by norm_num)
  have hCore := norm_dyson_small_radial_ascent_sub_saddle_le_twice_abs x ht hv hMass k hBand
    hP S hUpper hPhase hSmall
  have hOuter := dyson_far_phase_distance_from_saddle x ht hv hMass hr
    (by linarith only [hBudget.1,hv] : 4*r ≤ v/400) hScale hFar
  have hTri := norm_sub_le_norm_sub_add_norm_sub w (S p) (stieltjesSpectralPoint u v)
  have hSep : 3*r ≤ ‖w-S p‖ := by linarith only [hTri,hCore,hOuter,hp,hr]
  exact hSep.trans (norm_sub_le_norm_conjugateIf_sub hw (hUpper p).le e f)

theorem inv_three_poles_le_far_pair_of_core_separation
    {w z c : ℂ} {r : ℝ} (hr : 0 < r)
    (hWC : r ≤ ‖w-c‖) (hZC : r ≤ ‖z-c‖) :
    (‖w-c‖*‖w-z‖*‖z-c‖)⁻¹ ≤ (2/r)*(‖w-z‖^2)⁻¹ := by
  by_cases hEq : w=z
  · subst z
    simp
  have hW : 0 < ‖w-c‖ := hr.trans_le hWC
  have hZ : 0 < ‖z-c‖ := hr.trans_le hZC
  have hD : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
  have hTri := norm_sub_le_norm_sub_add_norm_sub w c z
  rw [norm_sub_rev c z] at hTri
  have h₁ := mul_le_mul_of_nonneg_right hWC hZ.le
  have h₂ := mul_le_mul_of_nonneg_right hZC hW.le
  have hBound : r*‖w-z‖ ≤ 2*‖w-c‖*‖z-c‖ := by nlinarith only [mul_le_mul_of_nonneg_left hTri hr.le,h₁,h₂]
  rw [show (2/r)*(‖w-z‖^2)⁻¹=2/(r*‖w-z‖^2) by ring]
  rw [←one_div]
  apply (div_le_div_iff₀ (mul_pos (mul_pos hW hD) hZ) (mul_pos hr (sq_pos_of_pos hD))).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hBound hD.le]

end
end AggarwalHuang
