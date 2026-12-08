import AggarwalHuang.DysonAscentInverseDiskRestriction
import AggarwalHuang.DysonSameAscentPhaseGeometry
import AggarwalHuang.UpperHalfPlaneCauchyDiagonal

/-! # Source-only control of the regularized Cauchy pole on an actual ascent -/

namespace AggarwalHuang

open Complex Set Metric
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_ascent_inverse_radius_log_bound {q P : ℝ} (hP : 1 ≤ P)
    (hq : (P^2)⁻¹ ≤ q) :
    -Real.log (dysonBandPhaseInverseRadius q) ≤ Real.log 4+2*Real.log P := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hεOne : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP)
  have hScale : (P^2)⁻¹/4 ≤ dysonBandPhaseInverseRadius q := by
    apply le_min
    · linarith only [hε,hq]
    · linarith only [hεOne]
  have hLog := Real.log_le_log (by positivity : 0 < (P^2)⁻¹/4) hScale
  rw [Real.log_div hε.ne' (by norm_num),Real.log_inv,Real.log_pow] at hLog
  norm_num at hLog
  linarith only [hLog]

theorem dyson_ascent_self_cauchy_local_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (ha : |dysonGraphEdge t x u v| ≤ P)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ a, 0 < (Z a).im)
    (hPhase : ∀ a, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z a) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(a.val:ℂ))
    (p q : Ioi (0:ℝ)) (hqCut : (P^2)⁻¹ ≤ q.val) (hNe : p.val ≠ q.val)
    (hNear : |p.val-q.val| < dysonBandPhaseInverseRadius q.val/2) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let R := dysonBandPhaseInverseRadius q.val
    ‖(deriv Φ (Z p))⁻¹*((Z p-Z q)⁻¹-(Z p-conj (Z q))⁻¹)-((p.val:ℂ)-(q.val:ℂ))⁻¹‖ ≤
      (4/R)*(2*Real.log 768+14*Real.log P+Real.log 2+Real.log 4+10*(p.val+q.val)) := by
  intro Φ R
  let c := Φ (Z q)
  let w := Φ (Z p)
  have hq := (show 0 < q.val from q.prop)
  have hp := (show 0 < p.val from p.prop)
  have hR : 0 < R := dysonBandPhaseInverseRadius_pos hq
  obtain ⟨F,hFc,hFU,hFD,hInj,hDer,hEq⟩ := exists_dyson_ascent_inverse_disk_restricts_to_branch
    x ht hv hMass k hBand Z hUpper hPhase q
  change F c = Z q at hFc
  have hSub : w-c=((p.val:ℂ)-(q.val:ℂ)) := by
    change Φ (Z p)-Φ (Z q)=_
    change ∀ a : Ioi (0:ℝ), Φ (Z a)=Φ (stieltjesSpectralPoint u v)+(a.val:ℂ) at hPhase
    rw [hPhase,hPhase]
    ring
  have hNorm : ‖w-c‖ = |p.val-q.val| := by
    rw [hSub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hw : w ∈ ball c (R/2) := by rw [mem_ball,dist_eq_norm,hNorm]; exact hNear
  have hwFull := ball_subset_ball (show R/2 ≤ R by linarith only [hR]) hw
  have hwNe : w ≠ c := by
    intro h
    exact (abs_pos.mpr (sub_ne_zero.mpr hNe)).ne' (by rw [←hNorm,h,sub_self,norm_zero])
  have hFp : F w = Z p := hEq p (hNear.trans_le (by linarith only [hR]))
  have hDF : deriv F c ≠ 0 := by
    rw [hDer c (mem_ball_self hR),hFc]
    apply inv_ne_zero
    apply deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass (hUpper q)
    intro h
    have he := hPhase q
    rw [h] at he
    exact hq.ne' (Complex.ofReal_eq_zero.mp (add_left_cancel (by simpa only [add_zero] using he.symm)))
  obtain ⟨L,M,hL,hM,hGap,hDist,hLog⟩ := dyson_same_ascent_phase_geometry x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX ha hp hq (hUpper p) (hUpper q) (hPhase p) (hPhase q)
  have hGap' : ‖w-c‖ ≤ L*‖F w-F c‖ := by rwa [hNorm,hFp,hFc]
  have hDist' : ‖F w-conj (F c)‖ ≤ M := by rwa [hFp,hFc]
  have hBound := norm_upperHalfPlane_cauchy_regular_part_le (f := F) (c := c) (w := w)
    hR hL hM hFD hFU hInj hDF hw hwNe hGap' hDist'
  rw [hDer w hwFull,hFp,hFc,hSub] at hBound
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.log_div (by positivity) hR.ne',Real.log_mul (by positivity : (2:ℝ)*L ≠ 0) hM.ne',
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hL.ne']
  have hRadius := dyson_ascent_inverse_radius_log_bound hP hqCut
  change -Real.log R ≤ _ at hRadius
  linarith only [hLog,hRadius]

end

end AggarwalHuang
