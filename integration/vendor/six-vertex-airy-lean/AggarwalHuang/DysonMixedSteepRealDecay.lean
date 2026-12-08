import AggarwalHuang.DysonMixedSteepPhaseGapStrong
import AggarwalHuang.DysonTwoSaddleGaussianFactor

/-! # Real phase decay for both original observations on a mixed steep pair -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1600000

theorem mixed_phase_descent_ascent_re_le_of_error_bound {n : ℕ}
    (x : Fin n → ℝ) (t a b q r : ℝ) {ca cb w z : ℂ}
    (hW : finiteDysonPhase t a x w=ca-(q:ℂ))
    (hZ : finiteDysonPhase t b x z=cb+(r:ℂ))
    (hErrorW : ‖ca-cb‖+‖finiteDysonPhase t a x w-finiteDysonPhase t b x w‖ ≤ (q+r)/2)
    (hErrorZ : ‖ca-cb‖+‖finiteDysonPhase t a x z-finiteDysonPhase t b x z‖ ≤ (q+r)/2) :
    (finiteDysonPhase t a x w-finiteDysonPhase t a x z).re ≤ -(q+r)/2 ∧
      (finiteDysonPhase t b x w-finiteDysonPhase t b x z).re ≤ -(q+r)/2 := by
  have hCa : (ca-cb).re ≤ ‖ca-cb‖ := Complex.re_le_norm _
  have hEW : -(finiteDysonPhase t a x w-finiteDysonPhase t b x w).re ≤
      ‖finiteDysonPhase t a x w-finiteDysonPhase t b x w‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hEZ : -(finiteDysonPhase t a x z-finiteDysonPhase t b x z).re ≤
      ‖finiteDysonPhase t a x z-finiteDysonPhase t b x z‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hA : (finiteDysonPhase t a x w-finiteDysonPhase t a x z).re=
      -(q+r)+(ca-cb).re-(finiteDysonPhase t a x z-finiteDysonPhase t b x z).re := by
    rw [hW,hZ]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    ring
  have hB : (finiteDysonPhase t b x w-finiteDysonPhase t b x z).re=
      -(q+r)+(ca-cb).re-(finiteDysonPhase t a x w-finiteDysonPhase t b x w).re := by
    rw [hW,hZ]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    ring
  constructor
  · linarith only [hA,hCa,hEZ,hErrorZ]
  · linarith only [hB,hCa,hEW,hErrorW]

theorem dyson_mixed_steep_commonCap_descent_ascent_real_decay {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b A P q r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hCut : (P^2)⁻¹ ≤ q+r) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(q:ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(r:ℂ)) :
    (finiteDysonPhase t a x w-finiteDysonPhase t a x z).re ≤ -(q+r)/2 ∧
      (finiteDysonPhase t b x w-finiteDysonPhase t b x z).re ≤ -(q+r)/2 := by
  let B := dysonMixedSourceRadius x ht a b A
  have hB := dysonMixedSourceRadius_bounds x ht (a:=a) (b:=b) hA
  have hRadius : B ≤ 256*P^3 := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂
    hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP3 : P^3 ≤ P^6 := by
    have h := le_mul_of_one_le_right (pow_nonneg hP0.le 3) (one_le_pow₀ hP : 1 ≤ P^3)
    convert h using 1
    ring
  have hBCap : B ≤ 768*P^6 := by nlinarith only [hRadius,hP3,pow_nonneg hP0.le 6]
  have hε := inverse_square_phase_cutoff_mem hP
  have hShiftOne : |a-b| ≤ 1 := hShift.trans
    ((inv_le_one₀ (by positivity : 0 < 10000*P^10)).mpr (by
      have hP10 : 1 ≤ P^10 := one_le_pow₀ hP
      linarith only [hP10]))
  have hSmall : |a-b| * P*(3+2*B) ≤ (P^2)⁻¹/4 :=
    polynomial_mixed_phase_smallness hP hB.1 hBCap hShift
  have hδ : 0 ≤ |a-b| * P := mul_nonneg (abs_nonneg _) hP0.le
  have hδBound : |a-b| * P ≤ 1/4 := by nlinarith only [hSmall,hε.2,hB.1,hδ]
  have hWS : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(((-1:ℝ)*q:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hW
  have hZS : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-(((-1:ℝ)*r:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ
  have hNorm := norm_mixed_steep_pair_le_source_radius x ht hA hX hq hr
    (by norm_num : |(-1:ℝ)|=1) hWS hZS
  have hError {p : ℂ} (hp : ‖p‖ ≤ B+(q+r)) :
      ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖+
        ‖finiteDysonPhase t a x p-finiteDysonPhase t b x p‖ ≤ (q+r)/2 := by
    have h := dyson_mixed_observation_phase_error_le x ht hP hN hInv hShiftOne hB.2.1 hB.2.2 hp
    have hLinear := mul_le_mul_of_nonneg_right hδBound (add_nonneg hq hr)
    nlinarith only [h,hSmall,hCut,hLinear]
  exact mixed_phase_descent_ascent_re_le_of_error_bound x t a b q r hW hZ
    (hError hNorm.1) (hError hNorm.2)

end
end AggarwalHuang
