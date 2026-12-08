import AggarwalHuang.DysonSeparatedAscentPhaseGap
import AggarwalHuang.DysonMorseRayPhaseJacobian

/-! # Complex local Morse disks omit the far ascent inverse-phase disk -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem norm_dysonMorse_phase_sub_le_cutoff_sixtyfour {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v P r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    {p d : ℂ} (hArg : p*d ∈ G.target) (hp : ‖p‖ ≤ r/8)
    (hScale : ‖dysonSaddleHessian x u v*d^2/2‖*r^2=(P^2)⁻¹) :
    ‖finiteDysonPhase t (dysonGraphEdge t x u v) x (G.symm (p*d))-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖ ≤ (P^2)⁻¹/64 := by
  have hPhase := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hArg
  change finiteDysonPhase t (dysonGraphEdge t x u v) x (G.symm (p*d))-
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)=_ at hPhase
  have hNorm : ‖finiteDysonPhase t (dysonGraphEdge t x u v) x (G.symm (p*d))-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖=
      ‖dysonSaddleHessian x u v*d^2/2‖*‖p‖^2 := by
    rw [hPhase]
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    ring
  have hSq := pow_le_pow_left₀ (norm_nonneg p) hp 2
  have hMul := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u v*d^2/2))
  rw [hNorm]
  nlinarith only [hMul,hScale]

theorem dyson_far_ascent_inverse_disk_re_phase_gap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hFar : (P^2)⁻¹ ≤ q) {w z ν : ℂ}
    (hν : ‖ν‖ ≤ q/2)
    (hLocal : ‖finiteDysonPhase t a x w-dysonCriticalPhase x ht a‖ ≤ (P^2)⁻¹/64)
    (hFarPhase : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(q:ℂ)+ν) :
    q/4 ≤ (finiteDysonPhase t a x z-finiteDysonPhase t a x w).re := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε := inverse_square_phase_cutoff_mem hP1
  have hq : 0 < q := hε.1.trans_le hFar
  let B := dysonMixedSourceRadius x ht a b A
  have hB := dysonMixedSourceRadius_bounds x ht (a:=a) (b:=b) hA
  have hRadius := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP1 hN hT hInv hA hAP hX ha hb
  have hP3 : P^3 ≤ P^6 := pow_le_pow_right₀ hP1 (by norm_num)
  have hBCap : B ≤ 768*P^6 := by nlinarith only [hRadius,hP3,pow_nonneg hP0.le 6]
  have hSmall : |a-b| * P*(3+2*B) ≤ (P^2)⁻¹/4000 := by
    have h := polynomial_mixed_phase_smallness_thousandth hP hB.1 hBCap hShift
    linarith only [h]
  have hShiftOne : |a-b| ≤ 1 := hShift.trans (inv_le_one_of_one_le₀ (by
    have h := one_le_pow₀ hP1 (n:=10)
    nlinarith only [h]))
  have hδNonneg : 0 ≤ |a-b| * P := mul_nonneg (abs_nonneg _) hP0.le
  have hδP : |a-b| * P ≤ 1/100 := by
    have hProd := mul_le_mul_of_nonneg_left hB.1 hδNonneg
    nlinarith only [hSmall,hProd,hε.2]
  have hPhaseNorm : ‖finiteDysonPhase t b x z‖ ≤ ‖dysonCriticalPhase x ht b‖+2*q := by
    rw [hFarPhase]
    have h := norm_add_le (dysonCriticalPhase x ht b+(q:ℂ)) ν
    have h' := norm_add_le (dysonCriticalPhase x ht b) (q:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] at h'
    linarith only [h,h',hν,hq]
  have hSublevel := norm_finiteDysonPhase_sublevel_le_polynomial ht hA (by positivity :
    0 ≤ ‖dysonCriticalPhase x ht b‖+2*q) x hX hPhaseNorm
  have hz₀ : ‖z‖ ≤ dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b)+2*q := by
    unfold dysonPhasePairRadiusBase
    nlinarith only [hSublevel,abs_nonneg b]
  have hBb : dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b) ≤ B := le_max_right _ _
  have hz : ‖z‖ ≤ B+2*q := hz₀.trans (add_le_add_right hBb _)
  have hError := dyson_mixed_observation_phase_error_le x ht hP1 hN hInv hShiftOne hB.2.1 hB.2.2 hz
  have hErr : ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖+
      ‖finiteDysonPhase t a x z-finiteDysonPhase t b x z‖ ≤ (P^2)⁻¹/4000+q/50 := by
    have hMul := mul_le_mul_of_nonneg_right hδP (by positivity : 0 ≤ 2*q)
    nlinarith only [hError,hSmall,hMul]
  have hCrit := Complex.re_le_norm (dysonCriticalPhase x ht a-dysonCriticalPhase x ht b)
  have hObs := (abs_le.mp (Complex.abs_re_le_norm
    (finiteDysonPhase t a x z-finiteDysonPhase t b x z))).1
  have hLoc := (Complex.re_le_norm (finiteDysonPhase t a x w-dysonCriticalPhase x ht a)).trans hLocal
  have hNu := (abs_le.mp (Complex.abs_re_le_norm ν)).1
  have hR := congrArg Complex.re hFarPhase
  simp only [Complex.add_re,Complex.ofReal_re] at hR
  simp only [Complex.sub_re] at hCrit hObs hLoc ⊢
  have hLower : q/2-(P^2)⁻¹/64-((P^2)⁻¹/4000+q/50) ≤
      (finiteDysonPhase t a x z).re-(finiteDysonPhase t a x w).re := by
    linarith only [hR,hCrit,hObs,hLoc,hNu,hν,hErr]
  linarith only [hLower,hFar,hq]

end
end AggarwalHuang
