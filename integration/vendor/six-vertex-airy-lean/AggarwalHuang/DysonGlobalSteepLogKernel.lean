import AggarwalHuang.DysonSaddleLogPolynomialBounds

/-!
# The logarithmic kernels on actual global steep branches
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_global_steep_pair_log_bounds_of_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) (q r : Ioi (0:ℝ)) :
    |Real.log ‖W q-Z r‖| ≤ Real.log 768+6*Real.log P+
        5*(q.val+r.val)+|Real.log (q.val+r.val)| ∧
      |Real.log ‖W q-star (Z r)‖| ≤ Real.log 768+6*Real.log P+5*(q.val+r.val) := by
  obtain ⟨hSame,hCross⟩ := dyson_global_steep_pair_log_bounds x ht hv hMass k hHalf hA hX
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint q r
  obtain ⟨hSameCoefficient,hCrossCoefficient⟩ := dyson_saddle_log_prefactors_le_commonCap x ht hv hMass
    hP hN hT hInvT hA hAP hX hE
  constructor
  · linarith only [hSame,hSameCoefficient]
  · linarith only [hCross,hCrossCoefficient]

theorem continuousOn_steep_pair_log_norm {m : ℕ} (x : Fin (m+1) → ℝ) {t E : ℝ}
    (W Z : C(Ioi (0:ℝ),ℂ)) (s c : ℂ)
    (hWPhase : ∀ q,finiteDysonPhase t E x (W q)=c-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t E x (Z r)=c+(r.val:ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      |Real.log ‖positiveCurveExtension W s p.1-positiveCurveExtension Z s p.2‖|)
      ((Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) := by
  have hWCont : ContinuousOn (fun p : ℝ × ℝ => positiveCurveExtension W s p.1)
      ((Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) :=
    (continuousOn_positiveCurveExtension_Ioi W s).comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hZCont : ContinuousOn (fun p : ℝ × ℝ => positiveCurveExtension Z s p.2)
      ((Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) :=
    (continuousOn_positiveCurveExtension_Ioi Z s).comp continuous_snd.continuousOn (fun p hp => hp.2)
  apply ((hWCont.sub hZCont).norm.log ?_).abs
  intro p hp
  change ‖positiveCurveExtension W s p.1 - positiveCurveExtension Z s p.2‖ ≠ 0
  rw [positiveCurveExtension_of_pos W s hp.1,positiveCurveExtension_of_pos Z s hp.2]
  apply norm_ne_zero_iff.mpr
  apply sub_ne_zero.mpr
  intro hEq
  have h := (hWPhase ⟨p.1,hp.1⟩).symm.trans
    ((congrArg (finiteDysonPhase t E x) hEq).trans (hZPhase ⟨p.2,hp.2⟩))
  have hReal := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hReal
  have hp₁ : 0 < p.1 := hp.1
  have hp₂ : 0 < p.2 := hp.2
  linarith only [hReal,hp₁,hp₂]

theorem continuousOn_steep_cross_log_norm (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im) :
    ContinuousOn (fun p : ℝ × ℝ =>
      |Real.log ‖positiveCurveExtension W s p.1-star (positiveCurveExtension Z s p.2)‖|)
      ((Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) := by
  have hWCont : ContinuousOn (fun p : ℝ × ℝ => positiveCurveExtension W s p.1)
      ((Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) :=
    (continuousOn_positiveCurveExtension_Ioi W s).comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hZCont : ContinuousOn (fun p : ℝ × ℝ => positiveCurveExtension Z s p.2)
      ((Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) :=
    (continuousOn_positiveCurveExtension_Ioi Z s).comp continuous_snd.continuousOn (fun p hp => hp.2)
  apply ((hWCont.sub (continuous_star.comp_continuousOn hZCont)).norm.log ?_).abs
  intro p hp
  change ‖positiveCurveExtension W s p.1-star (positiveCurveExtension Z s p.2)‖ ≠ 0
  rw [positiveCurveExtension_of_pos W s hp.1,positiveCurveExtension_of_pos Z s hp.2]
  apply norm_ne_zero_iff.mpr
  apply sub_ne_zero.mpr
  intro hEq
  have h := congrArg Complex.im hEq
  rw [show (star (Z ⟨p.2,hp.2⟩)).im= -(Z ⟨p.2,hp.2⟩).im by simp] at h
  have hPosW := hWUpper ⟨p.1,hp.1⟩
  have hPosZ := hZUpper ⟨p.2,hp.2⟩
  linarith only [h,hPosW,hPosZ]

end

end AggarwalHuang
