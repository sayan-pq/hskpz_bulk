import AggarwalHuang.DysonRightReflectedBranchCorrection

/-! # Quantitative native transport of reflected connector defects to the right -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

private theorem right_connector_defect_kernel_mirror {a b c d : ℝ}
    (A : DysonContourArc a b) (V : DysonContourArc c d) (Hm H : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H (-conj (V.path q))= -conj (Hm (V.path q)))
    {q : ℝ} (hq : q ∈ uIcc c d) :
    H (-conj (V.path q))*nativeRightReflectedSimplePoleLogDefect A (-conj (V.path q))=
      -conj (Hm (V.path q)*nativeReflectedSimplePoleLogDefect A.negConj (V.path q)) := by
  rw [hMirror q hq]
  simp only [nativeRightReflectedSimplePoleLogDefect,map_neg,Complex.conj_conj,neg_neg,map_mul]
  ring

theorem native_right_connector_defect_integrand_eq_conj {a b c d : ℝ}
    (A : DysonContourArc a b) (V : DysonContourArc c d) (Hm H : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H (-conj (V.path q))= -conj (Hm (V.path q)))
    {q : ℝ} (hq : q ∈ uIcc c d) :
    V.negConj.velocity q*(H (V.negConj.path q)*nativeRightReflectedSimplePoleLogDefect A (V.negConj.path q))=
      conj (V.velocity q*(Hm (V.path q)*nativeReflectedSimplePoleLogDefect A.negConj (V.path q))) := by
  exact V.negConj_integrand_eq_conj
    (fun z => Hm z*nativeReflectedSimplePoleLogDefect A.negConj z)
    (fun z => H z*nativeRightReflectedSimplePoleLogDefect A z)
    (fun q hq => right_connector_defect_kernel_mirror A V Hm H hMirror hq) hq

theorem native_right_connector_defect_intervalIntegrable_iff {a b c d : ℝ}
    (A : DysonContourArc a b) (V : DysonContourArc c d) (Hm H : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H (-conj (V.path q))= -conj (Hm (V.path q))) :
    IntervalIntegrable (fun q => V.negConj.velocity q*
      (H (V.negConj.path q)*nativeRightReflectedSimplePoleLogDefect A (V.negConj.path q))) volume c d ↔
    IntervalIntegrable (fun q => V.velocity q*
      (Hm (V.path q)*nativeReflectedSimplePoleLogDefect A.negConj (V.path q))) volume c d := by
  exact V.intervalIntegrable_negConj_integrand_iff
    (fun z => Hm z*nativeReflectedSimplePoleLogDefect A.negConj z)
    (fun z => H z*nativeRightReflectedSimplePoleLogDefect A z)
    (fun q hq => right_connector_defect_kernel_mirror A V Hm H hMirror hq)

theorem native_right_connector_defect_norm_mass_eq {a b c d : ℝ}
    (A : DysonContourArc a b) (V : DysonContourArc c d) (Hm H : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H (-conj (V.path q))= -conj (Hm (V.path q))) :
    (∫ q in c..d,‖V.negConj.velocity q*
      (H (V.negConj.path q)*nativeRightReflectedSimplePoleLogDefect A (V.negConj.path q))‖)=
      ∫ q in c..d,‖V.velocity q*
        (Hm (V.path q)*nativeReflectedSimplePoleLogDefect A.negConj (V.path q))‖ := by
  apply intervalIntegral.integral_congr
  intro q hq
  dsimp only
  rw [native_right_connector_defect_integrand_eq_conj A V Hm H hMirror hq,Complex.norm_conj]

theorem native_right_connector_defect_norm_mass_uIcc_eq {a b c d : ℝ}
    (A : DysonContourArc a b) (V : DysonContourArc c d) (Hm H : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H (-conj (V.path q))= -conj (Hm (V.path q))) :
    (∫ q in uIcc c d,‖V.negConj.velocity q*
      (H (V.negConj.path q)*nativeRightReflectedSimplePoleLogDefect A (V.negConj.path q))‖)=
      ∫ q in uIcc c d,‖V.velocity q*
        (Hm (V.path q)*nativeReflectedSimplePoleLogDefect A.negConj (V.path q))‖ := by
  apply integral_congr_ae
  exact (ae_restrict_mem measurableSet_uIcc).mono fun q hq => by
    dsimp only
    rw [native_right_connector_defect_integrand_eq_conj A V Hm H hMirror hq,Complex.norm_conj]

theorem native_right_connector_defect_integral_eq_conj {a b c d : ℝ}
    (A : DysonContourArc a b) (V : DysonContourArc c d) (Hm H : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H (-conj (V.path q))= -conj (Hm (V.path q))) :
    V.negConj.integral (fun z => H z*nativeRightReflectedSimplePoleLogDefect A z)=
      conj (V.integral (fun z => Hm z*nativeReflectedSimplePoleLogDefect A.negConj z)) := by
  exact V.integral_negConj_eq_conj
    (fun z => Hm z*nativeReflectedSimplePoleLogDefect A.negConj z)
    (fun z => H z*nativeRightReflectedSimplePoleLogDefect A z)
    (fun q hq => right_connector_defect_kernel_mirror A V Hm H hMirror hq)

theorem native_right_connector_defect_integrable_bound {a b c d B : ℝ}
    (A : DysonContourArc a b) (V : DysonContourArc c d) (Hm H : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H (-conj (V.path q))= -conj (Hm (V.path q)))
    (hcd : c ≤ d)
    (hI : IntervalIntegrable (fun q => V.velocity q*
      (Hm (V.path q)*nativeReflectedSimplePoleLogDefect A.negConj (V.path q))) volume c d)
    (hB : (∫ q in c..d,‖V.velocity q*
      (Hm (V.path q)*nativeReflectedSimplePoleLogDefect A.negConj (V.path q))‖) ≤ B) :
    IntervalIntegrable (fun q => V.negConj.velocity q*
      (H (V.negConj.path q)*nativeRightReflectedSimplePoleLogDefect A (V.negConj.path q))) volume c d ∧
    (∫ q in c..d,‖V.negConj.velocity q*
      (H (V.negConj.path q)*nativeRightReflectedSimplePoleLogDefect A (V.negConj.path q))‖) ≤ B ∧
    ‖V.negConj.integral (fun z => H z*nativeRightReflectedSimplePoleLogDefect A z)‖ ≤ B := by
  have hMass := (native_right_connector_defect_norm_mass_eq A V Hm H hMirror).trans_le hB
  exact ⟨(native_right_connector_defect_intervalIntegrable_iff A V Hm H hMirror).mpr hI,hMass,
    (intervalIntegral.norm_integral_le_integral_norm hcd).trans hMass⟩

end
end AggarwalHuang
