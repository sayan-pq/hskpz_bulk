import AggarwalHuang.DysonRightReflectedBranchCorrection

/-! # The right branch defect retains its exact rotated principal endpoint logs -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

def nativeRightReflectedEndpointLogIncrement {a b : ℝ}
    (U : DysonContourArc a b) (v : ℂ) : ℂ :=
  (conj (Complex.log (-conj (v-U.path b)))-conj (Complex.log (-conj (v-conj (U.path b)))))-
    (conj (Complex.log (-conj (v-U.path a)))-conj (Complex.log (-conj (v-conj (U.path a)))))

theorem DysonContourArc.conj_integral_negConj_simplePole {a b : ℝ}
    (U : DysonContourArc a b) (v : ℂ) :
    conj (U.negConj.integral (fun w => (w-(-conj v))⁻¹))=U.integral (fun w => (w-v)⁻¹) := by
  have h := U.integral_negConj_eq_conj (fun w => (w-v)⁻¹) (fun w => (w-(-conj v))⁻¹) (by
    intro q _
    rw [show -conj (U.path q)-(-conj v)= -conj (U.path q-v) by simp only [map_sub];ring]
    simp only [inv_neg,map_inv₀])
  rw [h,Complex.conj_conj]

theorem nativeRightReflectedSimplePoleLogDefect_eq_cauchy_sub_rotated_endpoint
    {a b : ℝ} (U : DysonContourArc a b) (v : ℂ) :
    nativeRightReflectedSimplePoleLogDefect U v=
      (U.integral (fun u => (u-v)⁻¹)-U.conjugate.integral (fun u => (u-v)⁻¹))-
        nativeRightReflectedEndpointLogIncrement U v := by
  have hFirst := U.conj_integral_negConj_simplePole v
  have hSecond : conj (U.negConj.conjugate.integral (fun w => (w-(-conj v))⁻¹))=
      U.conjugate.integral (fun w => (w-v)⁻¹) := by
    simpa only [DysonContourArc.integral,DysonContourArc.negConj,DysonContourArc.conjugate,
      map_neg,Complex.conj_conj] using U.conjugate.conj_integral_negConj_simplePole v
  unfold nativeRightReflectedSimplePoleLogDefect nativeReflectedSimplePoleLogDefect
  simp only [map_sub,hFirst,hSecond]
  congr 1
  simp only [nativeRightReflectedEndpointLogIncrement,DysonContourArc.negConj_path,
    map_neg,Complex.conj_conj]
  congr 2 <;> congr 1 <;> congr 1 <;> simp only [map_sub,Complex.conj_conj] <;> ring

end
end AggarwalHuang
