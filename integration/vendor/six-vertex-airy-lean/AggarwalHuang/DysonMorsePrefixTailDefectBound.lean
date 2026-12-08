import AggarwalHuang.DysonMorsePrefixDefectBound
import AggarwalHuang.DysonPhaseTailDefectDiskBound
import AggarwalHuang.DysonContourSubarcs

/-! # A local Morse prefix and an actual phase tail give a finite defect bound -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem nativeReflectedSimplePoleLogDefect_eq_add_subarcs_of_upper
    {a b c : ℝ} (U : DysonContourArc a b) (hac : a ≤ c) (hcb : c ≤ b)
    (hUpper : ∀ q ∈ Icc a b,0 < (U.path q).im) {z : ℂ} (hz : 0 < z.im)
    (hNo : z ∉ U.path '' Icc a b) :
    nativeReflectedSimplePoleLogDefect U z=
      nativeReflectedSimplePoleLogDefect (U.subarc le_rfl hac hcb) z+
        nativeReflectedSimplePoleLogDefect (U.subarc hac hcb le_rfl) z := by
  have hC : ContinuousOn (fun w : ℂ => (w-z)⁻¹) (U.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (by rintro w hw he;exact hNo (sub_eq_zero.mp he ▸ hw))
  have hI := U.integral_eq_add_subarcs hac hcb hC
  have hZero := nativeSimplePoleLogDefect_conjugate_eq_zero_of_upper (hac.trans hcb) U hz hUpper
  have hZeroL := nativeSimplePoleLogDefect_conjugate_eq_zero_of_upper hac (U.subarc le_rfl hac hcb) hz
    (fun q hq => hUpper q ⟨hq.1,hq.2.trans hcb⟩)
  have hZeroR := nativeSimplePoleLogDefect_conjugate_eq_zero_of_upper hcb (U.subarc hac hcb le_rfl) hz
    (fun q hq => hUpper q ⟨hac.trans hq.1,hq.2⟩)
  rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference,
    nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference,
    nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference,hZero,hZeroL,hZeroR]
  simp only [sub_zero,nativeSimplePoleLogDefect,DysonContourArc.subarc_path]
  rw [hI]
  ring

theorem norm_nativeReflectedSimplePoleLogDefect_le_fiftySix_of_morse_prefix_and_phase_tail
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v R a b c : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    (hR : 0 < R) (hScale : R ≤ v/400)
    (hac : a ≤ c) (hcb : c ≤ b) (U : DysonContourArc a b) (D : VerticalGraph)
    (hReflection : ∀ y,D.path (-y)=conj (D.path y))
    (hSaddle : D.path v=stieltjesSpectralPoint u v)
    (hUpper : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hLeft : ∀ q ∈ Icc a b,(U.path q).re < (D.path (U.path q).im).re)
    (hPhase : ∀ q ∈ Icc a b,finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ))
    (hCut : 2*‖dysonSaddleHessian x u v‖*R^2 ≤ c)
    (ρ : ℝ → ℝ) {d : ℂ} (hd : d ≠ 0)
    (hMap : ∀ q ∈ Icc a c,(ρ q:ℂ)*d ∈ closedBall 0 (v/1600))
    (hRay : ∀ q ∈ Icc a c,U.path q=G.symm ((ρ q:ℂ)*d))
    {z : ℂ} (hzUpper : 0 < z.im) (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ R/2)
    (hNo : z ∉ U.path '' Icc a b) :
    ‖nativeReflectedSimplePoleLogDefect U z‖ ≤ 56 := by
  let L := U.subarc le_rfl hac hcb
  let T := U.subarc hac hcb le_rfl
  have hNoL : z ∉ L.path '' Icc a c := by
    rintro ⟨q,hq,he⟩
    exact hNo ⟨q,⟨hq.1,hq.2.trans hcb⟩,he⟩
  have hPrefix := norm_nativeReflectedSimplePoleLogDefect_le_of_dysonMorse_phase_prefix
    x ht hv hMass hG hSrc hTarget hac L ρ hd hMap hRay
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v))
    (fun q hq => hPhase q ⟨hq.1,hq.2.trans hcb⟩) hzUpper hNoL
  have hTail := dyson_ascent_tail_reflected_defect_le_forty x ht hv hMass hR hScale hcb T D
    hReflection hSaddle (fun q hq => hUpper q ⟨hac.trans hq.1,hq.2⟩)
    (fun q hq => hLeft q ⟨hac.trans hq.1,hq.2⟩)
    (fun q hq => hPhase q ⟨hac.trans hq.1,hq.2⟩) hCut hz
  rw [nativeReflectedSimplePoleLogDefect_eq_add_subarcs_of_upper U hac hcb hUpper hzUpper hNo]
  have hN := norm_add_le (nativeReflectedSimplePoleLogDefect L z) (nativeReflectedSimplePoleLogDefect T z)
  linarith only [hN,hPrefix,hTail,Real.pi_lt_four]

end
end AggarwalHuang
