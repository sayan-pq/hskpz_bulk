import AggarwalHuang.DysonBandAscentPrefixDefectBound
import AggarwalHuang.DysonMorsePrefixTailDefectBound

/-! # A source-only bounded defect on an actual ascent with a small-phase endpoint -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_band_ascent_tail_reflected_defect_le_fiftySix {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P R a b c : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) (hcSmall : c ≤ 256*(P^2)⁻¹)
    (D : VerticalGraph) (hReflection : ∀ y,D.path (-y)=conj (D.path y))
    (hSaddle : D.path v=stieltjesSpectralPoint u v)
    (hLeft : ∀ q ∈ Icc a b,
      (positiveCurveExtension W (stieltjesSpectralPoint u v) q).re <
        (D.path (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im).re)
    (hR : 0 < R) (hScale : R ≤ v/400) (hCut : 2*‖dysonSaddleHessian x u v‖*R^2 ≤ c)
    {z : ℂ} (hzUpper : 0 < z.im) (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ R/2)
    (hNo : z ∉ positiveCurveExtension W (stieltjesSpectralPoint u v) '' Icc a b) :
    ‖nativeReflectedSimplePoleLogDefect
      (dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha (hac.trans hcb)) z‖ ≤ 56 := by
  let U := dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha (hac.trans hcb)
  let L := U.subarc le_rfl hac hcb
  let T := U.subarc hac hcb le_rfl
  have hUUpper (q : ℝ) (hq : q ∈ Icc a b) : 0 < (U.path q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [U,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos W _ hq0]
      using hUpper ⟨q,hq0⟩
  have hUPhase (q : ℝ) (hq : q ∈ Icc a b) :
      finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ) := by
    have hq0 := ha.trans_le hq.1
    change finiteDysonPhase t (dysonGraphEdge t x u v) x
      (positiveCurveExtension W (stieltjesSpectralPoint u v) q)=_
    rw [positiveCurveExtension_of_pos W _ hq0]
    exact hPhase ⟨q,hq0⟩
  have hNoL : z ∉ positiveCurveExtension W (stieltjesSpectralPoint u v) '' Icc a c := by
    rintro ⟨q,hq,he⟩
    exact hNo ⟨q,⟨hq.1,hq.2.trans hcb⟩,he⟩
  have hPrefix : ‖nativeReflectedSimplePoleLogDefect L z‖ ≤ 4*Real.pi := by
    change ‖nativeReflectedSimplePoleLogDefect
      (dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hac) z‖ ≤ _
    exact dyson_band_ascent_prefix_reflected_defect_le_four_pi x ht hv hMass k hBand hP
      W hUpper hPhase ha hac hcSmall hzUpper hNoL
  have hTail := dyson_ascent_tail_reflected_defect_le_forty x ht hv hMass hR hScale hcb T D
    hReflection hSaddle (fun q hq => hUUpper q ⟨hac.trans hq.1,hq.2⟩)
    (fun q hq => hLeft q ⟨hac.trans hq.1,hq.2⟩)
    (fun q hq => hUPhase q ⟨hac.trans hq.1,hq.2⟩) hCut hz
  rw [nativeReflectedSimplePoleLogDefect_eq_add_subarcs_of_upper U hac hcb hUUpper hzUpper hNo]
  have hN := norm_add_le (nativeReflectedSimplePoleLogDefect L z) (nativeReflectedSimplePoleLogDefect T z)
  linarith only [hN,hPrefix,hTail,Real.pi_lt_four]

end
end AggarwalHuang
