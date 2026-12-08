import AggarwalHuang.DysonCappedCombinedCovarianceData
import AggarwalHuang.DysonRadialCombinedCoreIntegral
import AggarwalHuang.DysonFiniteCrossCoefficient

/-! # The actual covariance and four-sheet physical formula on the constructed capped contours -/
namespace AggarwalHuang
open Complex Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonEnclosingContour.integral_integral_eq_four_reflected_of_product_integrable
    {a b c d : ℝ} (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour c d)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hΓ : Γ.lower=Γ.upper.conjugate) (hΔ : Δ.lower=Δ.upper.conjugate)
    (K : ℂ → ℂ → ℂ)
    (hI : ∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then Γ.upper.conjugate else Γ.upper) (if f then Δ.upper.conjugate else Δ.upper) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    Γ.integral (fun z => Δ.integral (K z))=nativeFourReflectedDoubleIntegral Γ.upper Δ.upper K := by
  have hII (e f : Bool) := (if e then Γ.upper.conjugate else Γ.upper).intervalIntegrable_outer_of_product_integrable
    hab hcd (if f then Δ.upper.conjugate else Δ.upper) K (hI e f)
  have h := Γ.integral_integral_expand Δ K
    (by simpa only [Bool.true_eq_false,if_true,←hΓ,←hΔ] using hII true true)
    (by simpa only [if_true,Bool.false_eq_true,if_false,←hΓ] using hII true false)
    (by simpa only [if_true,Bool.false_eq_true,if_false,←hΔ] using hII false true)
    (by simpa only [Bool.false_eq_true,if_false] using hII false false)
  rw [h,hΓ,hΔ]
  unfold nativeFourReflectedDoubleIntegral
  ring

theorem DysonCappedCombinedCovarianceData.covariance_eq_enclosing_twoPole {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (ht : 0 < t) (hab : b ≤ a) :
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        C.first.integral (fun z => C.second.integral (dysonCovarianceTwoPoleOuterKernel x t a b cR cL z)) := by
  have hFirst : (S_b (-T)).re < (S_b T).re := (C.first_nodes 0).1.trans (C.first_nodes 0).2
  have hSecond : (S_a (-T)).re < (S_a T).re := (C.second_nodes 0).1.trans (C.second_nodes 0).2
  obtain ⟨L,R,hL,hR,hFirstU,hSecondU⟩ := C.first.upper.exists_common_strict_real_window C.second.upper
    C.first_real_window C.second_real_window
  have hFirstL : ∀ q ∈ Icc (S_b (-T)).re (S_b T).re,(C.first.lower.path q).re ∈ Icc L R := by
    simpa only [C.first_reflection,DysonContourArc.conjugate,Complex.conj_re] using hFirstU
  have hSecondL : ∀ q ∈ Icc (S_a (-T)).re (S_a T).re,(C.second.lower.path q).re ∈ Icc L R := by
    simpa only [C.second_reflection,DysonContourArc.conjugate,Complex.conj_re] using hSecondU
  exact deformedDysonCountCovariance_eq_native_enclosing_twoPole hFirst hSecond C.first C.second hx
    C.first_nodes C.second_nodes ht C.circle_radius_pos C.right_exterior_circle C.left_exterior_circle
    C.source_in_circle hab hR hL hFirstL hFirstU hSecondL hSecondU

theorem DysonCappedCombinedCovarianceData.enclosing_combined_integral_eq_physical_four_nine {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa) :
    let K := dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL
    let N := fun e f => ∑ i : Fin 3×Fin 3,dysonPhysicalContourProductTerm S_b S_a hDb hDCb hDa hDCa
      (-T) T (-T) T (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) e f K i.1 i.2
    C.first.integral (fun z => C.second.integral (K z))=N false false-N false true-N true false+N true true := by
  intro K N
  have hFirst : (S_b (-T)).re < (S_b T).re := (C.first_nodes 0).1.trans (C.first_nodes 0).2
  have hSecond : (S_a (-T)).re < (S_a T).re := (C.second_nodes 0).1.trans (C.second_nodes 0).2
  rw [C.first.integral_integral_eq_four_reflected_of_product_integrable C.second hFirst.le hSecond.le
    C.first_reflection C.second_reflection K C.product_integrable]
  unfold nativeFourReflectedDoubleIntegral
  have hNine (e f : Bool) : (if e then C.first.upper.conjugate else C.first.upper).integral (fun z =>
      (if f then C.second.upper.conjugate else C.second.upper).integral (K z))=N e f := C.integral_nine e f
  have h00 := hNine false false
  have h01 := hNine false true
  have h10 := hNine true false
  have h11 := hNine true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  rw [h00,h01,h10,h11]

end
end AggarwalHuang
