import AggarwalHuang.DysonCappedNinePhysicalIntegral
import AggarwalHuang.DysonCovarianceCombinedCrossIntegral
import AggarwalHuang.DysonPhysicalContourSigns

/-! # Concrete actual enclosing covariance products and their physical nine-piece data -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

structure DysonCappedCombinedCovarianceData {m : ℕ} (x : Fin (m+1) → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL T : ℝ)
    (S_b S_a : ℝ → ℂ) (hDb : Differentiable ℝ S_b) (hDCb : Continuous (deriv S_b))
    (hDa : Differentiable ℝ S_a) (hDCa : Continuous (deriv S_a)) where
  first : DysonEnclosingContour (S_b (-T)).re (S_b T).re
  second : DysonEnclosingContour (S_a (-T)).re (S_a T).re
  first_reflection : first.lower=first.upper.conjugate
  second_reflection : second.lower=second.upper.conjugate
  first_nodes : ∀ i,x i ∈ Ioo (S_b (-T)).re (S_b T).re
  second_nodes : ∀ i,x i ∈ Ioo (S_a (-T)).re (S_a T).re
  first_real_window : ∀ q ∈ Icc (S_b (-T)).re (S_b T).re,cL < (first.upper.path q).re ∧ (first.upper.path q).re < cR
  second_real_window : ∀ q ∈ Icc (S_a (-T)).re (S_a T).re,cL < (second.upper.path q).re ∧ (second.upper.path q).re < cR
  circle_radius : ℝ
  circle_radius_pos : 0 < circle_radius
  source_in_circle : ∀ i,|x i| < circle_radius
  right_exterior_circle : circle_radius < cR
  left_exterior_circle : cL < -circle_radius
  first_core_lower : ℝ
  first_core_upper : ℝ
  second_core_lower : ℝ
  second_core_upper : ℝ
  first_splits : (S_b (-T)).re < first_core_lower ∧ first_core_lower < first_core_upper ∧ first_core_upper < (S_b T).re
  second_splits : (S_a (-T)).re < second_core_lower ∧ second_core_lower < second_core_upper ∧ second_core_upper < (S_a T).re
  first_physical_paths :
    let P := dysonCappedPhysicalPieces S_b hDb hDCb (-T) T (S_b (-T)) (S_b T)
    ∀ i : Fin 3,EqOn (fun q => (P i).2.2.path (affineIntervalParameter (P i).1 (P i).2.1
      (threePieceIntervalLower (S_b (-T)).re first_core_lower first_core_upper i)
      (threePieceIntervalUpper first_core_lower first_core_upper (S_b T).re i) q)) first.upper.path
      (Icc (threePieceIntervalLower (S_b (-T)).re first_core_lower first_core_upper i)
        (threePieceIntervalUpper first_core_lower first_core_upper (S_b T).re i))
  second_physical_paths :
    let Q := dysonCappedPhysicalPieces S_a hDa hDCa (-T) T (S_a (-T)) (S_a T)
    ∀ i : Fin 3,EqOn (fun q => (Q i).2.2.path (affineIntervalParameter (Q i).1 (Q i).2.1
      (threePieceIntervalLower (S_a (-T)).re second_core_lower second_core_upper i)
      (threePieceIntervalUpper second_core_lower second_core_upper (S_a T).re i) q)) second.upper.path
      (Icc (threePieceIntervalLower (S_a (-T)).re second_core_lower second_core_upper i)
        (threePieceIntervalUpper second_core_lower second_core_upper (S_a T).re i))
  piece_integrable : ∀ (e f : Bool) (i j : Fin 3),
    let P := dysonCappedPhysicalPieces S_b hDb hDCb (-T) T (S_b (-T)) (S_b T)
    let Q := dysonCappedPhysicalPieces S_a hDa hDCa (-T) T (S_a (-T)) (S_a T)
    IntegrableOn (dysonNativeProductKernel (if e then (P i).2.2.conjugate else (P i).2.2)
      (if f then (Q j).2.2.conjugate else (Q j).2.2)
      (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL))
      (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume)
  product_integrable : ∀ e f : Bool,Integrable
    (dysonNativeProductKernel (if e then first.upper.conjugate else first.upper)
      (if f then second.upper.conjugate else second.upper)
      (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod
        (volume.restrict (Ioc (S_a (-T)).re (S_a T).re)))
  integral_nine : ∀ e f : Bool,
    (if e then first.upper.conjugate else first.upper).integral (fun z =>
      (if f then second.upper.conjugate else second.upper).integral
        (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z))=
      ∑ i : Fin 3 × Fin 3,dysonPhysicalContourProductTerm S_b S_a hDb hDCb hDa hDCa (-T) T (-T) T
        (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) e f
        (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL) i.1 i.2

theorem DysonContourArc.path_property_of_three_physical_pieces
    {a c d b : ℝ} (U : DysonContourArc a b) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (P : Fin 3 → (Σ l : ℝ,Σ r : ℝ,DysonContourArc l r))
    (hU : ∀ i,EqOn (fun q => (P i).2.2.path (affineIntervalParameter (P i).1 (P i).2.1
      (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) q)) U.path
      (Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)))
    (Q : ℂ → Prop) (hQ : ∀ i q,q ∈ uIcc (P i).1 (P i).2.1 → Q ((P i).2.2.path q)) :
    ∀ q ∈ Icc a b,Q (U.path q) := by
  have hPieces (i : Fin 3) (q : ℝ)
      (hq : q ∈ Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)) : Q (U.path q) := by
    have hLt : threePieceIntervalLower a c d i < threePieceIntervalUpper c d b i := by
      fin_cases i
      · exact hac
      · exact hcd
      · exact hdb
    rw [←hU i hq]
    exact hQ i _ (affineIntervalParameter_mapsTo_uIcc hLt hq)
  intro q hq
  by_cases hqc : q ≤ c
  · exact hPieces 0 q ⟨hq.1,hqc⟩
  · by_cases hqd : q ≤ d
    · exact hPieces 1 q ⟨(lt_of_not_ge hqc).le,hqd⟩
    · exact hPieces 2 q ⟨(lt_of_not_ge hqd).le,hq.2⟩

theorem dysonCappedPhysicalPieces_real_window
    (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    {T cL cR : ℝ} (hT : 0 ≤ T)
    (hLines : ∀ r ∈ Icc (-T) T,cL < (S r).re ∧ (S r).re < cR) :
    ∀ (i : Fin 3) (q : ℝ),q ∈ uIcc
      (dysonCappedPhysicalPieces S hD hDC (-T) T (S (-T)) (S T) i).1
      (dysonCappedPhysicalPieces S hD hDC (-T) T (S (-T)) (S T) i).2.1 →
      cL < ((dysonCappedPhysicalPieces S hD hDC (-T) T (S (-T)) (S T) i).2.2.path q).re ∧
      ((dysonCappedPhysicalPieces S hD hDC (-T) T (S (-T)) (S T) i).2.2.path q).re < cR := by
  intro i q hq
  fin_cases i
  · change cL < (verticalLinePoint (S (-T)).re q).re ∧ (verticalLinePoint (S (-T)).re q).re < cR
    simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] using
        hLines (-T) ⟨le_rfl,by linarith only [hT]⟩
  · change q ∈ uIcc (-T) T at hq
    rw [uIcc_of_le (by linarith only [hT])] at hq
    exact hLines q hq
  · change cL < (verticalLinePoint (S T).re q).re ∧ (verticalLinePoint (S T).re q).re < cR
    simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] using
        hLines T ⟨by linarith only [hT],le_rfl⟩


end
end AggarwalHuang
