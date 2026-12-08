import AggarwalHuang.C1UpperCurveEnclosing
import AggarwalHuang.DysonPhysicalCappedPieces

/-! # Constructed enclosing contours retain the exact three physical pieces -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1000000

theorem exists_dyson_enclosing_with_physical_piece_paths
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im) {l u : ℝ} (hlu : l ≤ u)
    (hEnds : (S l).re < (S u).re) (hBound : ∀ r ∈ Icc l u,(S r).re ≤ (S u).re) :
    let A := (S l).re
    let B := (S u).re
    let P := dysonCappedPhysicalPieces S hDiff hDeriv l u (S l) (S u)
    ∃ Γ : DysonEnclosingContour A B,Γ.lower=Γ.upper.conjugate ∧
      ∃ c d : ℝ,A < c ∧ c < d ∧ d < B ∧
        ∀ i : Fin 3,EqOn (fun q => (P i).2.2.path
          (affineIntervalParameter (P i).1 (P i).2.1
            (threePieceIntervalLower A c d i) (threePieceIntervalUpper c d B i) q)) Γ.upper.path
          (Icc (threePieceIntervalLower A c d i) (threePieceIntervalUpper c d B i)) := by
  intro A B P
  obtain ⟨Γ,hΓ,c,d,hAc,hcd,hdB,hL,hM,hR,-⟩ :=
    exists_dyson_enclosing_from_c1_upper_core_with_paths S hDiff hDeriv hUpper hlu hEnds hBound
  refine ⟨Γ,hΓ,c,d,hAc,hcd,hdB,?_⟩
  intro i
  fin_cases i
  · intro q hq
    exact (hL q hq).symm
  · intro q hq
    exact (hM q hq).symm
  · intro q hq
    exact (hR q hq).symm

end
end AggarwalHuang
