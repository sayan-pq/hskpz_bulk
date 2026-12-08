import AggarwalHuang.DysonColoredReflectedBranchCorrectionPair
import AggarwalHuang.DysonColoredBranchCorrectionPairNodes
import AggarwalHuang.DysonGraphCountArcSourceReflection

/-! # Finite right branch corrections under actual source reflection -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def nativeRightReflectedSimplePoleLogDefect {a b : ℝ}
    (U : DysonContourArc a b) (v : ℂ) : ℂ :=
  conj (nativeReflectedSimplePoleLogDefect U.negConj (-conj v))

def nativeRightReflectedBranchCorrectionPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  (V.integral (fun v => H v*nativeRightReflectedSimplePoleLogDefect U v)-
    V.conjugate.integral (fun v => H v*nativeRightReflectedSimplePoleLogDefect U v))+
  (U.integral (fun u => H u*nativeRightReflectedSimplePoleLogDefect V u)-
    U.conjugate.integral (fun u => H u*nativeRightReflectedSimplePoleLogDefect V u))

theorem DysonContourArc.integral_negConj_mul_reflected_defect_eq_conj {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H H' : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H' (-conj (V.path q))= -conj (H (V.path q))) :
    V.negConj.integral (fun v => H' v*nativeReflectedSimplePoleLogDefect U.negConj v)=
      conj (V.integral (fun v => H v*nativeRightReflectedSimplePoleLogDefect U v)) := by
  apply V.integral_negConj_eq_conj
  intro q hq
  rw [hMirror q hq]
  simp only [nativeRightReflectedSimplePoleLogDefect,map_mul,Complex.conj_conj]
  ring

theorem DysonContourArc.integral_negConj_conjugate_mul_reflected_defect_eq_conj {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H H' : ℂ → ℂ)
    (hMirror : ∀ q ∈ uIcc c d,H' (-conj (V.conjugate.path q))= -conj (H (V.conjugate.path q))) :
    V.negConj.conjugate.integral (fun v => H' v*nativeReflectedSimplePoleLogDefect U.negConj v)=
      conj (V.conjugate.integral (fun v => H v*nativeRightReflectedSimplePoleLogDefect U v)) := by
  have h := U.integral_negConj_mul_reflected_defect_eq_conj V.conjugate H H' hMirror
  simpa only [DysonContourArc.integral,DysonContourArc.conjugate,DysonContourArc.negConj,
    map_neg,Complex.conj_conj] using h

theorem nativeReflectedBranchCorrectionPair_negConj_eq_conj_right {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H H' : ℂ → ℂ)
    (hU : ∀ q ∈ uIcc a b,H' (-conj (U.path q))= -conj (H (U.path q)))
    (hUS : ∀ q ∈ uIcc a b,H' (-conj (U.conjugate.path q))= -conj (H (U.conjugate.path q)))
    (hV : ∀ q ∈ uIcc c d,H' (-conj (V.path q))= -conj (H (V.path q)))
    (hVS : ∀ q ∈ uIcc c d,H' (-conj (V.conjugate.path q))= -conj (H (V.conjugate.path q))) :
    nativeReflectedBranchCorrectionPair U.negConj V.negConj H'=
      conj (nativeRightReflectedBranchCorrectionPair U V H) := by
  unfold nativeReflectedBranchCorrectionPair nativeRightReflectedBranchCorrectionPair
  rw [U.integral_negConj_mul_reflected_defect_eq_conj V H H' hV,
    U.integral_negConj_conjugate_mul_reflected_defect_eq_conj V H H' hVS,
    V.integral_negConj_mul_reflected_defect_eq_conj U H H' hU,
    V.integral_negConj_conjugate_mul_reflected_defect_eq_conj U H H' hUS]
  simp only [map_add,map_sub]

theorem nativeOriginalColoredBranchCorrectionPair_negConj_eq_conj_right {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E E' : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUUpper : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hU : ∀ q ∈ Icc a b,(G.path (U.path q).im).re ≠ (U.path q).re)
    (hV : ∀ q ∈ Icc c d,(G.path (V.path q).im).re ≠ (V.path q).re) :
    nativeOriginalColoredBranchCorrectionPair (fun i => -x i) t (-E) (-E') G.negConj U.negConj V.negConj=
      conj (nativeRightReflectedBranchCorrectionPair U V (dysonGraphCountIntegrand x t E G)) := by
  have hNegReflect (y : ℝ) : G.negConj.path (-y)=conj (G.negConj.path y) := by
    simp only [G.negConj_path,hReflection,map_neg,Complex.conj_conj]
  have hNegU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (U.negConj.path q).im := by
    simpa only [U.negConj_path,Complex.neg_im,Complex.conj_im,neg_neg] using hUUpper q hq
  have hNegUG (q : ℝ) (hq : q ∈ Icc a b) :
      (G.negConj.path (U.negConj.path q).im).re ≠ (U.negConj.path q).re :=
    G.negConj_separated (hU q hq)
  have hNegVG (q : ℝ) (hq : q ∈ Icc c d) :
      (G.negConj.path (V.negConj.path q).im).re ≠ (V.negConj.path q).re :=
    G.negConj_separated (hV q hq)
  rw [nativeOriginalColoredBranchCorrectionPair_eq_count_correction_pair (fun i => -x i) ht (-E) (-E')
    G.negConj (G.negConj_real_bound hB) (G.negConj_velocity_aestronglyMeasurable hVel)
    (G.negConj_velocity_bound hM) hNegReflect hab hcd U.negConj V.negConj hNegU hNegUG hNegVG]
  have hSepConj (z : ℂ) (h : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,hReflection,Complex.conj_re] using h
  apply nativeReflectedBranchCorrectionPair_negConj_eq_conj_right
  · intro q hq
    rw [uIcc_of_le hab] at hq
    exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hU q hq)
  · intro q hq
    rw [uIcc_of_le hab] at hq
    exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hSepConj _ (hU q hq))
  · intro q hq
    rw [uIcc_of_le hcd] at hq
    exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hV q hq)
  · intro q hq
    rw [uIcc_of_le hcd] at hq
    exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hSepConj _ (hV q hq))

/-- The original right coefficient follows from conjugating the mirrored
left coefficient; the two contour parameter directions are retained. -/
theorem conj_original_colored_right_coefficient {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E E' : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUUpper : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hU : ∀ q ∈ Icc a b,(G.path (U.path q).im).re ≠ (U.path q).re)
    (hV : ∀ q ∈ Icc c d,(G.path (V.path q).im).re ≠ (V.path q).re) :
    conj (-(2*Real.pi*I:ℂ)*(t:ℂ)^2*
      nativeOriginalColoredBranchCorrectionPair (fun i => -x i) t (-E) (-E') G.negConj U.negConj V.negConj)=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        nativeRightReflectedBranchCorrectionPair U V (dysonGraphCountIntegrand x t E G) := by
  rw [nativeOriginalColoredBranchCorrectionPair_negConj_eq_conj_right x ht E E' G hB hVel hM hReflection
    hab hcd U V hUUpper hU hV]
  simp only [map_mul,map_neg,map_pow,map_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.conj_conj]
  ring

theorem nativeOriginalColoredBranchCorrectionPair_negConj_eq_conj_right_of_nodes {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E E' : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUNodes : ∀ q ∈ Icc a b,∀ i,U.path q ≠ (x i:ℂ))
    (hU : ∀ q ∈ Icc a b,(G.path (U.path q).im).re ≠ (U.path q).re)
    (hV : ∀ q ∈ Icc c d,(G.path (V.path q).im).re ≠ (V.path q).re) :
    nativeOriginalColoredBranchCorrectionPair (fun i => -x i) t (-E) (-E') G.negConj U.negConj V.negConj=
      conj (nativeRightReflectedBranchCorrectionPair U V (dysonGraphCountIntegrand x t E G)) := by
  have hNegReflect (y : ℝ) : G.negConj.path (-y)=conj (G.negConj.path y) := by
    simp only [G.negConj_path,hReflection,map_neg,Complex.conj_conj]
  have hNegU (q : ℝ) (hq : q ∈ Icc a b) (i : Fin n) :
      U.negConj.path q ≠ ((-x i:ℝ):ℂ) := by
    intro hEq
    apply hUNodes q hq i
    have h := congrArg (fun z : ℂ => -conj z) hEq
    simpa only [U.negConj_path,map_neg,Complex.conj_conj,Complex.conj_ofReal,Complex.ofReal_neg,neg_neg] using h
  have hNegUG (q : ℝ) (hq : q ∈ Icc a b) :
      (G.negConj.path (U.negConj.path q).im).re ≠ (U.negConj.path q).re :=
    G.negConj_separated (hU q hq)
  have hNegVG (q : ℝ) (hq : q ∈ Icc c d) :
      (G.negConj.path (V.negConj.path q).im).re ≠ (V.negConj.path q).re :=
    G.negConj_separated (hV q hq)
  rw [nativeOriginalColoredBranchCorrectionPair_eq_count_correction_pair_of_nodes (fun i => -x i) ht (-E) (-E')
    G.negConj (G.negConj_real_bound hB) (G.negConj_velocity_aestronglyMeasurable hVel)
    (G.negConj_velocity_bound hM) hNegReflect hab hcd U.negConj V.negConj hNegU hNegUG hNegVG]
  have hSepConj (z : ℂ) (h : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,hReflection,Complex.conj_re] using h
  apply nativeReflectedBranchCorrectionPair_negConj_eq_conj_right
  · intro q hq
    rw [uIcc_of_le hab] at hq
    exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hU q hq)
  · intro q hq
    rw [uIcc_of_le hab] at hq
    exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hSepConj _ (hU q hq))
  · intro q hq
    rw [uIcc_of_le hcd] at hq
    exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hV q hq)
  · intro q hq
    rw [uIcc_of_le hcd] at hq
    exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hSepConj _ (hV q hq))

theorem conj_original_colored_right_coefficient_of_nodes {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E E' : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUNodes : ∀ q ∈ Icc a b,∀ i,U.path q ≠ (x i:ℂ))
    (hU : ∀ q ∈ Icc a b,(G.path (U.path q).im).re ≠ (U.path q).re)
    (hV : ∀ q ∈ Icc c d,(G.path (V.path q).im).re ≠ (V.path q).re) :
    conj (-(2*Real.pi*I:ℂ)*(t:ℂ)^2*
      nativeOriginalColoredBranchCorrectionPair (fun i => -x i) t (-E) (-E') G.negConj U.negConj V.negConj)=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        nativeRightReflectedBranchCorrectionPair U V (dysonGraphCountIntegrand x t E G) := by
  rw [nativeOriginalColoredBranchCorrectionPair_negConj_eq_conj_right_of_nodes x ht E E' G hB hVel hM hReflection
    hab hcd U V hUNodes hU hV]
  simp only [map_mul,map_neg,map_pow,map_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.conj_conj]
  ring

end
end AggarwalHuang
