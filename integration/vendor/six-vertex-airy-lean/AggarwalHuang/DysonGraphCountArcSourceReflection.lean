import AggarwalHuang.DysonArcNegConjugate
import AggarwalHuang.DysonGraphCountSourceReflection

/-! # Native-arc transport of the graph count source reflection -/

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem DysonContourArc.intervalIntegrable_negConj_graphCount_iff {n : ℕ} {a b : ℝ}
    (U : DysonContourArc a b) (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y, |(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hAvoid : ∀ q ∈ uIcc a b, (G.path (U.path q).im).re ≠ (U.path q).re) :
    IntervalIntegrable (fun q => U.negConj.velocity q*
      dysonGraphCountIntegrand (fun i => -x i) t (-E) G.negConj (U.negConj.path q)) volume a b ↔
      IntervalIntegrable (fun q => U.velocity q*dysonGraphCountIntegrand x t E G (U.path q)) volume a b := by
  apply U.intervalIntegrable_negConj_integrand_iff
  exact fun q hq => dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hAvoid q hq)

theorem DysonContourArc.integral_negConj_graphCount_eq_conj {n : ℕ} {a b : ℝ}
    (U : DysonContourArc a b) (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y, |(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hAvoid : ∀ q ∈ uIcc a b, (G.path (U.path q).im).re ≠ (U.path q).re) :
    U.negConj.integral (dysonGraphCountIntegrand (fun i => -x i) t (-E) G.negConj) =
      conj (U.integral (dysonGraphCountIntegrand x t E G)) := by
  apply U.integral_negConj_eq_conj
  exact fun q hq => dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM (hAvoid q hq)

theorem DysonContourArc.norm_integral_negConj_graphCount_eq {n : ℕ} {a b : ℝ}
    (U : DysonContourArc a b) (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y, |(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hAvoid : ∀ q ∈ uIcc a b, (G.path (U.path q).im).re ≠ (U.path q).re) :
    ‖U.negConj.integral (dysonGraphCountIntegrand (fun i => -x i) t (-E) G.negConj)‖ =
      ‖U.integral (dysonGraphCountIntegrand x t E G)‖ := by
  rw [U.integral_negConj_graphCount_eq_conj x ht E G hB hVel hM hAvoid,Complex.norm_conj]

end
end AggarwalHuang
