import SixVertexJams.ScalarWallBridge
import SixVertexJams.ProbeBridgeTube

namespace SixVertexJams.RowBridge

open Set MeasureTheory Brownian Probe
open scoped NNReal

noncomputable section

/-- Center and interpolate the integer columns of a scalar bridge. -/
def scaledScalarColumns (W : Weights) (lam : ℝ) {n : ℕ} (x : ℝ)
    (cols : Fin (n + 1) → ℤ) : UnitPath :=
  translateUnitPath x ((probeBlockScale W lam n)⁻¹ • walkInterpolation (fun i =>
    (cols i.succ : ℝ) - (cols i.castSucc : ℝ) - stepMean W lam))

@[simp] theorem scaledScalarColumns_columnsOfSteps (W : Weights) (lam : ℝ) {n : ℕ}
    (x : ℝ) (start : ℤ) (steps : Fin n → ℕ) :
    scaledScalarColumns W lam x (columnsOfSteps start steps) =
      translateUnitPath x (scaledProbePath W lam steps) := by
  unfold scaledScalarColumns scaledProbePath
  congr 3
  funext i
  simp only [columnsOfSteps, Fin.val_succ, Fin.coe_castSucc, Int.cast_add, Int.cast_natCast,
    partialDisplacement_succ steps i.isLt, Nat.cast_add]
  ring

theorem scalarEventProbability_scaledScalarColumns_eq_shiftedScalarBridgeLaw {n B : ℕ}
    (W : Weights) {lam : ℝ} (hLam : 0 < lam) (hn : 0 < n)
    (origin : ℤ) (D : Data 0 n B) (hend : D.start 0 ≤ D.finish 0)
    (x : ℝ) (E : Set UnitPath) (hE : MeasurableSet E) :
    scalarEventProbability W origin D.withoutWalls (scaledScalarColumns W lam x ⁻¹' E) =
      (shiftedScalarBridgeLaw W hLam hn ((D.finish 0).val - (D.start 0).val) x).toMeasure.real E := by
  rw [scalarEventProbability_withoutWalls_eq_probe W hLam origin D hend,
    ← scalarBridgeMeasure_real_apply W hLam n]
  let μ := scalarBridgeMeasure W hLam n ((D.finish 0).val - (D.start 0).val)
  have hT := (continuous_translateUnitPath x).measurable
  have hScale := measurable_scaledProbePath W lam n
  change μ.real _ = ((μ.map (scaledProbePath W lam)).map (translateUnitPath x)).real E
  rw [Measure.real, Measure.real, Measure.map_map hT hScale, Measure.map_apply (hT.comp hScale) hE]
  have hEq : {steps : Fin n → ℕ | columnsOfSteps (column origin (D.start 0)) steps ∈
      scaledScalarColumns W lam x ⁻¹' E} = (translateUnitPath x ∘ scaledProbePath W lam) ⁻¹' E := by
    ext steps
    exact iff_of_eq (congrArg (fun y => y ∈ E) (scaledScalarColumns_columnsOfSteps W lam x _ steps))
  rw [hEq]

/-- The uniform scalar tube lower bound for the exact finite row weights. -/
theorem exists_uniform_scalarColumn_tube (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) (M L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (lam : ℝ) (_hLam : lam ∈ K)
      (_hn : 0 < n) (B : ℕ) (origin : ℤ) (D : Data 0 n B), D.start 0 ≤ D.finish 0 →
      ∀ (x : ℝ), |x| ≤ (M : ℝ) →
      |x + standardizedEndpoint W lam n ((D.finish 0).val - (D.start 0).val)| ≤ (M : ℝ) →
      ∀ f : UnitPath, LipschitzWith L f → f unitTimeZero = x →
      f unitTimeOne = x + standardizedEndpoint W lam n ((D.finish 0).val - (D.start 0).val) →
      q ≤ scalarEventProbability W origin D.withoutWalls (scaledScalarColumns W lam x ⁻¹' Metric.ball f ε) := by
  obtain ⟨q, hq, N, hN⟩ := exists_uniform_shiftedScalarBridge_tube W hK hPos M L hε
  refine ⟨q, hq, N, fun n hnN lam hLam hn B origin D hD x hx hy f hf h0 h1 => ?_⟩
  rw [scalarEventProbability_scaledScalarColumns_eq_shiftedScalarBridgeLaw W (hPos hLam) hn origin D hD
    x _ Metric.isOpen_ball.measurableSet]
  exact hN n hnN lam hLam hn _ x hx hy f hf h0 h1

end

end SixVertexJams.RowBridge
