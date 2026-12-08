import AggarwalHuang.DysonCountWeakContinuity
import AggarwalHuang.DeformedDysonCountConcentration

/-!
# True-count concentration for coincident Dyson starting particles

The strict-source exponential moment estimate passes through the
actual Feller transition law.  Fixed-threshold count moments are
continuous because coordinate threshold hyperplanes have zero measure.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem integrable_exp_closedDysonCount {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s θ : ℝ) :
    Integrable (fun y => Real.exp (θ*(gueCountAbove s y:ℝ))) (dysonMotionMeasure t x) := by
  letI : IsProbabilityMeasure (dysonMotionMeasure t x) := dysonMotionMeasure_isProbability ht x
  have hN : Measurable (fun y : Fin n → ℝ => (gueCountAbove s y:ℝ)) :=
    (Measurable.of_discrete (f := fun j : ℕ => (j:ℝ))).comp (measurable_gueCountAbove s)
  apply (integrable_const (Real.exp (|θ| * (n:ℝ)))).mono'
    (Real.continuous_exp.measurable.comp (hN.const_mul θ)).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  change ‖Real.exp (θ*(gueCountAbove s y:ℝ))‖ ≤ Real.exp (|θ| * (n:ℝ))
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  apply (le_abs_self _).trans
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (gueCountAbove s y))]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by
    simpa only [Fintype.card_fin] using gueCountAbove_le_card s y)) (abs_nonneg θ)

theorem centered_exp_closedDysonCount_bound {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s θ : ℝ) (hθ : |θ| ≤ 1) :
    Integrable (fun y => Real.exp (θ*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)))
        (dysonMotionMeasure t x) ∧
      (∫ y,Real.exp (θ*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s))
        ∂dysonMotionMeasure t x) ≤ Real.exp (θ^2*closedDysonCountVariance t x s) := by
  let X (j : ℕ) : closedChamber n :=
    ⟨(strictBridgeEndpointApprox x j).val,(strictBridgeEndpointApprox x j).property.monotone⟩
  have hX : Tendsto X atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr (tendsto_strictBridgeEndpointApprox x)
  have hMean := tendsto_closedDysonCountMean ht X hX s
  have hVar := tendsto_closedDysonCountVariance ht X hX s
  have hRaw := tendsto_integral_function_gueCountAbove ht X hX s
    (fun k => Real.exp (θ*(k:ℝ))) (Real.exp (|θ| * (n:ℝ))) (Real.exp_nonneg _) (by
      intro k hk
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      calc
        θ*(k:ℝ) ≤ |θ*(k:ℝ)| := le_abs_self _
        _ = |θ| * (k:ℝ) := by simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        _ ≤ |θ| * (n:ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (abs_nonneg θ))
  have hFactor (z : closedChamber n) :
      (∫ y,Real.exp (θ*((gueCountAbove s y:ℝ)-closedDysonCountMean t z s))
        ∂dysonMotionMeasure t z) =
      Real.exp (-θ*closedDysonCountMean t z s)*
        ∫ y,Real.exp (θ*(gueCountAbove s y:ℝ)) ∂dysonMotionMeasure t z := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change Real.exp (θ*((gueCountAbove s y:ℝ)-closedDysonCountMean t z s)) =
        Real.exp (-θ*closedDysonCountMean t z s)*Real.exp (θ*(gueCountAbove s y:ℝ))
      rw [←Real.exp_add]
      congr 1
      ring
  have hCenter : Tendsto (fun j => Real.exp (-θ*closedDysonCountMean t (X j) s)) atTop
      (𝓝 (Real.exp (-θ*closedDysonCountMean t x s))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hMean.const_mul (-θ))
  have hMoment := hCenter.mul hRaw
  have hMoment' : Tendsto
      (fun j => ∫ y,Real.exp (θ*((gueCountAbove s y:ℝ)-closedDysonCountMean t (X j) s))
        ∂dysonMotionMeasure t (X j)) atTop
      (𝓝 (∫ y,Real.exp (θ*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s))
        ∂dysonMotionMeasure t x)) := by
    simpa only [hFactor] using hMoment
  have hUpper : Tendsto (fun j => Real.exp (θ^2*closedDysonCountVariance t (X j) s)) atTop
      (𝓝 (Real.exp (θ^2*closedDysonCountVariance t x s))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hVar.const_mul (θ^2))
  have hBound : ∀ᶠ j : ℕ in atTop,
      (∫ y,Real.exp (θ*((gueCountAbove s y:ℝ)-closedDysonCountMean t (X j) s))
        ∂dysonMotionMeasure t (X j)) ≤ Real.exp (θ^2*closedDysonCountVariance t (X j) s) := by
    apply Eventually.of_forall
    intro j
    have h := (centered_exp_gueCountAbove_deformed_bound hn ht (strictBridgeEndpointApprox x j) s θ hθ).2
    have hMeanEq := closedDysonCountMean_strict (show 1 ≤ n by omega) ht (strictBridgeEndpointApprox x j) s
    have hVarEq := closedDysonCountVariance_strict hn ht (strictBridgeEndpointApprox x j) s
    simpa only [X,hMeanEq,hVarEq,deformedDysonCountMean,deformedDysonCountVariance] using h
  constructor
  · have hIntegrable := (integrable_exp_closedDysonCount ht x s θ).const_mul
      (Real.exp (-θ*closedDysonCountMean t x s))
    apply hIntegrable.congr
    exact ae_of_all _ fun y => by
      change Real.exp (-θ*closedDysonCountMean t x s)*Real.exp (θ*(gueCountAbove s y:ℝ)) =
        Real.exp (θ*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s))
      rw [←Real.exp_add]
      congr 1
      ring
  · exact le_of_tendsto_of_tendsto hMoment' hUpper hBound

theorem closedDysonCount_signed_tail {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s r σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    dysonMotionMeasure t x {y | r ≤ σ*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)} ≤
      ENNReal.ofReal (Real.exp (θ^2*closedDysonCountVariance t x s-θ*r)) := by
  let μ := dysonMotionMeasure t x
  let N (y : Fin n → ℝ) := (gueCountAbove s y:ℝ)-closedDysonCountMean t x s
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht x
  have hT : |θ*σ| ≤ 1 := by
    rcases hσ with rfl | rfl <;> simpa only [mul_one,mul_neg,abs_neg,abs_of_nonneg hθ.1] using hθ.2
  have hE := centered_exp_closedDysonCount_bound hn ht x s (θ*σ) hT
  have hIntegrable : Integrable (fun y => Real.exp (θ*(σ*N y))) μ := by
    simpa only [mul_assoc] using hE.1
  have hSq : (θ*σ)^2=θ^2 := by rcases hσ with rfl | rfl <;> simp
  have hBound : mgf (fun y => σ*N y) μ θ ≤ Real.exp (θ^2*closedDysonCountVariance t x s) := by
    have h := hE.2
    rw [hSq] at h
    simpa only [mgf,mul_assoc] using h
  have hM := measure_ge_le_exp_mul_mgf (X := fun y => σ*N y) (μ := μ) (t := θ) r hθ.1 hIntegrable
  change μ {y | r ≤ σ*N y} ≤ _
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (hM.trans (mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _))).trans_eq ?_
  rw [←Real.exp_add]
  congr 1
  ring

end
end AggarwalHuang
