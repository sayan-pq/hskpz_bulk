import SixVertexJams.RowBridgePathMeasure
import SixVertexJams.ResamplingWeights
import SixVertexJams.ConfigurationMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Finite resampling identities for real-valued tests

Integrating a test after resampling a finite exterior fiber gives its
original expectation. The fiber factorization identifies this
resampling with the actual row bridge path law.
-/

namespace SixVertexJams.Gibbs

open scoped BigOperators

noncomputable section

def fiberWeightedMean {Ω E : Type*} [Fintype Ω] [DecidableEq E]
    (p : Ω → E) (w : Ω → ℝ) (g : E → Ω → ℝ) (e : E) : ℝ :=
  (∑ y ∈ fiber p e, w y * g e y) / (∑ y ∈ fiber p e, w y)

theorem sum_weighted_fiberMean {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq E]
    (p : Ω → E) (w : Ω → ℝ) (g : E → Ω → ℝ) (hw : ∀ x, 0 < w x) :
    (∑ x, w x * fiberWeightedMean p w g (p x)) = ∑ x, w x * g (p x) x := by
  rw [← Finset.sum_fiberwise Finset.univ p (fun x => w x * fiberWeightedMean p w g (p x)),
    ← Finset.sum_fiberwise Finset.univ p (fun x => w x * g (p x) x)]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ x ∈ fiber p e, w x * fiberWeightedMean p w g (p x)) =
    ∑ x ∈ fiber p e, w x * g (p x) x
  calc
    _ = ∑ x ∈ fiber p e, w x * fiberWeightedMean p w g e := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_fiber p e x).mp hx]
    _ = (∑ x ∈ fiber p e, w x) * fiberWeightedMean p w g e := by rw [Finset.sum_mul]
    _ = ∑ x ∈ fiber p e, w x * g e x := by
      rcases (fiber p e).eq_empty_or_nonempty with he | he
      · simp [fiberWeightedMean, he]
      · have hD : 0 < ∑ x ∈ fiber p e, w x := Finset.sum_pos (fun x _ => hw x) he
        unfold fiberWeightedMean
        field_simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_fiber p e x).mp hx]

end

end SixVertexJams.Gibbs

namespace SixVertexJams.Resampling.Block

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

theorem rowBridgePartition_pos {N m d : ℕ} (B : Resampling.Block N m d) (W : Weights)
    (σ : Configuration N) :
    0 < RowBridge.partition W 0 (B.data (Configuration.pathCoordinatesEquiv N σ)) := by
  let P := Configuration.pathCoordinatesEquiv N σ
  exact RowBridge.partition_pos_iff_feasible.mpr
    ⟨B.extract P, (B.compatible_iff_allowed P _).mp (B.extract_compatible rfl)⟩

set_option maxHeartbeats 1600000 in
open Classical in
theorem fiberWeightedMean_eq_bridgeIntegral {N m d : ℕ} (B : Resampling.Block N m d)
    (W : Weights) (σ : Configuration N) (a v R : ℝ)
    (g : LineEnsemble.Block m → ℝ) (hg : Measurable g) :
    let P := Configuration.pathCoordinatesEquiv N σ
    let T (τ : Configuration N) := RowBridge.rescaledArray 0 a v R
      (B.extract (Configuration.pathCoordinatesEquiv N τ))
    Gibbs.fiberWeightedMean B.configurationExterior (Configuration.weight W)
      (fun _ τ => g (T τ)) (B.configurationExterior σ) =
    ∫ z, g z ∂(RowBridge.rescaledBridgeLaw W 0 (B.data P) (B.rowBridgePartition_pos W σ) a v R :
      Measure (LineEnsemble.Block m)) := by
  intro P T
  classical
  let D := B.data P
  let p := B.configurationFiberFinsetEquiv σ
  let Y := Gibbs.compatibleArrays 0 D
  let w := RowBridge.weight W 0 D
  let A := RowBridge.rescaledArray (m := m) (n := d) (B := N) 0 a v R
  let c := B.exteriorScale W P
  have hc := B.exteriorScale_pos W P
  have hW := B.configuration_weight_factorization W σ
  have hNum := Gibbs.sum_eq_of_factorization p (fun τ => Configuration.weight W τ * g (T τ))
    (fun x => w x * g (A x)) c (by
      intro τ
      change Configuration.weight W (τ : Configuration N) * g (T τ) = c * (w (p τ) * g (T τ))
      rw [hW τ]
      ring)
  have hDen := Gibbs.sum_eq_of_factorization p (Configuration.weight W) w c hW
  have hZero (x : RowBridge.Array m d N) (hx : x ∉ Y) : w x = 0 := by
    apply le_antisymm _ (RowBridge.weight_nonneg W 0 D x)
    exact le_of_not_gt fun h => hx ((Gibbs.mem_compatibleArrays 0 D x).mpr
      ((RowBridge.weight_pos_iff W 0 D x).mp h))
  have hAll (f : RowBridge.Array m d N → ℝ) : (∑ x ∈ Y, w x * f x) = ∑ x, w x * f x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    rw [hZero x hx, zero_mul]
  have hOne := hAll (fun _ => (1 : ℝ))
  simp only [mul_one] at hOne
  have hBdd : Measurable A := measurable_of_countable _
  change (∑ τ ∈ B.configurationFiberFinset σ, Configuration.weight W τ * g (T τ)) /
    (∑ τ ∈ B.configurationFiberFinset σ, Configuration.weight W τ) =
    ∫ z, g z ∂(RowBridge.probabilityMeasure W 0 D (B.rowBridgePartition_pos W σ)).map A
  rw [hNum, hDen, hAll, hOne, mul_div_mul_left _ _ hc.ne',
    integral_map hBdd.aemeasurable hg.aestronglyMeasurable,
    integral_fintype _ Integrable.of_finite]
  simp only [Measure.real, RowBridge.probabilityMeasure_singleton, smul_eq_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [ENNReal.toReal_ofReal (RowBridge.mass_nonneg W 0 D x), RowBridge.mass,
    RowBridge.partition, div_mul_eq_mul_div]

set_option maxHeartbeats 1600000 in
theorem integral_rescaledBridge_of_exterior {N m d : ℕ} (B : Resampling.Block N m d) (W : Weights)
    (a v R : ℝ) (g : (B.ExteriorPoint → Fin N) → LineEnsemble.Block m → ℝ)
    (hg : ∀ e, Measurable (g e)) :
    let T (σ : Configuration N) := RowBridge.rescaledArray 0 a v R
      (B.extract (Configuration.pathCoordinatesEquiv N σ))
    let K (σ : Configuration N) := RowBridge.rescaledBridgeLaw W 0
      (B.data (Configuration.pathCoordinatesEquiv N σ)) (B.rowBridgePartition_pos W σ) a v R
    (∫ σ, g (B.configurationExterior σ) (T σ) ∂Configuration.probabilityMeasure W N) =
      ∫ σ, (∫ z, g (B.configurationExterior σ) z ∂(K σ : Measure (LineEnsemble.Block m)))
        ∂Configuration.probabilityMeasure W N := by
  intro T K
  classical
  let p := B.configurationExterior
  let w : Configuration N → ℝ := Configuration.weight W
  let F (e : B.ExteriorPoint → Fin N) (σ : Configuration N) := g e (T σ)
  have hF (σ : Configuration N) :
      (∫ z, g (p σ) z ∂(K σ : Measure (LineEnsemble.Block m))) = Gibbs.fiberWeightedMean p w F (p σ) :=
    (B.fiberWeightedMean_eq_bridgeIntegral W σ a v R (g (p σ)) (hg (p σ))).symm
  change (∫ σ, F (p σ) σ ∂Configuration.probabilityMeasure W N) =
    ∫ σ, (∫ z, g (p σ) z ∂(K σ : Measure (LineEnsemble.Block m))) ∂Configuration.probabilityMeasure W N
  simp_rw [hF]
  unfold Configuration.probabilityMeasure
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  have hMass (σ : Configuration N) : (Configuration.probabilityPMF W N σ).toReal =
      w σ / Configuration.partition N W := by
    rw [Configuration.probabilityPMF, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (σ.probability_pos W).le]
    rfl
  simp only [hMass, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [Gibbs.sum_weighted_fiberMean p w F (fun σ => Configuration.weight_pos W σ)]

end

end SixVertexJams.Resampling.Block
