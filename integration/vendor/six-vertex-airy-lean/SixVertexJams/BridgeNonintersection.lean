import SixVertexJams.BridgeNonintersectionEvent
import SixVertexJams.ChamberHeatChain

/-!
# Exact nonintersection normalizer for independent Brownian bridges
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

open SixVertexJams.Brownian

def diagonalHeatProduct {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∏ i, heatDensity t (y i - x i)

theorem diagonalHeatProduct_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    0 < diagonalHeatProduct t x y :=
  Finset.prod_pos fun _ _ => heatDensity_pos ht _

private theorem continuous_meshWithEndpoints {E : Type*} [TopologicalSpace E] {m : ℕ}
    (x y : E) (j : Fin (m + 2)) :
    Continuous (fun z : Fin m → E => meshWithEndpoints x y z j) := by
  cases j using Fin.lastCases with
  | last => simpa only [meshWithEndpoints_last] using (continuous_const (y := y) :
      Continuous (fun _ : Fin m → E => y))
  | cast j =>
    cases j using Fin.cases with
    | zero =>
      rw [show (0 : Fin (m + 1)).castSucc = 0 from Fin.ext rfl]
      simpa only [meshWithEndpoints_zero] using (continuous_const (y := x) :
        Continuous (fun _ : Fin m → E => x))
    | succ j =>
      simpa only [meshWithEndpoints_interior] using (continuous_apply j :
        Continuous (fun z : Fin m → E => z j))

private theorem meshWithEndpoints_apply {n m : ℕ} (x y : Fin n → ℝ)
    (z : Fin m → Fin n → ℝ) (j : Fin (m + 2)) (i : Fin n) :
    meshWithEndpoints x y z j i = meshWithEndpoints (x i) (y i) (fun k => z k i) j := by
  cases j using Fin.lastCases with
  | last => simp only [meshWithEndpoints_last]
  | cast j =>
    cases j using Fin.cases with
    | zero => simp only [show (0 : Fin (m + 1)).castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero]
    | succ j => simp only [meshWithEndpoints_interior]

private theorem independentBridgeMeshDensity_eq {n m : ℕ} (x y : Fin n → ℝ)
    (z : Fin m → Fin n → ℝ) :
    independentBridgeMeshDensity x y z =
      (∏ j : Fin (m + 1), diagonalHeatProduct (1 / ((m + 1 : ℕ) : ℝ))
        (meshWithEndpoints x y z j.castSucc) (meshWithEndpoints x y z j.succ)) /
      diagonalHeatProduct 1 x y := by
  unfold independentBridgeMeshDensity bridgeMeshPositionDensity diagonalHeatProduct
  simp only [← meshWithEndpoints_apply, Finset.prod_div_distrib]
  rw [Finset.prod_comm]

private def meshRatio {n m : ℕ} (x y : Fin n → ℝ)
    (z : Fin m → Fin n → ℝ) : ℝ :=
  if ∀ j, StrictMono (meshWithEndpoints x y z j) then
    ∏ j : Fin (m + 1), orderedHeatRatio (1 / ((m + 1 : ℕ) : ℝ))
      (meshWithEndpoints x y z j.castSucc) (meshWithEndpoints x y z j.succ)
  else 0

private theorem measurable_meshRatio {n m : ℕ} (x y : Fin n → ℝ) :
    Measurable (@meshRatio n m x y) := by
  have hC : MeasurableSet {z : Fin m → Fin n → ℝ | ∀ j, StrictMono (meshWithEndpoints x y z j)} := by
    change MeasurableSet {z : Fin m → Fin n → ℝ | ∀ j, meshWithEndpoints x y z j ∈ strictChamber n}
    rw [show {z : Fin m → Fin n → ℝ | ∀ j, meshWithEndpoints x y z j ∈ strictChamber n} =
      ⋂ j, (fun z => meshWithEndpoints x y z j) ⁻¹' strictChamber n by ext z; simp]
    exact MeasurableSet.iInter fun j => (continuous_meshWithEndpoints x y j).measurable
      (isOpen_strictChamber n).measurableSet
  unfold meshRatio
  apply Measurable.ite hC _ measurable_const
  apply Finset.measurable_fun_prod
  intro j _
  unfold orderedHeatRatio
  apply (continuous_heatDet_comp (continuous_meshWithEndpoints x y j.castSucc)
    (continuous_meshWithEndpoints x y j.succ)).measurable.div
  apply Finset.measurable_fun_prod
  intro i _
  apply Continuous.measurable
  have hL := (continuous_apply i).comp (continuous_meshWithEndpoints x y j.castSucc)
  have hR := (continuous_apply i).comp (continuous_meshWithEndpoints x y j.succ)
  unfold heatDensity
  exact continuous_const.mul (Real.continuous_exp.comp (((hR.sub hL).pow 2).neg.div_const _))

private theorem heatMeshWeight_eq_meshRatio {n m : ℕ} (x y : Fin n → ℝ)
    (p : BridgeFamily n) (hx : (fun i => p i unitTimeZero) = x)
    (hy : (fun i => p i unitTimeOne) = y) :
    heatMeshWeight (m + 1) (bridgeVectorPath p) =
      meshRatio x y (independentBridgeMeshPositions m p) := by
  have he (j : Fin (m + 2)) : bridgeVectorPath p (heatMeshTime (m + 1) j) =
      meshWithEndpoints x y (independentBridgeMeshPositions m p) j := by
    cases j using Fin.lastCases with
    | last =>
      rw [meshWithEndpoints_last]
      have ht : heatMeshTime (m + 1) (Fin.last (m + 1)) = unitTimeOne := by
        apply Subtype.ext
        exact div_self (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)
      rw [ht]
      exact hy
    | cast j =>
      cases j using Fin.cases with
      | zero =>
        rw [show (0 : Fin (m + 1)).castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero]
        have ht : heatMeshTime (m + 1) 0 = unitTimeZero := by
          apply Subtype.ext
          simp [heatMeshTime, unitTimeZero]
        rw [ht]
        exact hx
      | succ j =>
        rw [meshWithEndpoints_interior]
        rfl
  unfold heatMeshWeight meshRatio
  simp_rw [he]

private theorem meshRatio_mul_density {n m : ℕ} (x y : Fin n → ℝ) (z : Fin m → Fin n → ℝ) :
    ENNReal.ofReal (independentBridgeMeshDensity x y z) * ENNReal.ofReal (meshRatio x y z) =
      chamberHeatChain (1 / ((m + 1 : ℕ) : ℝ)) x y m z / ENNReal.ofReal (diagonalHeatProduct 1 x y) := by
  let Δ := 1 / ((m + 1 : ℕ) : ℝ)
  have hΔ : 0 < Δ := by positivity
  let a := meshWithEndpoints x y z
  let D (j : Fin (m + 1)) := diagonalHeatProduct Δ (a j.castSucc) (a j.succ)
  let M (j : Fin (m + 1)) := (heatMatrix Δ (a j.castSucc) (a j.succ)).det
  have hD (j : Fin (m + 1)) : 0 < D j := diagonalHeatProduct_pos hΔ _ _
  have hZ := diagonalHeatProduct_pos zero_lt_one x y
  rw [independentBridgeMeshDensity_eq, chamberHeatChain_eq_prod]
  change ENNReal.ofReal ((∏ j, D j) / _) * ENNReal.ofReal (meshRatio x y z) = _
  by_cases h : ∀ j, StrictMono (a j)
  · have hM (j : Fin (m + 1)) : 0 < M j := det_heatMatrix_pos hΔ (h _) (h _)
    have hC (j : Fin (m + 1)) : chamberHeat Δ (a j.castSucc) (a j.succ) = ENNReal.ofReal (M j) :=
      if_pos ⟨h _, h _⟩
    rw [show meshRatio x y z = ∏ j, M j / D j from if_pos h]
    change _ = (∏ j : Fin (m + 1), chamberHeat Δ (a j.castSucc) (a j.succ)) / _
    simp_rw [hC]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (hM j).le), ← ENNReal.ofReal_div_of_pos hZ,
      ← ENNReal.ofReal_mul (div_nonneg (Finset.prod_nonneg fun j _ => (hD j).le) hZ.le),
      Finset.prod_div_distrib]
    congr 1
    field_simp [ne_of_gt (Finset.prod_pos fun j _ => hD j), hZ.ne']
  · rw [show meshRatio x y z = 0 from if_neg h, ENNReal.ofReal_zero, mul_zero]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    have hz : (∏ j : Fin (m + 1), chamberHeat Δ (a j.castSucc) (a j.succ)) = 0 := by
      cases j using Fin.lastCases with
      | last =>
        apply Finset.prod_eq_zero (i := Fin.last m) (Finset.mem_univ _)
        apply if_neg
        exact fun hh => hj (show StrictMono (a _) from hh.2)
      | cast j =>
        apply Finset.prod_eq_zero (i := j) (Finset.mem_univ _)
        exact if_neg (fun hh => hj hh.1)
    rw [hz, ENNReal.zero_div]

/-- The weighted law of the interior mesh is its heat determinant chain
divided by the independent endpoint density. -/
theorem lintegral_heatMeshWeight_mul {n m : ℕ} (hm : 0 < m)
    (x y : Fin n → ℝ) (g : (Fin m → Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (heatMeshWeight (m + 1) (bridgeVectorPath p)) *
        g (independentBridgeMeshPositions m p) ∂independentUnitBridges x y) =
      (∫⁻ z, chamberHeatChain (1 / ((m + 1 : ℕ) : ℝ)) x y m z * g z) /
        ENNReal.ofReal (diagonalHeatProduct 1 x y) := by
  let Δ := 1 / ((m + 1 : ℕ) : ℝ)
  have hEq : (fun p : BridgeFamily n => ENNReal.ofReal (heatMeshWeight (m + 1) (bridgeVectorPath p)) *
      g (independentBridgeMeshPositions m p)) =ᵐ[independentUnitBridges x y]
      fun p => ENNReal.ofReal (meshRatio x y (independentBridgeMeshPositions m p)) *
        g (independentBridgeMeshPositions m p) := by
    filter_upwards [independentUnitBridges_endpoints_ae x y] with p hp
    rw [heatMeshWeight_eq_meshRatio x y p hp.1 hp.2]
  let G (z : Fin m → Fin n → ℝ) := ENNReal.ofReal (meshRatio x y z) * g z
  have hG : Measurable G := (measurable_meshRatio x y).ennreal_ofReal.mul hg
  rw [lintegral_congr_ae hEq, ← lintegral_map hG (measurable_independentBridgeMeshPositions m),
    independentBridgeMeshPositions_law hm, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_independentBridgeMeshDensity x y).ennreal_ofReal.aemeasurable hG.aemeasurable]
  have he (z : Fin m → Fin n → ℝ) :
      ENNReal.ofReal (independentBridgeMeshDensity x y z) * G z =
        (chamberHeatChain Δ x y m z * g z) * (ENNReal.ofReal (diagonalHeatProduct 1 x y))⁻¹ := by
    unfold G
    rw [← mul_assoc, meshRatio_mul_density, div_eq_mul_inv, mul_right_comm]
  simp only [Pi.mul_apply, he]
  have hMeas : Measurable (fun z => chamberHeatChain Δ x y m z * g z) :=
    (measurable_chamberHeatChain measurable_const measurable_const measurable_id).mul hg
  rw [lintegral_mul_const _ hMeas, div_eq_mul_inv]

/-- The determinant likelihood on each equal mesh has the same expectation. -/
theorem lintegral_heatMeshWeight_eq {n m : ℕ} (hm : 0 < m)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    (∫⁻ p, ENNReal.ofReal (heatMeshWeight (m + 1) (bridgeVectorPath p))
      ∂independentUnitBridges x y) = ENNReal.ofReal (orderedHeatRatio 1 x y) := by
  let Δ := 1 / ((m + 1 : ℕ) : ℝ)
  have hΔ : 0 < Δ := by positivity
  have hTotal : ((m + 1 : ℕ) : ℝ) * Δ = 1 := by
    unfold Δ
    field_simp
  have h := lintegral_heatMeshWeight_mul hm x y (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [h, lintegral_chamberHeatChain hΔ, hTotal, chamberHeat, if_pos ⟨hx, hy⟩,
    ← ENNReal.ofReal_div_of_pos (diagonalHeatProduct_pos zero_lt_one x y)]
  rfl

/-- Karlin–McGregor nonintersection probability for independent standard
unit-interval bridges with strictly increasing endpoints. -/
theorem independentUnitBridges_nonintersection {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    independentUnitBridges x y (strictlyOrderedBridges n) = ENNReal.ofReal (orderedHeatRatio 1 x y) := by
  have hlim := (tendsto_lintegral_heatMeshWeight hx hy).comp (tendsto_add_atTop_nat 2)
  rw [show (fun a : ℕ => ∫⁻ p, ENNReal.ofReal (heatMeshWeight a (bridgeVectorPath p))
      ∂independentUnitBridges x y) ∘ (fun m => m + 2) =
      (fun _ => ENNReal.ofReal (orderedHeatRatio 1 x y)) from by
    funext m
    exact lintegral_heatMeshWeight_eq (m := m + 1) (Nat.succ_pos m) hx hy] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem independentUnitBridges_nonintersection_pos {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    0 < independentUnitBridges x y (strictlyOrderedBridges n) := by
  rw [independentUnitBridges_nonintersection hx hy]
  exact ENNReal.ofReal_pos.mpr (div_pos (det_heatMatrix_pos zero_lt_one hx hy)
    (diagonalHeatProduct_pos zero_lt_one x y))

/-- The Brownian path law conditioned on strict nonintersection. -/
def nonintersectingUnitBridgeMeasure {n : ℕ} (x y : Fin n → ℝ) : Measure (BridgeFamily n) :=
  (independentUnitBridges x y (strictlyOrderedBridges n))⁻¹ •
    (independentUnitBridges x y).restrict (strictlyOrderedBridges n)

theorem nonintersectingUnitBridgeMeasure_isProbabilityMeasure {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    IsProbabilityMeasure (nonintersectingUnitBridgeMeasure x y) := by
  constructor
  rw [nonintersectingUnitBridgeMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (independentUnitBridges_nonintersection_pos hx hy).ne'
    (measure_ne_top _ _)

end

end SixVertexJams.Dyson
