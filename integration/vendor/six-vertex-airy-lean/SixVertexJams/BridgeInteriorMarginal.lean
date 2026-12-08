import SixVertexJams.BridgeNonintersection
import SixVertexJams.ChamberHeatMarked
import SixVertexJams.DysonBridgeMarginal

/-!
# The actual intermediate law of Brownian bridges conditioned on nonintersection
-/

namespace SixVertexJams.Dyson

open Matrix Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

open SixVertexJams.Brownian

def observeBridgeFamily {n : ℕ} (t : UnitTime) (p : BridgeFamily n) : Fin n → ℝ :=
  fun i => p i t

theorem continuous_observeBridgeFamily {n : ℕ} (t : UnitTime) :
    Continuous (@observeBridgeFamily n t) :=
  continuous_pi fun i => (continuous_eval_const (x := t)).comp (continuous_apply i)

/-- The interior time `(a+1)/(a+b+2)`. -/
def rationalBridgeTime (a b : ℕ) : UnitTime := heatMeshTime (a + b + 2)
  ⟨a + 1, by omega⟩

theorem rationalBridgeTime_pos (a b : ℕ) : 0 < (rationalBridgeTime a b : ℝ) := by
  change 0 < ((a + 1 : ℕ) : ℝ) / ((a + b + 2 : ℕ) : ℝ)
  positivity

theorem rationalBridgeTime_lt_one (a b : ℕ) : (rationalBridgeTime a b : ℝ) < 1 := by
  change ((a + 1 : ℕ) : ℝ) / ((a + b + 2 : ℕ) : ℝ) < 1
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast (show a + 1 < a + b + 2 by omega)

private theorem lintegral_observe_mul_heatWeight {n : ℕ} (x y : Fin n → ℝ)
    (a b k : ℕ) (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    let v := rationalBridgeTime a b
    (∫⁻ p, ENNReal.ofReal (heatMeshWeight ((a + b + 2) * (k + 2)) (bridgeVectorPath p)) *
        g (observeBridgeFamily v p) ∂independentUnitBridges x y) =
      (∫⁻ z, chamberHeat v x z * chamberHeat (1 - v) z y * g z) /
        ENNReal.ofReal (diagonalHeatProduct 1 x y) := by
  dsimp only
  let l := (a + 1) * (k + 2) - 1
  let r := (b + 1) * (k + 2) - 1
  let m := r + 1 + l
  let Δ := 1 / ((m + 1 : ℕ) : ℝ)
  have hl : l + 1 = (a + 1) * (k + 2) := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hr : r + 1 = (b + 1) * (k + 2) := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hM : m + 1 = (a + b + 2) * (k + 2) := by
    calc
      m + 1 = (l + 1) + (r + 1) := by omega
      _ = (a + b + 2) * (k + 2) := by rw [hl, hr]; ring
  have hPos : 0 < m := by dsimp [m]; omega
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hL : ((l + 1 : ℕ) : ℝ) * Δ = (rationalBridgeTime a b : ℝ) := by
    change ((l + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) =
      ((a + 1 : ℕ) : ℝ) / ((a + b + 2 : ℕ) : ℝ)
    rw [hl, hM]
    push_cast
    have h₁ : (a : ℝ) + (b : ℝ) + 2 ≠ 0 := by positivity
    have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  have hR : ((r + 1 : ℕ) : ℝ) * Δ = 1 - (rationalBridgeTime a b : ℝ) := by
    rw [← hL, eq_sub_iff_add_eq]
    have hT : ((m + 1 : ℕ) : ℝ) * Δ = 1 := by dsimp [Δ]; field_simp
    push_cast at hT ⊢
    dsimp [m] at hT
    push_cast at hT
    linarith only [hT]
  have hTime : heatMeshTime (m + 1) (heatChainObservationIndex l r).succ.castSucc =
      rationalBridgeTime a b := by
    apply Subtype.ext
    change ((l + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = _
    simpa only [Δ, mul_one_div] using hL
  have hObs (p : BridgeFamily n) : observeBridgeFamily (rationalBridgeTime a b) p =
      independentBridgeMeshPositions m p (heatChainObservationIndex l r) := by
    funext i
    change p i (rationalBridgeTime a b) =
      p i (heatMeshTime (m + 1) (heatChainObservationIndex l r).succ.castSucc)
    rw [hTime]
  rw [← hM]
  simp only [hObs]
  have hG : Measurable (fun z : Fin m → Fin n → ℝ => g (z (heatChainObservationIndex l r))) :=
    hg.comp (measurable_pi_apply _)
  rw [lintegral_heatMeshWeight_mul hPos x y _ hG, lintegral_chamberHeatChain_observe hΔ l r x y g hg,
    hL, hR]

private theorem tendsto_lintegral_observe_restrict {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (a b : ℕ)
    (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) (hg₁ : ∀ z, g z ≤ 1) :
    Tendsto (fun k => ∫⁻ p, ENNReal.ofReal
        (heatMeshWeight ((a + b + 2) * (k + 2)) (bridgeVectorPath p)) *
      g (observeBridgeFamily (rationalBridgeTime a b) p) ∂independentUnitBridges x y) atTop
      (𝓝 (∫⁻ p in strictlyOrderedBridges n, g (observeBridgeFamily (rationalBridgeTime a b) p)
        ∂independentUnitBridges x y)) := by
  let A := strictlyOrderedBridges n
  let G (p : BridgeFamily n) := g (observeBridgeFamily (rationalBridgeTime a b) p)
  have hA := (isOpen_strictlyOrderedBridges n).measurableSet
  have hG : Measurable G := hg.comp (continuous_observeBridgeFamily _).measurable
  have hIndex : Tendsto (fun k : ℕ => (a + b + 2) * (k + 2)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => k) _ tendsto_id
    intro k
    nlinarith
  change Tendsto (fun k => ∫⁻ p, _ * G p ∂independentUnitBridges x y) _
    (𝓝 (∫⁻ p in A, G p ∂independentUnitBridges x y))
  rw [← lintegral_indicator hA]
  apply tendsto_lintegral_of_dominated_convergence (bound := fun _ => 1)
  · intro k
    exact (measurable_heatMeshWeight_bridgeVectorPath _).ennreal_ofReal.mul hG
  · intro k
    apply ae_of_all
    intro p
    have hΘ : ENNReal.ofReal (heatMeshWeight ((a + b + 2) * (k + 2)) (bridgeVectorPath p)) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (heatMeshWeight_mem_unit _ _).2
    exact (mul_le_mul' hΘ (hg₁ _)).trans_eq (one_mul _)
  · simp
  · filter_upwards [ae_tendsto_heatMeshWeight hx hy] with p hp
    have he : A.indicator G p = A.indicator (fun _ => 1) p * G p := by
      by_cases h : p ∈ A <;> simp [h]
    rw [he]
    exact ENNReal.Tendsto.mul_const (hp.comp hIndex)
      (Or.inr (ne_of_lt ((hg₁ _).trans_lt ENNReal.one_lt_top)))

private theorem lintegral_observe_restrict {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (a b : ℕ)
    (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) (hg₁ : ∀ z, g z ≤ 1) :
    let s := (rationalBridgeTime a b : ℝ)
    (∫⁻ p in strictlyOrderedBridges n, g (observeBridgeFamily (rationalBridgeTime a b) p)
      ∂independentUnitBridges x y) =
      (∫⁻ z, chamberHeat s x z * chamberHeat (1 - s) z y * g z) /
        ENNReal.ofReal (diagonalHeatProduct 1 x y) := by
  dsimp only
  have hlim := tendsto_lintegral_observe_restrict hx hy a b g hg hg₁
  simp_rw [lintegral_observe_mul_heatWeight x y a b _ g hg] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private theorem orderedHeatRatio_mul_normalizedMarginal {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hSum : s + t = 1) {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    ENNReal.ofReal (orderedHeatRatio 1 x y) *
      dysonBridgeMarginalMeasure s t ⟨x, hx.monotone⟩ ⟨y, hy.monotone⟩ E =
      (∫⁻ z in E, chamberHeat s x z * chamberHeat t z y) /
        ENNReal.ofReal (diagonalHeatProduct 1 x y) := by
  have hC := (isOpen_strictChamber n).measurableSet
  have hRatio : 0 ≤ orderedHeatRatio 1 x y :=
    (orderedHeatRatio_mem_unit zero_lt_one hx hy).1
  have hDetX : 0 < (Matrix.vandermonde x).det := det_vandermonde_pos hx
  have hDetY : 0 < (Matrix.vandermonde y).det := det_vandermonde_pos hy
  have hDiag := diagonalHeatProduct_pos zero_lt_one x y
  have hQ : 0 < normalizedHeatKernel (s + t) x y :=
    normalizedHeatKernel_pos_of_monotone (add_pos hs ht) hx.monotone hy.monotone
  unfold dysonBridgeMarginalMeasure
  rw [withDensity_apply _ hE]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hDiag).ne')]
  change (∫⁻ z : (Fin n → ℝ), _ ∂(((volume : Measure (Fin n → ℝ)).restrict (strictChamber n)).restrict E)) = _
  rw [Measure.restrict_restrict hE, Set.inter_comm, ← Measure.restrict_restrict hC, ← lintegral_indicator hC]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ strictChamber n
  · change StrictMono z at hz
    rw [Set.indicator_of_mem (show z ∈ strictChamber n from hz),
      chamberHeat, if_pos ⟨hx, hz⟩, chamberHeat, if_pos ⟨hz, hy⟩,
      ← ENNReal.ofReal_mul (det_heatMatrix_pos hs hx hz).le, ← div_eq_mul_inv,
      ← ENNReal.ofReal_div_of_pos hDiag, ← ENNReal.ofReal_mul hRatio]
    congr 1
    change orderedHeatRatio 1 x y * (
      (normalizedHeatKernel s x z * normalizedHeatKernel t z y * (Matrix.vandermonde z).det ^ 2) /
      normalizedHeatKernel (s + t) x y) =
      ((heatMatrix s x z).det * (heatMatrix t z y).det) / diagonalHeatProduct 1 x y
    have hD := det_heatMatrix_eq_vandermonde one_ne_zero x y
    have hO : orderedHeatRatio 1 x y = (heatMatrix 1 x y).det / diagonalHeatProduct 1 x y := rfl
    rw [hO, hD, det_heatMatrix_eq_vandermonde hs.ne', det_heatMatrix_eq_vandermonde ht.ne', hSum] at *
    field_simp [hQ.ne', hDiag.ne']
  · rw [Set.indicator_of_notMem hz, chamberHeat, if_neg (fun h => hz h.2), zero_mul, zero_mul]

/-- At every rational interior time the actual nonintersecting path law has
the normalized heat-kernel marginal on the chamber. -/
theorem nonintersectingUnitBridgeMeasure_map_rationalTime {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (a b : ℕ) :
    let t := rationalBridgeTime a b
    (nonintersectingUnitBridgeMeasure x y).map (observeBridgeFamily t) =
      dysonBridgeMarginalMeasure t (1 - t) ⟨x, hx.monotone⟩ ⟨y, hy.monotone⟩ := by
  dsimp only
  let t := rationalBridgeTime a b
  let O := @observeBridgeFamily n t
  let A := strictlyOrderedBridges n
  have hO := (continuous_observeBridgeFamily (n := n) t).measurable
  have hA := (isOpen_strictlyOrderedBridges n).measurableSet
  have hΘ : ENNReal.ofReal (orderedHeatRatio 1 x y) ≠ 0 := by
    rw [← independentUnitBridges_nonintersection hx hy]
    exact (independentUnitBridges_nonintersection_pos hx hy).ne'
  have hΘ' : ENNReal.ofReal (orderedHeatRatio 1 x y) ≠ ∞ := ENNReal.ofReal_ne_top
  ext1 E hE
  rw [Measure.map_apply hO hE, nonintersectingUnitBridgeMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hO hE), independentUnitBridges_nonintersection hx hy]
  have hNorm := orderedHeatRatio_mul_normalizedMarginal (s := (t : ℝ)) (t := 1 - (t : ℝ))
    (rationalBridgeTime_pos a b) (sub_pos.mpr (rationalBridgeTime_lt_one a b)) (by ring) hx hy hE
  have hg : Measurable (E.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hE
  have hgb : ∀ z, E.indicator (fun _ => (1 : ℝ≥0∞)) z ≤ 1 := fun z =>
    indicator_le_self' (fun _ _ => zero_le_one) z
  have h := lintegral_observe_restrict hx hy a b (E.indicator fun _ => 1) hg hgb
  have hI : (fun p => E.indicator (fun _ => (1 : ℝ≥0∞)) (O p)) =
      (O ⁻¹' E).indicator (fun _ => 1) := rfl
  have hJ (z : Fin n → ℝ) : chamberHeat t x z * chamberHeat (1 - t) z y *
      E.indicator (fun _ => (1 : ℝ≥0∞)) z =
      E.indicator (fun z => chamberHeat t x z * chamberHeat (1 - t) z y) z := by
    by_cases h : z ∈ E <;> simp [h]
  change (∫⁻ p in A, E.indicator (fun _ => (1 : ℝ≥0∞)) (O p) ∂independentUnitBridges x y) =
      (∫⁻ z, chamberHeat t x z * chamberHeat (1 - t) z y * E.indicator (fun _ => (1 : ℝ≥0∞)) z) / _ at h
  rw [hI, lintegral_indicator (hO hE), Measure.restrict_restrict (hO hE), lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  simp_rw [hJ] at h
  rw [lintegral_indicator hE] at h
  rw [h, ← hNorm, ← mul_assoc, ENNReal.inv_mul_cancel hΘ hΘ', one_mul]

end

end SixVertexJams.Dyson
