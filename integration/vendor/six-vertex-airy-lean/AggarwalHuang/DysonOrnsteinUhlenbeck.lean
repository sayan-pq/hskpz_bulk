import AggarwalHuang.HermiteOrnsteinUhlenbeck
import SixVertexJams.HermitianDysonBridge

/-!
# Stationary coordinates for the pinned Dyson ensemble

Divide by the scalar bridge standard deviation and use half the log
odds as the time coordinate. The pinned transition then becomes the
Dyson transform of the stationary scalar Ornstein–Uhlenbeck transition.
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction

noncomputable section

def bridgeStationaryTime (t : UnitTime) : ℝ :=
  Real.log ((t:ℝ)/(1-(t:ℝ)))/2

def bridgeStationaryScale (t : UnitTime) : ℝ :=
  Real.sqrt ((t:ℝ)*(1-(t:ℝ)))

theorem bridgeStationaryScale_pos {t : UnitTime} (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    0 < bridgeStationaryScale t := Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))

theorem bridgeStationaryScale_sq (t : UnitTime) :
    (bridgeStationaryScale t)^2 = (t:ℝ)*(1-(t:ℝ)) :=
  Real.sq_sqrt (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))

def bridgeStationaryCorrelation (s t : UnitTime) : ℝ :=
  bridgeOneStepScale s t * bridgeStationaryScale s / bridgeStationaryScale t

theorem bridgeStationaryCorrelation_pos {s t : UnitTime}
    (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    0 < bridgeStationaryCorrelation s t :=
  div_pos (mul_pos (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hs.2))
    (bridgeStationaryScale_pos hs)) (bridgeStationaryScale_pos ht)

theorem bridgeStationaryVariance_eq {s t : UnitTime}
    (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    bridgeOneStepVariance s t / (bridgeStationaryScale t)^2 =
      1 - (bridgeStationaryCorrelation s t)^2 := by
  rw [bridgeStationaryCorrelation,div_pow,mul_pow,
    bridgeStationaryScale_sq s,bridgeStationaryScale_sq t]
  unfold bridgeOneStepVariance bridgeOneStepScale
  field_simp [ne_of_gt ht.1,ne_of_gt (sub_pos.mpr ht.2),ne_of_gt (sub_pos.mpr hs.2)]
  ring

theorem bridgeStationaryCorrelation_eq_exp {s t : UnitTime}
    (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    bridgeStationaryCorrelation s t = Real.exp (-(bridgeStationaryTime t-bridgeStationaryTime s)) := by
  have hsD := sub_pos.mpr hs.2
  have htD := sub_pos.mpr ht.2
  have hsR : 0 < (s:ℝ)/(1-(s:ℝ)) := div_pos hs.1 hsD
  have htR : 0 < (t:ℝ)/(1-(t:ℝ)) := div_pos ht.1 htD
  have hq : (bridgeStationaryCorrelation s t)^2 =
      ((s:ℝ)/(1-(s:ℝ))) / ((t:ℝ)/(1-(t:ℝ))) := by
    rw [bridgeStationaryCorrelation,div_pow,mul_pow,
      bridgeStationaryScale_sq s,bridgeStationaryScale_sq t]
    unfold bridgeOneStepScale
    field_simp [hsD.ne',htD.ne',ne_of_gt ht.1]
  have hlog : 2 * (-(bridgeStationaryTime t-bridgeStationaryTime s)) =
      Real.log (((s:ℝ)/(1-(s:ℝ))) / ((t:ℝ)/(1-(t:ℝ)))) := by
    rw [Real.log_div hsR.ne' htR.ne']
    unfold bridgeStationaryTime
    ring
  apply (sq_eq_sq₀ (bridgeStationaryCorrelation_pos hs ht).le (Real.exp_nonneg _)).mp
  rw [hq, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [hlog, Real.exp_log (div_pos hsR htR)]

/-- The normalized chamber transition under a scalar OU correlation. -/
def dysonOUTransition {n : ℕ} (ρ : ℝ) (x : closedChamber n) : Measure (Fin n → ℝ) :=
  dysonMotionMeasure (1-ρ^2)
    (scaleChamberPoint (max 0 ρ) (le_max_left _ _) x)

theorem chamberHeatDensity_ou_eq_det {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    chamberHeatDensity (1-ρ^2) (fun i => ρ*x i) y =
      (Matrix.of (fun i j => heatDensity (1-ρ^2) (y j-ρ*x i))).det *
        (vandermonde y).det /
      ((vandermonde x).det * ∏ j : Fin n, ρ^j.val) := by
  have hx' : StrictMono (fun i => ρ*x i) := fun _ _ h =>
    mul_lt_mul_of_pos_left (hx h) hρ
  have hv : 0 < 1-ρ^2 := by nlinarith only [hρ,hρ',mul_pos hρ (sub_pos.mpr hρ')]
  have hY := det_vandermonde_ne_zero_iff.mpr hy.injective
  unfold chamberHeatDensity
  rw [normalizedHeatKernel_eq_det_div hv.ne' hx' hy,determinant_vandermonde_scale]
  change (heatMatrix (1-ρ^2) (fun i => ρ*x i) y).det /
      (((vandermonde x).det * ∏ j : Fin n, ρ^j.val) * (vandermonde y).det) *
      (vandermonde y).det^2 =
     (heatMatrix (1-ρ^2) (fun i => ρ*x i) y).det * (vandermonde y).det /
        ((vandermonde x).det * ∏ j : Fin n, ρ^j.val)
  rw [div_mul_eq_mul_div,← div_div]
  field_simp [hY,det_vandermonde_ne_zero_iff.mpr hx.injective,
    (Finset.prod_pos (fun (j : Fin n) _ => pow_pos hρ j.val)).ne']

/-- Pushing a physical pinned transition forward by the terminal
standard deviation gives exactly the OU chamber transition. -/
theorem stationaryBridgeTransition_eq_dysonOU {n : ℕ} {s t : UnitTime} (hst : s < t)
    (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) (x : closedChamber n) :
    (dysonMotionMeasure (bridgeOneStepVariance s t)
      (scaleChamberPoint (bridgeOneStepScale s t) (bridgeOneStepScale_nonneg s t) x)).map
      (fun y j => (bridgeStationaryScale t)⁻¹*y j) =
    dysonOUTransition (bridgeStationaryCorrelation s t)
      (scaleChamberPoint (bridgeStationaryScale s)⁻¹
        (inv_nonneg.mpr (bridgeStationaryScale_pos hs).le) x) := by
  have hv := bridgeOneStepVariance_pos hst ht.2
  have hsD := bridgeStationaryScale_pos hs
  have htD := bridgeStationaryScale_pos ht
  rw [dysonMotionMeasure_map_mul (inv_pos.mpr htD) hv]
  have hVar : ((bridgeStationaryScale t)⁻¹)^2*bridgeOneStepVariance s t =
      1 - (bridgeStationaryCorrelation s t)^2 := by
    rw [← bridgeStationaryVariance_eq hs ht,inv_pow,div_eq_mul_inv,mul_comm]
  unfold dysonOUTransition
  rw [hVar]
  congr 1
  apply Subtype.ext
  funext i
  simp only [scaleChamberPoint,max_eq_right (bridgeStationaryCorrelation_pos hs ht).le]
  unfold bridgeStationaryCorrelation
  field_simp [hsD.ne',htD.ne']

set_option maxHeartbeats 800000 in
/-- The bridge edge can be tested at arbitrary interior times using the
normalized Dyson OU transition. -/
theorem integral_hermitianBridge_stationary_transition {n : ℕ} {s t : UnitTime}
    (hst : s < t) (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1)
    (ψ : BridgeFamily n →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p, ψ (bridgeFamilyLeft s p) *
      g (fun j => (bridgeStationaryScale t)⁻¹ * observeBridgeFamily t p j)
      ∂hermitianBridgeFamilyMeasure n) =
    ∫ p, ψ (bridgeFamilyLeft s p) * (∫ z, g z ∂dysonOUTransition
      (bridgeStationaryCorrelation s t)
      (scaleChamberPoint (bridgeStationaryScale s)⁻¹
        (inv_nonneg.mpr (bridgeStationaryScale_pos hs).le)
        (orderedVector (observeBridgeFamily s p)))) ∂hermitianBridgeFamilyMeasure n := by
  let G (y : Fin n → ℝ) (j : Fin n) := (bridgeStationaryScale t)⁻¹*y j
  have hG : Continuous G := continuous_pi fun j => continuous_const.mul (continuous_apply j)
  let g' : (Fin n → ℝ) →ᵇ ℝ := g.compContinuous ⟨G, hG⟩
  let P := hermitianBridgeFamilyMeasure n
  let V := bridgeOneStepVariance s t
  let X (p : BridgeFamily n) : closedChamber n := orderedVector (observeBridgeFamily s p)
  let X' (p : BridgeFamily n) : closedChamber n :=
    scaleChamberPoint (bridgeOneStepScale s t) (bridgeOneStepScale_nonneg s t) (X p)
  let Y (p : BridgeFamily n) : closedChamber n :=
    scaleChamberPoint (bridgeStationaryScale s)⁻¹
      (inv_nonneg.mpr (bridgeStationaryScale_pos hs).le) (X p)
  have h (p : BridgeFamily n) :
      (∫ y, g' y ∂dysonMotionMeasure V (X' p)) =
        ∫ y, g y ∂dysonOUTransition (bridgeStationaryCorrelation s t) (Y p) := by
    have hMap : (dysonMotionMeasure V (X' p)).map G =
        dysonOUTransition (bridgeStationaryCorrelation s t) (Y p) :=
      stationaryBridgeTransition_eq_dysonOU hst hs ht (X p)
    rw [← hMap, integral_map hG.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  have hSuffix := integral_hermitianBridgeFamily_product_suffix hst ht.2 ψ g'
  change (∫ p, ψ (bridgeFamilyLeft s p) * g' (observeBridgeFamily t p) ∂P) =
    (∫ p, ψ (bridgeFamilyLeft s p) * (∫ y, g' y ∂dysonMotionMeasure V (X' p)) ∂P) at hSuffix
  refine hSuffix.trans (integral_congr_ae (ae_of_all P fun p => ?_))
  exact congrArg (fun r => ψ (bridgeFamilyLeft s p) * r) (h p)

end

end AggarwalHuang
