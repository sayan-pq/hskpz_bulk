import AHMeasureCompat
import AggarwalHuang.DysonOrnsteinUhlenbeck

/-!
# Stationary snapshots of the Hermitian bridge

Each interior slice has the same chamber law after standardizing by
its bridge standard deviation. The inverse log-odds scale realizes
every real Ornstein–Uhlenbeck time in the pinned bridge.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction

noncomputable section

def observeStationaryDysonBridge {n : ℕ} (t : UnitTime) (p : BridgeFamily n) :
    Fin n → ℝ :=
  fun j => (bridgeStationaryScale t)⁻¹*observeBridgeFamily t p j

theorem continuous_observeStationaryDysonBridge {n : ℕ} (t : UnitTime) :
    Continuous (observeStationaryDysonBridge (n := n) t) := by
  unfold observeStationaryDysonBridge
  exact continuous_pi fun j => continuous_const.mul
    ((continuous_apply j).comp (continuous_observeBridgeFamily t))

theorem integral_hermitianBridge_stationary_snapshot {n : ℕ} {t : UnitTime}
    (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p, g (observeStationaryDysonBridge t p) ∂hermitianBridgeFamilyMeasure n) =
      ∫ z, g z ∂dysonMotionMeasure 1 (zeroChamberPoint n) := by
  let H (y : Fin n → ℝ) (j : Fin n) := (bridgeStationaryScale t)⁻¹*y j
  have hH : Continuous H := continuous_pi fun j => continuous_const.mul (continuous_apply j)
  let g' := g.compContinuous ⟨H,hH⟩
  have hst : unitTimeZero < t := ht.1
  have h := integral_hermitianBridgeFamily_product_suffix hst ht.2
    (1 : BridgeFamily n →ᵇ ℝ) g'
  let v := bridgeOneStepVariance unitTimeZero t
  let c := bridgeOneStepScale unitTimeZero t
  let p₀ := zeroChamberPoint n
  let Z (p : BridgeFamily n) := scaleChamberPoint c (bridgeOneStepScale_nonneg _ _)
    (orderedVector (observeBridgeFamily unitTimeZero p))
  change (∫ p, 1 * g (observeStationaryDysonBridge t p) ∂hermitianBridgeFamilyMeasure n) =
    ∫ p, 1 * (∫ z, g (H z) ∂dysonMotionMeasure v (Z p)) ∂hermitianBridgeFamilyMeasure n at h
  simp only [one_mul] at h
  rw [h]
  have hZ : ∀ᵐ p ∂hermitianBridgeFamilyMeasure n, Z p = p₀ := by
    filter_upwards [hermitianBridgeFamilyMeasure_endpoints_ae n] with p hp
    have hOp : orderedVector (observeBridgeFamily unitTimeZero p) = p₀ := by
      rw [hp.1]
      exact orderedVector_eq_of_monotone _ p₀.property
    unfold Z
    rw [hOp]
    apply Subtype.ext
    funext j
    exact mul_zero c
  rw [integral_congr_ae (hZ.mono (fun p hp => by dsimp only; rw [hp]) :
    (fun p => ∫ z, g (H z) ∂dysonMotionMeasure v (Z p)) =ᵐ[hermitianBridgeFamilyMeasure n]
    fun _ => ∫ z, g (H z) ∂dysonMotionMeasure v p₀)]
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  rw [← integral_map hH.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  have hS := bridgeStationaryScale_pos ht
  have hv : 0 < v := bridgeOneStepVariance_pos hst ht.2
  have hV : v = (bridgeStationaryScale t)^2 := by
    rw [bridgeStationaryScale_sq]
    simp [v,bridgeOneStepVariance,unitTimeZero]
  have hM := dysonMotionMeasure_map_mul (inv_pos.mpr hS) hv p₀
  have hE : (bridgeStationaryScale t)⁻¹^2*v = 1 := by
    rw [hV,← mul_pow,inv_mul_cancel₀ hS.ne',one_pow]
  have hP : scaleChamberPoint (bridgeStationaryScale t)⁻¹ (inv_pos.mpr hS).le p₀ = p₀ := by
    apply Subtype.ext
    funext j
    exact mul_zero _
  rw [hE,hP] at hM
  rw [show (dysonMotionMeasure v p₀).map H = _ from hM]

/-- Half-log-odds time reaches all of the real line. -/
def bridgeUnitTimeOfStationary (s : ℝ) : UnitTime :=
  ⟨Real.exp (2*s)/(1+Real.exp (2*s)),
    div_nonneg (Real.exp_nonneg _) (by positivity),
    (div_le_one (by positivity : 0 < 1+Real.exp (2*s))).mpr (by linarith)⟩

theorem bridgeUnitTimeOfStationary_interior (s : ℝ) :
    (bridgeUnitTimeOfStationary s : ℝ) ∈ Ioo (0:ℝ) 1 := by
  change 0 < Real.exp (2*s)/(1+Real.exp (2*s)) ∧
    Real.exp (2*s)/(1+Real.exp (2*s)) < 1
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

@[simp]
theorem bridgeStationaryTime_bridgeUnitTimeOfStationary (s : ℝ) :
    bridgeStationaryTime (bridgeUnitTimeOfStationary s) = s := by
  change Real.log ((Real.exp (2*s)/(1+Real.exp (2*s))) /
    (1-Real.exp (2*s)/(1+Real.exp (2*s))))/2 = s
  have h : 0 < 1+Real.exp (2*s) := by positivity
  have hE : 1-Real.exp (2*s)/(1+Real.exp (2*s)) = (1+Real.exp (2*s))⁻¹ := by
    field_simp [h.ne']
    ring
  rw [hE,div_inv_eq_mul,div_mul_cancel₀ _ h.ne',Real.log_exp]
  ring

theorem strictMono_bridgeUnitTimeOfStationary : StrictMono bridgeUnitTimeOfStationary := by
  intro s t hst
  have h : Real.exp (2*s) < Real.exp (2*t) := Real.exp_lt_exp.mpr (by linarith)
  change Real.exp (2*s)/(1+Real.exp (2*s)) < Real.exp (2*t)/(1+Real.exp (2*t))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h]

end

end AggarwalHuang
