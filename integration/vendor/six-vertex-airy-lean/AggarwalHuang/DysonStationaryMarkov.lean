import AggarwalHuang.DysonStationarySnapshot
import SixVertexJams.BridgeKernelUniqueness

/-!
# Finite-time integration for the stationary Dyson process

A bounded continuous tensor test of the normalized Hermitian bridge
can be evaluated recursively with the stationary OU transition.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction

noncomputable section

private theorem variance_ou_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1-ρ^2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)

def dysonOUTransitionLaw {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (x : Fin n → ℝ) :
    ProbabilityMeasure (Fin n → ℝ) :=
  dysonMotionLaw (variance_ou_pos hρ)
    (scaleChamberPoint (max 0 ρ) (le_max_left _ _) (orderedVector x))

theorem continuous_dysonOUTransitionLaw {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) :
    Continuous (dysonOUTransitionLaw (n := n) hρ) :=
  (continuous_dysonMotionLaw (variance_ou_pos hρ)).comp
    ((continuous_scaleChamberPoint _ _).comp continuous_orderedVector)

def dysonOUTransitionTest {n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (Fin n → ℝ) →ᵇ ℝ :=
  bridgeTransitionTest (dysonOUTransitionLaw hρ) (continuous_dysonOUTransitionLaw hρ) g

theorem bridgeStationaryCorrelation_abs_lt_one {s t : UnitTime} (hst : s<t)
    (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    |bridgeStationaryCorrelation s t| < 1 := by
  apply (sq_lt_one_iff_abs_lt_one _).mp
  have hv := div_pos (bridgeOneStepVariance_pos hst ht.2)
    (sq_pos_of_pos (bridgeStationaryScale_pos ht))
  rw [bridgeStationaryVariance_eq hs ht] at hv
  exact sub_pos.mp hv

private theorem boundedContinuous_prod_apply {Ω ι : Type*} [TopologicalSpace Ω]
    (S : Finset ι) (f : ι → Ω →ᵇ ℝ) (x : Ω) :
    (∏ i ∈ S, f i) x = ∏ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S hS ih =>
    rw [Finset.prod_insert hS,Finset.prod_insert hS]
    change f a x * (∏ i ∈ S, f i) x = _
    rw [ih]

/-- A bounded continuous test of the earlier normalized observations
may be multiplied into the adapted stationary OU transition. -/
theorem integral_stationaryDysonBridge_extend_history {n : ℕ} {ι : Type*}
    {s t : UnitTime} (hst : s < t) (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1)
    (u : ι → UnitTime) (hu : ∀ i, u i ≤ s)
    (f : (ι → Fin n → ℝ) →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p, f (fun i => observeStationaryDysonBridge (u i) p) *
      g (observeStationaryDysonBridge t p) ∂hermitianBridgeFamilyMeasure n) =
    ∫ p, f (fun i => observeStationaryDysonBridge (u i) p) *
      dysonOUTransitionTest (bridgeStationaryCorrelation_abs_lt_one hst hs ht) g
        (observeStationaryDysonBridge s p) ∂hermitianBridgeFamilyMeasure n := by
  let X (p : BridgeFamily n) (i : ι) (j : Fin n) :=
    (bridgeStationaryScale (u i))⁻¹ * observeBridgeFamily (bridgePrefixTime s (u i) (hu i)) p j
  have hX : Continuous X := continuous_pi fun i => continuous_pi fun j => continuous_const.mul
    ((continuous_apply j).comp (continuous_observeBridgeFamily _))
  let ψ := f.compContinuous ⟨X,hX⟩
  have hRecover (p : BridgeFamily n) :
      ψ (bridgeFamilyLeft s p) = f (fun i => observeStationaryDysonBridge (u i) p) := by
    change f (X (bridgeFamilyLeft s p)) = _
    congr 1
    funext i j
    unfold X observeStationaryDysonBridge
    congr 1
    exact bridgePrefix_apply_recover s (u i) (hu i) (p j)
  have hTrans := integral_hermitianBridge_stationary_transition hst hs ht ψ g
  simp_rw [hRecover] at hTrans
  refine hTrans.trans ?_
  apply integral_congr_ae
  filter_upwards [hermitianBridgeFamilyMeasure_ordered_ae n] with p hp
  have hP : Monotone (observeStationaryDysonBridge s p) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (hp s hab)
      (inv_nonneg.mpr (bridgeStationaryScale_pos hs).le)
  have hV :
      orderedVector (observeStationaryDysonBridge s p) =
        scaleChamberPoint (bridgeStationaryScale s)⁻¹
          (inv_nonneg.mpr (bridgeStationaryScale_pos hs).le)
          (orderedVector (observeBridgeFamily s p)) := by
    rw [orderedVector_eq_of_monotone _ hP,orderedVector_eq_of_monotone _ (hp s)]
    rfl
  change _ * (∫ z, g z ∂dysonOUTransition (bridgeStationaryCorrelation s t) _) =
    _ * (∫ z, g z ∂dysonOUTransition (bridgeStationaryCorrelation s t)
      (orderedVector (observeStationaryDysonBridge s p)))
  rw [hV]

/-- The stationary OU transition tested against a product of functions
of earlier observations. -/
theorem integral_stationaryDysonBridge_extend_tensor {n : ℕ} {ι : Type*} [Fintype ι]
    {s t : UnitTime} (hst : s < t) (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1)
    (u : ι → UnitTime) (hu : ∀ i, u i ≤ s)
    (f : ι → (Fin n → ℝ) →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p, (∏ i, f i (observeStationaryDysonBridge (u i) p)) *
      g (observeStationaryDysonBridge t p) ∂hermitianBridgeFamilyMeasure n) =
    ∫ p, (∏ i, f i (observeStationaryDysonBridge (u i) p)) *
      dysonOUTransitionTest (bridgeStationaryCorrelation_abs_lt_one hst hs ht) g
        (observeStationaryDysonBridge s p) ∂hermitianBridgeFamilyMeasure n := by
  let F : (ι → Fin n → ℝ) →ᵇ ℝ := ∏ i, (f i).compContinuous ⟨_,continuous_apply i⟩
  have hF (z : ι → Fin n → ℝ) : F z = ∏ i, f i (z i) := by
    unfold F
    rw [boundedContinuous_prod_apply]
    rfl
  simpa only [hF] using integral_stationaryDysonBridge_extend_history hst hs ht u hu F g

end

end AggarwalHuang
