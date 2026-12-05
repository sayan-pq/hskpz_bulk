module

public import HalfSpaceKPZ.Polymer.QuenchedBridgeClosed
public import HalfSpaceKPZ.Probability.BrownianBridgeDensity

/-! # The quenched polymer bridge on the closed time interval

The annealed reference is the standard Brownian bridge with the same endpoints.
Its finite densities identify the weighted law on the whole continuous path space. -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

private theorem kernelChain_translateTime (p : ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    (a b : SpaceTime) (t : ℝ) (z : Fin n → SpaceTime) :
    kernelChain p n (a.1,a.2-t) (b.1,b.2-t) (fun i ↦ ((z i).1,(z i).2-t)) =
      kernelChain p n a b z := by
  induction n generalizing a with
  | zero =>
    simp [kernelChain, sub_sub_sub_cancel_right]
  | succ n ih =>
    rw [kernelChain, kernelChain]
    have h : (z 0).2 - t ∈ Ioo (a.2-t) (b.2-t) ↔ (z 0).2 ∈ Ioo a.2 b.2 := by
      simp only [mem_Ioo, sub_lt_sub_iff_right]
    change (if (z 0).2 - t ∈ Ioo (a.2-t) (b.2-t) then
        p ((z 0).2-t-(a.2-t)) a.1 (z 0).1 *
          kernelChain p n ((z 0).1,(z 0).2-t) (b.1,b.2-t)
            (fun i ↦ ((z i.succ).1,(z i.succ).2-t))
      else 0) = _
    rw [if_congr h rfl rfl, sub_sub_sub_cancel_right]
    have hTail := ih (z 0) (z ∘ Fin.succ)
    change kernelChain p n ((z 0).1,(z 0).2-t) (b.1,b.2-t)
      (fun i ↦ ((z i.succ).1,(z i.succ).2-t)) = _ at hTail
    rw [hTail]

/-- Restrict a usual Brownian bridge, with the time origin at the left
endpoint, to the fixed closed observation interval. -/
@[expose] def brownianClosedBridge (a b : SpaceTime) (p : C(ℝ≥0, ℝ)) :
    C(Icc a.2 b.2, ℝ) where
  toFun t := brownianBridgePath (b.2-a.2).toNNReal a.1 b.1 p (t.val-a.2).toNNReal
  continuous_toFun :=
    (brownianBridgePath (b.2-a.2).toNNReal a.1 b.1 p).continuous.comp
      (continuous_real_toNNReal.comp (continuous_subtypeVal.sub continuous_const))

theorem measurable_brownianClosedBridge (a b : SpaceTime) : Measurable (brownianClosedBridge a b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval ((t.val-a.2).toNNReal)).comp
    (measurable_brownianBridgePath (b.2-a.2).toNNReal a.1 b.1)

/-- The continuous Brownian bridge with arbitrary starting time has the
full-space heat-kernel bridge finite-dimensional laws. -/
theorem map_brownianClosedBridge_positions (a b : SpaceTime) (hab : a.2 < b.2)
    {n : ℕ} (τ : Fin n → Ioo a.2 b.2) (hτ : StrictMono τ) :
    brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ fun i ↦
      brownianClosedBridge a b p (bridgeInteriorTime (τ i))) =
      bridgeSkeletonLaw (p := fullChainKernel) a b (Subtype.val ∘ τ) := by
  let T := (b.2-a.2).toNNReal
  let u (i : Fin n) := ((τ i).val-a.2).toNNReal
  have ht : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  have hu (i : Fin n) : (u i : ℝ) = (τ i).val-a.2 :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (τ i).property.1.le)
  have hT : (T : ℝ) = b.2-a.2 := Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)
  have hbetween (i : Fin n) : u i ∈ Ioo 0 T := by
    constructor
    · exact Real.toNNReal_pos.mpr (sub_pos.mpr (τ i).property.1)
    · change (u i : ℝ) < (T : ℝ)
      rw [hu, hT]
      exact sub_lt_sub_right (τ i).property.2 _
  have hstrict : StrictMono u := by
    intro i j hij
    change (u i : ℝ) < (u j : ℝ)
    rw [hu,hu]
    exact sub_lt_sub_right (show (τ i : ℝ) < (τ j : ℝ) from hτ hij) _
  calc
    _ = bridgeSkeletonLaw (p := fullChainKernel) (a.1,0) (b.1,T) (fun i ↦ (u i : ℝ)) :=
      map_brownianBridge_positions T ht a.1 b.1 u hstrict hbetween
    _ = _ := by
      simp only [bridgeSkeletonLaw]
      congr 1
      funext z
      simp only [bridgePositionDensity, hu, hT, Function.comp_apply]
      rw [show (0 : ℝ) = a.2-a.2 by ring,
        kernelChain_translateTime fullChainKernel n a b a.2 (fun i ↦ (z i,(τ i).val))]
      simp [fullChainKernel]

/-- The path law of the continuous Brownian bridge with fixed endpoints. -/
@[expose] def brownianClosedBridgeLaw (a b : SpaceTime) :
    Measure C(Icc a.2 b.2, ℝ) := brownianPathLaw.map (brownianClosedBridge a b)

instance (a b : SpaceTime) : IsProbabilityMeasure (brownianClosedBridgeLaw a b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_brownianClosedBridge a b).aemeasurable).mpr inferInstance

theorem isProjectiveLimit_brownianClosedBridgeLaw (a b : SpaceTime) (hab : a.2 < b.2) :
    IsProjectiveLimit (α := fun _ : Ioo a.2 b.2 ↦ ℝ)
      ((brownianClosedBridgeLaw a b).map (fun f u ↦ f (bridgeInteriorTime u)))
      (bridgeFiniteLaw fullChainKernel a b Subtype.val) := by
  let I := Ioo a.2 b.2
  let G (f : C(Icc a.2 b.2, ℝ)) (u : I) := f (bridgeInteriorTime u)
  have hG : Measurable G := Measurable.of_eval fun u ↦ ContinuousMap.measurable_eval _
  intro J
  let e : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let σ (i : Fin J.card) : I := (e i).val
  have hσ : StrictMono σ := e.strictMono
  let F (p : C(ℝ≥0,ℝ)) (i : Fin J.card) :=
    brownianClosedBridge a b p (bridgeInteriorTime (σ i))
  have hF : Measurable F := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval _).comp (measurable_brownianClosedBridge a b)
  have hEq : J.restrict (π := fun _ : I ↦ ℝ) ∘ G ∘ brownianClosedBridge a b =
      bridgeCoordinates J ∘ F := by
    funext p j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ ℝ) e.toEquiv (F p) i).symm
  change (((brownianPathLaw.map (brownianClosedBridge a b)).map G).map
    (J.restrict (π := fun _ : I ↦ ℝ))) = _
  rw [Measure.map_map hG (measurable_brownianClosedBridge a b), Measure.map_map J.measurable_restrict
    (hG.comp (measurable_brownianClosedBridge a b)), hEq,
    ← Measure.map_map (bridgeCoordinates J).measurable hF, map_brownianClosedBridge_positions a b hab σ hσ]
  rfl

/-- The continuum directed polymer bridge on the closed time interval.
The partition-weighted law of the entire path is the Brownian bridge law
multiplied by the free endpoint heat kernel. -/
theorem exists_quenchedContinuousBridge
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel)) (a b : SpaceTime) (hab : a.2 < b.2) :
    ∃ L : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ), IsMarkovKernel L ∧
      (bridgeWeightedNoise Z a b).bind L = heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b ∧
      ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
        (L ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
          quenchedBridgeSkeletonLaw Z ω a b (Subtype.val ∘ τ) :=
  exists_quenchedContinuousBridge_of_reference Z hZ a b hab (brownianClosedBridgeLaw a b)
    (isProjectiveLimit_brownianClosedBridgeLaw a b hab)

end HalfSpaceKPZ
