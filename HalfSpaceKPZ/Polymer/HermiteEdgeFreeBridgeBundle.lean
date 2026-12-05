module

public import HalfSpaceKPZ.Polymer.HermiteEdgeFreeBridgeLimit
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Independent free Hermite bridge bundles on a common Brownian driver -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A finite block of independent Brownian drivers. -/
@[expose] def brownianBridgeDriverLaw (k : ℕ) : Measure (Fin k → C(ℝ≥0,ℝ)) :=
  Measure.pi fun _ ↦ brownianPathLaw

instance (k : ℕ) : IsProbabilityMeasure (brownianBridgeDriverLaw k) := by
  unfold brownianBridgeDriverLaw
  infer_instance

/-- Free parabolic OU bridges using independent driver coordinates and a
single clock scale, with all supplied endpoints already parabolically shifted. -/
@[expose] def ouEdgeParabolicBridgeBundle {k : ℕ} (a : ℝ) (D : ℝ≥0) (b : ℝ)
    (x y : Fin k → ℝ) (p : Fin k → C(ℝ≥0,ℝ)) (i : Fin k) : C(Icc (0:ℝ) (D:ℝ),ℝ) :=
  ouEdgeParabolicBridgePath a D b (x i+a^2) (y i+(a+(D:ℝ))^2) (p i)

/-- Joint continuity on all finitely many bridges, including their common
scale parameter and the independent driver paths. -/
theorem continuous_ouEdgeParabolicBridgeBundle {k : ℕ} (a : ℝ) {D : ℝ≥0} (hD : 0 < D) :
    Continuous (fun z : (ℝ × (Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → C(ℝ≥0,ℝ)) ↦
      ouEdgeParabolicBridgeBundle a D z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  apply continuous_pi
  intro i
  let X := (ℝ × (Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → C(ℝ≥0,ℝ))
  let e (z : X) : (ℝ × ℝ × ℝ) × C(ℝ≥0,ℝ) :=
    ((z.1.1,z.1.2.1 i+a^2,z.1.2.2 i+(a+(D:ℝ))^2),z.2 i)
  have he : Continuous e := by unfold e X; fun_prop
  exact (continuous_ouEdgeParabolicBridgePath a hD).comp he

theorem measurable_ouEdgeParabolicBridgeBundle {k : ℕ} (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    (b : ℝ) (x y : Fin k → ℝ) : Measurable (ouEdgeParabolicBridgeBundle a D b x y) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_ouEdgeParabolicBridgePath a hD b _ _).comp (measurable_pi_apply i)

theorem ouEdgeParabolicBridgeBundle_zero {k : ℕ} (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    (x y : Fin k → ℝ) (p : Fin k → C(ℝ≥0,ℝ)) :
    ouEdgeParabolicBridgeBundle a D 0 x y p = fun i ↦ varianceTwoBrownianBridgePath D (x i) (y i) (p i) := by
  funext i
  rw [ouEdgeParabolicBridgeBundle,ouEdgeParabolicBridgePath_zero a hD,add_sub_cancel_right,add_sub_cancel_right]

/-- The independent exact finite Hermite bridge bundle is obtained by
applying the common-driver map to the product Brownian law. -/
theorem map_ouEdgeParabolicBridgeBundle_hermite {k : ℕ} (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    (n : ℕ) (x y : Fin k → ℝ) :
    (brownianBridgeDriverLaw k).map
        (ouEdgeParabolicBridgeBundle a D (hermiteSoftEdgeTimeMesh (n+1)) x y) =
      Measure.pi (fun i ↦ brownianPathLaw.map (hermiteEdgeFreeParabolicBridgePath a D n (x i) (y i))) := by
  let b := hermiteSoftEdgeTimeMesh (n+1)
  let F (i : Fin k) := ouEdgeParabolicBridgePath a D b (x i+a^2) (y i+(a+(D:ℝ))^2)
  have mF (i : Fin k) : Measurable (F i) := measurable_ouEdgeParabolicBridgePath a hD b _ _
  let (i : Fin k) : IsProbabilityMeasure (brownianPathLaw.map (F i)) :=
    (Measure.isProbabilityMeasure_map_iff (mF i).aemeasurable).mpr inferInstance
  have hm := Measure.pi_map_pi (μ := fun _ : Fin k ↦ brownianPathLaw) (f := F)
    (fun i ↦ (mF i).aemeasurable)
  change (brownianBridgeDriverLaw k).map (fun p i ↦ F i (p i)) = _
  rw [brownianBridgeDriverLaw,hm]
  congr 1
  funext i
  exact (map_hermiteEdgeFreeParabolicBridgePath_eq_coupled a hD n (x i) (y i)).symm

/-- On every realization of the finite Brownian driver family, short OU
bridges with converging endpoints converge jointly as continuous paths. -/
theorem tendsto_ouEdgeParabolicBridgeBundle {k : ℕ} (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    {b : ℕ → ℝ} {x y : ℕ → Fin k → ℝ} {x₀ y₀ : Fin k → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (p : Fin k → C(ℝ≥0,ℝ)) :
    Tendsto (fun n ↦ ouEdgeParabolicBridgeBundle a D (b n) (x n) (y n) p) atTop
      (𝓝 (fun i ↦ varianceTwoBrownianBridgePath D (x₀ i) (y₀ i) (p i))) := by
  let q (n : ℕ) : (ℝ × (Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → C(ℝ≥0,ℝ)) := ((b n,x n,y n),p)
  let q₀ : (ℝ × (Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → C(ℝ≥0,ℝ)) := ((0,x₀,y₀),p)
  have hq : Tendsto q atTop (𝓝 q₀) :=
    (hb.prodMk_nhds (hx.prodMk_nhds hy)).prodMk_nhds tendsto_const_nhds
  have hc := ((continuous_ouEdgeParabolicBridgeBundle a hD).tendsto q₀).comp hq
  change Tendsto (fun n ↦ ouEdgeParabolicBridgeBundle a D (b n) (x n) (y n) p) atTop
    (𝓝 (ouEdgeParabolicBridgeBundle a D 0 x₀ y₀ p)) at hc
  rwa [ouEdgeParabolicBridgeBundle_zero a hD] at hc

/-- The actual independent free Hermite bridges of a fixed finite block. -/
def hermiteEdgeFreeParabolicBridgeBundleLaw {k : ℕ} (a : ℝ) (D : ℝ≥0) (n : ℕ)
    (x y : Fin k → ℝ) : ProbabilityMeasure (Fin k → C(Icc (0:ℝ) (D:ℝ),ℝ)) :=
  (brownianBridgeDriverLaw k).toProbabilityMeasure.map
    (fun p i ↦ hermiteEdgeFreeParabolicBridgePath a D n (x i) (y i) (p i))

/-- The exact product free law is the pushforward of the common driver. -/
theorem hermiteEdgeFreeParabolicBridgeBundleLaw_eq_map_common {k : ℕ} (a : ℝ) {D : ℝ≥0}
    (hD : 0 < D) (n : ℕ) (x y : Fin k → ℝ) :
    (hermiteEdgeFreeParabolicBridgeBundleLaw a D n x y : Measure _) =
      (brownianBridgeDriverLaw k).map (ouEdgeParabolicBridgeBundle a D (hermiteSoftEdgeTimeMesh (n+1)) x y) := by
  change (brownianBridgeDriverLaw k).map
    (fun p i ↦ hermiteEdgeFreeParabolicBridgePath a D n (x i) (y i) (p i)) = _
  let R (i : Fin k) := hermiteEdgeFreeParabolicBridgePath a D n (x i) (y i)
  have mR (i : Fin k) : Measurable (R i) := by
    unfold R hermiteEdgeFreeParabolicBridgePath
    exact measurable_ouEdgePhysicalParabolicBridgePath _ _ _ _ _ _
  let (i : Fin k) : IsProbabilityMeasure (brownianPathLaw.map (R i)) :=
    (Measure.isProbabilityMeasure_map_iff (mR i).aemeasurable).mpr inferInstance
  rw [map_ouEdgeParabolicBridgeBundle_hermite a hD n x y,brownianBridgeDriverLaw,
    Measure.pi_map_pi (μ := fun _ : Fin k ↦ brownianPathLaw) (f := R) (fun i ↦ (mR i).aemeasurable)]

end HalfSpaceKPZ.Polymer
