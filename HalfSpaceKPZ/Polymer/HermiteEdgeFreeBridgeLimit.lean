module

public import HalfSpaceKPZ.Polymer.OUEdgeBridgePhysicalLaw
public import HalfSpaceKPZ.Polymer.OUEdgeBridgeCoupling
public import HalfSpaceKPZ.Polymer.AiryTopLineMomentScaling

/-! # The variance-two Brownian limit of the exact free Hermite edge bridge -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The center built into the short-OU regularization is precisely the
Hermite edge center, with the same time and space meshes. -/
theorem hermiteSoftEdgeCenter_eq_shortOU (n : ℕ) :
    2*hermiteSoftEdgeSpatialMesh (n+1)/(hermiteSoftEdgeTimeMesh (n+1))^2 =
      2*√(((n+1:ℕ):ℝ)) := by
  let a := hermiteSoftEdgeSpatialMesh (n+1)
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have ha : 0 < a := by unfold a hermiteSoftEdgeSpatialMesh; exact Real.rpow_pos_of_pos hN _
  have hCube : a^3 = (√N)⁻¹ := by
    change (N^(-(1/6):ℝ))^3 = (√N)⁻¹
    rw [← Real.rpow_mul_natCast hN.le,show -(1/6:ℝ)*(3:ℕ) = -(1/2:ℝ) by norm_num,
      Real.rpow_neg hN.le,← Real.sqrt_eq_rpow]
  rw [hermiteSoftEdgeTimeMesh_eq_sq_spatialMesh]
  change 2*a/(a^2)^2 = 2*√N
  rw [← pow_mul,show (2:ℕ)*2=1+3 by decide,pow_add,pow_one,hCube]
  have hs : √N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  field_simp [ha.ne',hs]

/-- The free bridge of diffusion coefficient two over a compact interval. -/
@[expose] def varianceTwoBrownianBridgePath (D : ℝ≥0) (x y : ℝ) (p : C(ℝ≥0,ℝ)) :
    C(Icc (0:ℝ) (D:ℝ),ℝ) where
  toFun u := (1-(u:ℝ)/D)*x+((u:ℝ)/D)*y+√2*brownianBridgePath D 0 0 p ((u:ℝ).toNNReal)
  continuous_toFun := by
    have hc := (brownianBridgePath D 0 0 p).continuous.comp
      (continuous_real_toNNReal.comp (continuous_subtypeVal : Continuous
        (fun u : Icc (0:ℝ) (D:ℝ) ↦ (u:ℝ))))
    exact (((continuous_const.sub (continuous_subtypeVal.div_const (D:ℝ))).mul continuous_const).add
      ((continuous_subtypeVal.div_const (D:ℝ)).mul continuous_const)).add (hc.const_mul _)

theorem varianceTwoBrownianBridgePath_apply_eq_scaled (D : ℝ≥0) (x y : ℝ) (p : C(ℝ≥0,ℝ))
    (u : Icc (0:ℝ) (D:ℝ)) :
    varianceTwoBrownianBridgePath D x y p u =
      (√2:ℝ)*brownianBridgePath D (x/√2) (y/√2) p ((u:ℝ).toNNReal) := by
  have hs : (√2:ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  simp only [varianceTwoBrownianBridgePath,ContinuousMap.coe_mk,brownianBridgePath,bridge,
    Real.coe_toNNReal _ u.property.1,sub_self,mul_zero,add_zero]
  field_simp [hs]
  ring

theorem ouEdgeParabolicBridgePath_zero (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    (x y : ℝ) (p : C(ℝ≥0,ℝ)) :
    ouEdgeParabolicBridgePath a D 0 x y p =
      varianceTwoBrownianBridgePath D (x-a^2) (y-(a+(D:ℝ))^2) p := by
  ext u
  exact ouEdgeParabolicBridgePath_zero_apply a hD x y p u

/-- The exact free Hermite edge bridge with endpoints given in the
parabolic coordinates. -/
@[expose] def hermiteEdgeFreeParabolicBridgePath (a : ℝ) (D : ℝ≥0) (n : ℕ) (x y : ℝ) :=
  ouEdgePhysicalParabolicBridgePath a D (hermiteSoftEdgeTimeMesh (n+1))
    (hermiteSoftEdgeSpatialMesh (n+1)) (x+a^2) (y+(a+(D:ℝ))^2)

theorem map_hermiteEdgeFreeParabolicBridgePath_eq_coupled (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    (n : ℕ) (x y : ℝ) :
    brownianPathLaw.map (hermiteEdgeFreeParabolicBridgePath a D n x y) =
      brownianPathLaw.map (ouEdgeParabolicBridgePath a D (hermiteSoftEdgeTimeMesh (n+1))
        (x+a^2) (y+(a+(D:ℝ))^2)) := by
  unfold hermiteEdgeFreeParabolicBridgePath
  apply map_ouEdgePhysicalParabolicBridgePath_eq_coupled a hD
  · unfold hermiteSoftEdgeTimeMesh
    exact Real.rpow_pos_of_pos (by positivity) _
  · unfold hermiteSoftEdgeSpatialMesh
    exact Real.rpow_pos_of_pos (by positivity) _
  · exact (hermiteSoftEdgeTimeMesh_eq_sq_spatialMesh (n+1)).symm

end HalfSpaceKPZ.Polymer
