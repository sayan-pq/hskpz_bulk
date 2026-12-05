module

public import HalfSpaceKPZ.Polymer.OUEdgeBridgeClockMean
public import HalfSpaceKPZ.Probability.BrownianScaling

import HalfSpaceKPZ.Probability.BrownianBridgeVariableSoftLaw

/-! # The common Brownian driver for short parabolic OU bridges -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The normalized noise amplitude on a short OU interval. -/
@[expose] def ouEdgeBridgeNoiseAmplitude (D b : ℝ) : ℝ := √(2*ouEdgeExpSlope (2*b*D))

theorem ouEdgeBridgeNoiseAmplitude_pos (D b : ℝ) : 0 < ouEdgeBridgeNoiseAmplitude D b :=
  sqrt_pos.mpr (mul_pos (by norm_num) (ouEdgeExpSlope_pos _))

theorem continuous_ouEdgeBridgeNoiseAmplitude (D : ℝ) : Continuous (ouEdgeBridgeNoiseAmplitude D) := by
  unfold ouEdgeBridgeNoiseAmplitude
  exact continuous_sqrt.comp ((continuous_ouEdgeExpSlope.comp
    (by fun_prop : Continuous (fun b : ℝ ↦ 2*b*D))).const_mul 2)

/-- A short bridge in edge coordinates with the endpoint parabola removed,
coupled for all scales using the same Brownian sample path. -/
@[expose] def ouEdgeParabolicBridgePath (a : ℝ) (D : ℝ≥0) (b x y : ℝ) (p : C(ℝ≥0,ℝ)) :
    C(Icc (0:ℝ) (D:ℝ),ℝ) where
  toFun u := ouEdgeParabolicBridgeMean a D b x y u + exp (-(b*(u:ℝ))) *
    ouEdgeBridgeNoiseAmplitude D b * brownianBridgePath D 0 0 p
      (((D:ℝ)*ouEdgeClockFraction D b u).toNNReal)
  continuous_toFun := by
    have hMean : Continuous (fun u : Icc (0:ℝ) (D:ℝ) ↦ ouEdgeParabolicBridgeMean a D b x y u) :=
      (continuous_ouEdgeParabolicBridgeMean a D).comp
        (by fun_prop : Continuous (fun u : Icc (0:ℝ) (D:ℝ) ↦ (b,x,y,(u:ℝ))))
    have hClock : Continuous (fun u : Icc (0:ℝ) (D:ℝ) ↦ ouEdgeClockFraction D b u) :=
      (continuous_ouEdgeClockFraction D).comp
        (by fun_prop : Continuous (fun u : Icc (0:ℝ) (D:ℝ) ↦ (b,(u:ℝ))))
    exact hMean.add ((by fun_prop : Continuous (fun u : Icc (0:ℝ) (D:ℝ) ↦
      exp (-(b*(u:ℝ)))*ouEdgeBridgeNoiseAmplitude D b)).mul ((brownianBridgePath D 0 0 p).continuous.comp
        (continuous_real_toNNReal.comp (hClock.const_mul (D:ℝ)))))

/-- In the zero-scale limit the deterministic part is the affine
interpolation of the shifted endpoints, and the noise is a variance-two bridge. -/
theorem ouEdgeParabolicBridgePath_zero_apply (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    (x y : ℝ) (p : C(ℝ≥0,ℝ)) (u : Icc (0:ℝ) (D:ℝ)) :
    ouEdgeParabolicBridgePath a D 0 x y p u =
      (1-(u:ℝ)/D)*(x-a^2)+((u:ℝ)/D)*(y-(a+(D:ℝ))^2)+
        √2*brownianBridgePath D 0 0 p ((u:ℝ).toNNReal) := by
  have hD' : 0 < (D:ℝ) := NNReal.coe_pos.mpr hD
  have he : (D:ℝ)*((u:ℝ)/D) = (u:ℝ) := by field_simp
  simp only [ouEdgeParabolicBridgePath,ContinuousMap.coe_mk,ouEdgeParabolicBridgeMean_zero _ _ _ _ _ hD',
    ouEdgeClockFraction_zero,ouEdgeBridgeNoiseAmplitude,zero_mul,mul_zero,neg_zero,exp_zero,
    ouEdgeExpSlope_zero,mul_one,one_mul,he]

/-- Continuity in the scale, both endpoints and the common Brownian driver,
with the compact-open topology on the resulting bridges. -/
theorem continuous_ouEdgeParabolicBridgePath (a : ℝ) {D : ℝ≥0} (hD : 0 < D) :
    Continuous (fun p : (ℝ × ℝ × ℝ) × C(ℝ≥0,ℝ) ↦
      ouEdgeParabolicBridgePath a D p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let P := ((ℝ × ℝ × ℝ) × C(ℝ≥0,ℝ)) × Icc (0:ℝ) (D:ℝ)
  let b (z : P) := z.1.1.1
  let x (z : P) := z.1.1.2.1
  let y (z : P) := z.1.1.2.2
  let p (z : P) := z.1.2
  let u (z : P) : ℝ := z.2.val
  have hb : Continuous b := by unfold b P; fun_prop
  have hx : Continuous x := by unfold x P; fun_prop
  have hy : Continuous y := by unfold y P; fun_prop
  have hp : Continuous p := by unfold p P; fun_prop
  have hu : Continuous u := by unfold u P; fun_prop
  have hClock : Continuous (fun z : P ↦ ouEdgeClockFraction D (b z) (u z)) :=
    (continuous_ouEdgeClockFraction D).comp (hb.prodMk hu)
  let q (z : P) : {d : ℝ≥0 // 0 < d} × ℝ × ℝ × C(ℝ≥0,ℝ) := (⟨D,hD⟩,0,0,p z)
  have hq : Continuous q := continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk hp))
  have hCenter : Continuous (fun z : P ↦ brownianBridgePath D 0 0 (p z)) :=
    continuous_brownianBridgePath_positive.comp hq
  change Continuous (fun z : P ↦ ouEdgeParabolicBridgeMean a D (b z) (x z) (y z) (u z) +
    exp (-(b z*u z))*ouEdgeBridgeNoiseAmplitude D (b z)*
      brownianBridgePath D 0 0 (p z) (((D:ℝ)*ouEdgeClockFraction D (b z) (u z)).toNNReal))
  exact ((continuous_ouEdgeParabolicBridgeMean a D).comp (hb.prodMk (hx.prodMk (hy.prodMk hu)))).add
    (((continuous_exp.comp (hb.mul hu).neg).mul ((continuous_ouEdgeBridgeNoiseAmplitude D).comp hb)).mul
      (continuous_eval.comp (hCenter.prodMk (continuous_real_toNNReal.comp (hClock.const_mul (D:ℝ))))))

theorem measurable_ouEdgeParabolicBridgePath (a : ℝ) {D : ℝ≥0} (hD : 0 < D) (b x y : ℝ) :
    Measurable (ouEdgeParabolicBridgePath a D b x y) := by
  let e (p : C(ℝ≥0,ℝ)) : (ℝ × ℝ × ℝ) × C(ℝ≥0,ℝ) := ((b,x,y),p)
  have he : Continuous e := continuous_const.prodMk continuous_id
  exact ((continuous_ouEdgeParabolicBridgePath a hD).comp he).measurable

end HalfSpaceKPZ.Polymer
