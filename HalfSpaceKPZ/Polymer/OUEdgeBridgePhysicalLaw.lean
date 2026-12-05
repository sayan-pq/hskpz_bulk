module

public import HalfSpaceKPZ.Polymer.OUEdgeBridgeCoupling

/-! # Exact Brownian realization of the physical short OU bridge after edge scaling -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The ordinary OU bridge on the physical time interval of length `b*D`,
written in edge time, centered, spatially scaled, and parabolically shifted. -/
@[expose] def ouEdgePhysicalParabolicBridgePath (a : ℝ) (D : ℝ≥0) (b c x y : ℝ)
    (p : C(ℝ≥0,ℝ)) : C(Icc (0:ℝ) (D:ℝ),ℝ) :=
  let m := 2*c/b^2
  let T := (b*(D:ℝ)).toNNReal
  let f := ornsteinUhlenbeckBridgePath T (m+c*x) (m+c*y) p
  ⟨fun u ↦ (f ((b*(u:ℝ)).toNNReal)-m)/c-(a+(u:ℝ))^2,
    ((f.continuous.comp (continuous_real_toNNReal.comp
      (continuous_subtypeVal.const_mul b))).sub continuous_const |>.div_const c).sub
        ((continuous_const.add continuous_subtypeVal).pow 2)⟩

theorem measurable_ouEdgePhysicalParabolicBridgePath (a : ℝ) (D : ℝ≥0) (b c x y : ℝ) :
    Measurable (ouEdgePhysicalParabolicBridgePath a D b c x y) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  let m := 2*c/b^2
  let T := (b*(D:ℝ)).toNNReal
  exact ((((ContinuousMap.measurable_eval ((b*(u:ℝ)).toNNReal)).comp
    (measurable_ornsteinUhlenbeckBridgePath T (m+c*x) (m+c*y))).sub_const m).div_const c).sub_const _

private theorem centeredBridge_scaledBrownianPath (D k v : ℝ≥0) (p : C(ℝ≥0,ℝ)) (hk : 0 < k) :
    brownianBridgePath D 0 0 (scaledBrownianPath k p) v =
      (k:ℝ)⁻¹*brownianBridgePath (k^2*D) 0 0 p (k^2*v) := by
  have hk' : 0 < (k:ℝ) := NNReal.coe_pos.mpr hk
  change bridge D 0 0 (fun s (f : C(ℝ≥0,ℝ)) ↦ f s) v (scaledBrownianPath k p) =
    (k:ℝ)⁻¹*bridge (k^2*D) 0 0 (fun s (f : C(ℝ≥0,ℝ)) ↦ f s) (k^2*v) p
  simp only [bridge,centeredBridge,sub_self,mul_zero,add_zero,scaledBrownianPath,ContinuousMap.coe_mk,
    NNReal.coe_mul,NNReal.coe_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hk'.ne')]
  ring

private theorem ouEdgeClockFraction_nonneg {D u : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) (b : ℝ) :
    0 ≤ ouEdgeClockFraction D b u :=
  mul_nonneg (div_nonneg hu hD) (div_nonneg (ouEdgeExpSlope_pos _).le (ouEdgeExpSlope_pos _).le)

/-- Under one exact Brownian scaling, the common-driver bridge agrees
pathwise with the physical OU bridge, in the same parabolic coordinates. -/
theorem ouEdgeParabolicBridgePath_scaledBrownianPath (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : c^2 = b) (x y : ℝ) (p : C(ℝ≥0,ℝ)) :
    ouEdgeParabolicBridgePath a D b x y
        (scaledBrownianPath (c*ouEdgeBridgeNoiseAmplitude D b).toNNReal p) =
      ouEdgePhysicalParabolicBridgePath a D b c x y p := by
  ext u
  let A := ouEdgeBridgeNoiseAmplitude D b
  let k := (c*A).toNNReal
  let T := (b*(D:ℝ)).toNNReal
  let t := (b*(u:ℝ)).toNNReal
  let q := ouEdgeClockFraction D b u
  let v := ((D:ℝ)*q).toNNReal
  let m := 2*c/b^2
  have hD' : 0 < (D:ℝ) := NNReal.coe_pos.mpr hD
  have hA : 0 < A := ouEdgeBridgeNoiseAmplitude_pos _ _
  have hk : 0 < k := Real.toNNReal_pos.mpr (mul_pos hc hA)
  have hkR : (k:ℝ) = c*A := Real.coe_toNNReal _ (mul_nonneg hc.le hA.le)
  have hTR : (T:ℝ) = b*(D:ℝ) := Real.coe_toNNReal _ (mul_nonneg hb.le hD'.le)
  have htR : (t:ℝ) = b*(u:ℝ) := Real.coe_toNNReal _ (mul_nonneg hb.le u.property.1)
  have hvR : (v:ℝ) = (D:ℝ)*q := Real.coe_toNNReal _
    (mul_nonneg hD'.le (ouEdgeClockFraction_nonneg hD'.le u.property.1 b))
  have hA2 : A^2 = 2*ouEdgeExpSlope (2*b*(D:ℝ)) :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (ouEdgeExpSlope_pos _).le)
  have hkd : k^2*D = ouBrownianClock T := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_pow,hkR,mul_pow,hbc,hA2,coe_ouBrownianClock,hTR,ouBrownianClockReal,
      exp_sub_one_eq_mul_ouEdgeExpSlope,show 2*(b*(D:ℝ))=2*b*D by ring]
    ring
  have hC : ouBrownianClockReal (b*(D:ℝ)) ≠ 0 :=
    (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))).ne'
  have hq : q = ouBrownianClockReal (b*(u:ℝ))/ouBrownianClockReal (b*(D:ℝ)) :=
    ouEdgeClockFraction_eq hD' hb
  have hkv : k^2*v = ouBrownianClock t := by
    apply NNReal.eq
    rw [NNReal.coe_mul,hvR,← mul_assoc,← NNReal.coe_mul,hkd,coe_ouBrownianClock,
      coe_ouBrownianClock,hTR,htR,hq]
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hC]
  have hq' : ((ouBrownianClock t:ℝ≥0):ℝ)/((ouBrownianClock T:ℝ≥0):ℝ) = q := by
    rw [coe_ouBrownianClock,coe_ouBrownianClock,htR,hTR,hq]
  have hNoise := centeredBridge_scaledBrownianPath D k v p hk
  rw [hkd,hkv] at hNoise
  change ouEdgeParabolicBridgeMean a D b x y u + exp (-(b*(u:ℝ)))*A*
        brownianBridgePath D 0 0 (scaledBrownianPath k p) v =
    (ornsteinUhlenbeckBridgePath T (m+c*x) (m+c*y) p t-m)/c-(a+(u:ℝ))^2
  rw [hNoise,hkR,ouEdgeParabolicBridgeMean_eq hD' hb hc]
  change (exp (-(b*(u:ℝ)))*((1-q)*(m+c*x)+exp (b*(D:ℝ))*q*(m+c*y))-m)/c-(a+(u:ℝ))^2 +
      exp (-(b*(u:ℝ)))*A*((c*A)⁻¹*brownianBridgePath (ouBrownianClock T) 0 0 p (ouBrownianClock t)) =
    (ornsteinUhlenbeckBridgePath T (m+c*x) (m+c*y) p t-m)/c-(a+(u:ℝ))^2
  have hOU : ornsteinUhlenbeckBridgePath T (m+c*x) (m+c*y) p t =
      exp (-(b*(u:ℝ)))*(brownianBridgePath (ouBrownianClock T) 0 0 p (ouBrownianClock t) +
        ((1-q)*(m+c*x)+exp (b*(D:ℝ))*q*(m+c*y))) := by
    simp only [ornsteinUhlenbeckBridgePath,ContinuousMap.coe_mk,brownianBridgePath,bridge,
      htR,hTR,hq',sub_self,mul_zero,add_zero]
    ring
  rw [hOU]
  field_simp [hc.ne',hA.ne']
  ring

/-- Equality of the coupled and physical free OU bridge laws on the
rescaled compact interval. -/
theorem map_ouEdgePhysicalParabolicBridgePath_eq_coupled (a : ℝ) {D : ℝ≥0} (hD : 0 < D)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : c^2 = b) (x y : ℝ) :
    brownianPathLaw.map (ouEdgePhysicalParabolicBridgePath a D b c x y) =
      brownianPathLaw.map (ouEdgeParabolicBridgePath a D b x y) := by
  let k := (c*ouEdgeBridgeNoiseAmplitude D b).toNNReal
  have hk : 0 < k := Real.toNNReal_pos.mpr (mul_pos hc (ouEdgeBridgeNoiseAmplitude_pos _ _))
  have hm : Measurable (ouEdgeParabolicBridgePath a D b x y) :=
    measurable_ouEdgeParabolicBridgePath a hD b x y
  have he : ouEdgeParabolicBridgePath a D b x y ∘ scaledBrownianPath k =
      ouEdgePhysicalParabolicBridgePath a D b c x y :=
    funext (ouEdgeParabolicBridgePath_scaledBrownianPath a hD hb hc hbc x y)
  rw [← he,← Measure.map_map hm (measurable_scaledBrownianPath k),(hasLaw_scaledBrownianPath hk).map_eq]

end HalfSpaceKPZ.Polymer
