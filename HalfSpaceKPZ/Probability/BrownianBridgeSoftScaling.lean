module

public import HalfSpaceKPZ.Probability.BrownianBridgeSoftWeight
public import HalfSpaceKPZ.Probability.BrownianScaling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # KPZ scaling of the free bridge and its exponential interaction -/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- The Brownian scaling with a common affine correction to all curves. -/
@[expose] noncomputable def scaledAffineBridgePath (c : ℝ≥0) (d e : ℝ)
    (f : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun y ↦ (c:ℝ)⁻¹*f (c^2*y)+d+e*(y:ℝ),by fun_prop⟩

theorem measurable_scaledAffineBridgePath (c : ℝ≥0) (d e : ℝ) : Measurable (scaledAffineBridgePath c d e) :=
  ContinuousMap.measurable_iff_eval.mpr fun y ↦
    (((ContinuousMap.measurable_eval (c^2*y)).const_mul _).add_const _).add_const _

theorem scaledAffineBridgePath_brownianBridgePath {c T : ℝ≥0} (hc : 0 < c) (hT : 0 < T)
    (a b d e : ℝ) (p : C(ℝ≥0,ℝ)) :
    scaledAffineBridgePath c d e (brownianBridgePath (c^2*T) a b p) =
      brownianBridgePath T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ)) (scaledBrownianPath c p) := by
  ext y
  change (c:ℝ)⁻¹*bridge (c^2*T) a b (fun x (p : C(ℝ≥0,ℝ)) ↦ p x) (c^2*y) p+d+e*(y:ℝ) =
    bridge T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ)) (fun x (p : C(ℝ≥0,ℝ)) ↦ p x) y (scaledBrownianPath c p)
  simp only [bridge,centeredBridge,scaledBrownianPath,ContinuousMap.coe_mk,NNReal.coe_mul,NNReal.coe_pow]
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  ring

/-- The free bridge law has the scaled duration and the affine-corrected
endpoint values. -/
theorem map_scaledAffineBridgePath_brownianBridge {c T : ℝ≥0} (hc : 0 < c) (hT : 0 < T)
    (a b d e : ℝ) :
    (brownianPathLaw.map (brownianBridgePath (c^2*T) a b)).map (scaledAffineBridgePath c d e) =
      brownianPathLaw.map (brownianBridgePath T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ))) := by
  rw [Measure.map_map (measurable_scaledAffineBridgePath c d e) (measurable_brownianBridgePath (c^2*T) a b)]
  rw [show scaledAffineBridgePath c d e ∘ brownianBridgePath (c^2*T) a b =
    brownianBridgePath T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ)) ∘ scaledBrownianPath c from
    funext (scaledAffineBridgePath_brownianBridgePath hc hT a b d e)]
  rw [← Measure.map_map (measurable_brownianBridgePath _ _ _) (measurable_scaledBrownianPath _),
    (hasLaw_scaledBrownianPath hc).map_eq]

/-- The physical interaction after dividing space by `c²` and heights by
`c`. The factor `c²` is the Lebesgue Jacobian. -/
@[expose] noncomputable def scaledExponentialBridgeHamiltonian (c : ℝ≥0) : C(ℝ,ℝ) :=
  ⟨fun x ↦ (c:ℝ)^2*exp ((c:ℝ)*x),by fun_prop⟩

theorem bridgeSoftWeight_scaledAffine {c : ℝ≥0} (hc : 0 < c) (T : ℝ≥0) (d e : ℝ)
    (lower f : C(ℝ≥0,ℝ)) :
    bridgeSoftWeight T (scaledExponentialBridgeHamiltonian c)
      (scaledAffineBridgePath c d e lower) (scaledAffineBridgePath c d e f) =
    bridgeSoftWeight (c^2*T) ⟨exp,Real.continuous_exp⟩ lower f := by
  let h (y : ℝ) := exp (lower y.toNNReal-f y.toNNReal)
  have hc' : 0 < (c:ℝ) := hc
  have hEq (y : ℝ) : scaledExponentialBridgeHamiltonian c
      (scaledAffineBridgePath c d e lower y.toNNReal-scaledAffineBridgePath c d e f y.toNNReal) =
      (c:ℝ)^2*h ((c:ℝ)^2*y) := by
    change (c:ℝ)^2*exp ((c:ℝ)*(((c:ℝ)⁻¹*lower (c^2*y.toNNReal)+d+e*(y.toNNReal:ℝ))-
      ((c:ℝ)⁻¹*f (c^2*y.toNNReal)+d+e*(y.toNNReal:ℝ)))) = _
    have hTo : ((c:ℝ)^2*y).toNNReal = c^2*y.toNNReal := by
      rw [Real.toNNReal_mul (sq_nonneg (c:ℝ)),Real.toNNReal_pow hc'.le]
      rw [Real.toNNReal_coe]
    dsimp only [h]
    rw [hTo]
    congr 2
    field_simp [hc'.ne']
    ring
  unfold bridgeSoftWeight
  rw [show (∫ y in Icc (0:ℝ) (T:ℝ), scaledExponentialBridgeHamiltonian c
      (scaledAffineBridgePath c d e lower y.toNNReal-scaledAffineBridgePath c d e f y.toNNReal)) =
      ∫ y in Icc (0:ℝ) (T:ℝ), (c:ℝ)^2*h ((c:ℝ)^2*y) from integral_congr_ae (Filter.Eventually.of_forall hEq)]
  congr 2
  change (∫ y in Icc (0:ℝ) (T:ℝ), (c:ℝ)^2*h ((c:ℝ)^2*y)) =
    ∫ y in Icc (0:ℝ) ((c:ℝ)^2*(T:ℝ)), h y
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc]
  have hI : (∫ y in Ioc (0:ℝ) (T:ℝ), h ((c:ℝ)^2*y)) = ∫ y in (0:ℝ)..(T:ℝ), h ((c:ℝ)^2*y) :=
    (intervalIntegral.integral_of_le T.property).symm
  rw [hI,intervalIntegral.integral_comp_mul_left h (sq_pos_of_pos hc').ne',mul_zero,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ (sq_pos_of_pos hc').ne',one_mul]
  exact (intervalIntegral.integral_of_le (mul_nonneg (sq_nonneg _) T.property)).trans integral_Icc_eq_integral_Ioc.symm

/-- Both the reference bridge probability and the normalized Gibbs tilt
have the correct affine KPZ scaling. -/
theorem map_scaledAffineBridgePath_brownianBridgeSoftLaw {c T : ℝ≥0} (hc : 0 < c) (hT : 0 < T)
    (a b d e : ℝ) (lower : C(ℝ≥0,ℝ)) :
    (brownianBridgeSoftLaw (c^2*T) a b ⟨exp,Real.continuous_exp⟩ lower).map (scaledAffineBridgePath c d e) =
      brownianBridgeSoftLaw T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ))
        (scaledExponentialBridgeHamiltonian c) (scaledAffineBridgePath c d e lower) := by
  let S := scaledAffineBridgePath c d e
  let H := scaledExponentialBridgeHamiltonian c
  let μ := brownianPathLaw.map (brownianBridgePath (c^2*T) a b)
  let ν := brownianPathLaw.map (brownianBridgePath T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ)))
  let W := bridgeSoftWeight T H (S lower)
  let W₀ := bridgeSoftWeight (c^2*T) ⟨exp,Real.continuous_exp⟩ lower
  have mS : Measurable S := measurable_scaledAffineBridgePath c d e
  have hS : μ.map S = ν := map_scaledAffineBridgePath_brownianBridge hc hT a b d e
  have mW : Measurable W := measurable_bridgeSoftWeight hT H (fun x ↦ mul_nonneg (sq_nonneg _) (exp_nonneg _))
    (fun x y h ↦ mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h c.property)) (sq_nonneg _)) _
  have hW : W ∘ S = W₀ := funext (bridgeSoftWeight_scaledAffine hc T d e lower)
  let Z := ENNReal.ofReal (∫ f, W f ∂ν)
  have hZ : ENNReal.ofReal (∫ f, W₀ f ∂μ) = Z := by
    unfold Z
    rw [← hW,← hS,integral_map mS.aemeasurable mW.aestronglyMeasurable]
    rfl
  change ((ENNReal.ofReal (∫ f, W₀ f ∂μ))⁻¹ • (μ.withDensity (fun f ↦ ENNReal.ofReal (W₀ f)))).map S =
    Z⁻¹ • ν.withDensity (fun f ↦ ENNReal.ofReal (W f))
  rw [hZ,Measure.map_smul _ mS.aemeasurable]
  congr 1
  ext A mA
  rw [Measure.map_apply mS mA,withDensity_apply _ (mS mA),withDensity_apply _ mA,← hS,
    Measure.restrict_map mS mA,lintegral_map mW.ennreal_ofReal mS]
  exact lintegral_congr fun f ↦ congrArg ENNReal.ofReal (congrFun hW f).symm

end HalfSpaceKPZ
