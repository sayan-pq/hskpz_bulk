module

public import HalfSpaceKPZ.Probability.BrownianSoftTwoWallMidpointReference
public import HalfSpaceKPZ.Probability.GaussianConvexPotentialMean
public import HalfSpaceKPZ.Probability.IntegratedExponentialPotential
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeTentEnergy
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # The exact convex potential and conditional force of a two-wall midpoint -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

private def upperExponent (σ : ℝ) (T : ℝ≥0) (c : ℝ≥0) (p : BrownianSoftCompactTwoWallData T)
    (r : C(ℝ≥0,ℝ)) (t : ℝ) : ℝ :=
  (c:ℝ)*(σ*r t.toNNReal-scalarBridgeWindowExtend T p.2.1 t.toNNReal)

private def lowerExponent (σ : ℝ) (T : ℝ≥0) (c : ℝ≥0) (p : BrownianSoftCompactTwoWallData T)
    (r : C(ℝ≥0,ℝ)) (t : ℝ) : ℝ :=
  (c:ℝ)*(scalarBridgeWindowExtend T p.2.2 t.toNNReal-σ*r t.toNNReal)

private def exponentDirection (σ : ℝ) (T : ℝ≥0) (c : ℝ≥0) (t : ℝ) : ℝ :=
  (c:ℝ)*σ*brownianBridgeMidpointTent T t.toNNReal

private def midpointTimeMeasure (T : ℝ≥0) : Measure ℝ := volume.restrict (Icc (0:ℝ) (T:ℝ))

private instance (T : ℝ≥0) : IsFiniteMeasure (midpointTimeMeasure T) := by
  refine ⟨?_⟩
  rw [midpointTimeMeasure,Measure.restrict_apply_univ]
  exact measure_Icc_lt_top

/-- With the Brownian residual held fixed, the two-wall potential is the
sum of two exponential integrals with opposite midpoint slopes. -/
def brownianTwoWallMidpointPotential (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) (x : ℝ) : ℝ :=
  κ*(c:ℝ)^2*(integratedExponentialPotential (midpointTimeMeasure T) (upperExponent σ T c p r)
      (exponentDirection σ T c) x+
    integratedExponentialPotential (midpointTimeMeasure T) (lowerExponent σ T c p r)
      (-exponentDirection σ T c) x)

/-- The signed directional force is the difference of the two forces
integrated against the midpoint tent. -/
@[expose] def brownianTwoWallMidpointForce (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) (x : ℝ) : ℝ :=
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let q := brownianBridgeFromMidpoint σ T (r,x)
  (c:ℝ)*σ*(bridgeTentEnergy T H (scalarBridgeWindowExtend T p.2.1) q-
    bridgeTentEnergy T H q (scalarBridgeWindowExtend T p.2.2))

private theorem continuous_upperExponent (σ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) : Continuous (upperExponent σ T c p r) :=
  (((r.continuous.comp continuous_real_toNNReal).const_mul σ).sub
    ((scalarBridgeWindowExtend T p.2.1).continuous.comp continuous_real_toNNReal)).const_mul _

private theorem continuous_lowerExponent (σ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) : Continuous (lowerExponent σ T c p r) :=
  (((scalarBridgeWindowExtend T p.2.2).continuous.comp continuous_real_toNNReal).sub
    ((r.continuous.comp continuous_real_toNNReal).const_mul σ)).const_mul _

private theorem continuous_exponentDirection (σ : ℝ) (T : ℝ≥0) (c : ℝ≥0) : Continuous (exponentDirection σ T c) :=
  ((brownianBridgeMidpointTent T).continuous.comp continuous_real_toNNReal).const_mul _

private theorem abs_exponentDirection_le (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (t : ℝ) :
    |exponentDirection σ T c t| ≤ (c:ℝ)*|σ| := by
  have h₁ : brownianBridgeMidpointTent T t.toNNReal ≤ 1 := by
    change 2*min (((min t.toNNReal T:ℝ≥0):ℝ)/(T:ℝ)) (1-((min t.toNNReal T:ℝ≥0):ℝ)/(T:ℝ)) ≤ 1
    set y := ((min t.toNNReal T:ℝ≥0):ℝ)/(T:ℝ)
    linarith only [min_le_left y (1-y),min_le_right y (1-y)]
  unfold exponentDirection
  rw [abs_mul,abs_mul,abs_of_nonneg c.coe_nonneg,abs_of_nonneg (brownianBridgeMidpointTent_nonneg hT _)]
  exact mul_le_of_le_one_right (by positivity) h₁

private theorem exists_ae_abs_le_midpointTimeMeasure {T : ℝ≥0} {f : ℝ → ℝ}
    (hf : Continuous f) : ∃ C, ∀ᵐ t ∂midpointTimeMeasure T, |f t| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (T:ℝ))).bddAbove_image hf.abs.continuousOn
  refine ⟨C,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with t ht
  exact hC ⟨t,ht,rfl⟩

private theorem upperInteraction_eq (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0) (p : BrownianSoftCompactTwoWallData T)
    (r : C(ℝ≥0,ℝ)) (x t : ℝ) :
    scaledPrefactorExponentialBridgeHamiltonian κ c
      (brownianBridgeFromMidpoint σ T (r,x) t.toNNReal-scalarBridgeWindowExtend T p.2.1 t.toNNReal) =
      κ*(c:ℝ)^2*exp (upperExponent σ T c p r t+x*exponentDirection σ T c t) := by
  change κ*((c:ℝ)^2*exp ((c:ℝ)*(σ*(r t.toNNReal+x*brownianBridgeMidpointTent T t.toNNReal)-
    scalarBridgeWindowExtend T p.2.1 t.toNNReal))) = _
  unfold upperExponent exponentDirection
  rw [← mul_assoc]
  congr 2
  ring

private theorem lowerInteraction_eq (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0) (p : BrownianSoftCompactTwoWallData T)
    (r : C(ℝ≥0,ℝ)) (x t : ℝ) :
    scaledPrefactorExponentialBridgeHamiltonian κ c
      (scalarBridgeWindowExtend T p.2.2 t.toNNReal-brownianBridgeFromMidpoint σ T (r,x) t.toNNReal) =
      κ*(c:ℝ)^2*exp (lowerExponent σ T c p r t+x*(-exponentDirection σ T c) t) := by
  change κ*((c:ℝ)^2*exp ((c:ℝ)*(scalarBridgeWindowExtend T p.2.2 t.toNNReal-
    σ*(r t.toNNReal+x*brownianBridgeMidpointTent T t.toNNReal)))) = _
  unfold lowerExponent exponentDirection
  rw [← mul_assoc]
  congr 2
  simp only [Pi.neg_apply]
  ring

/-- The exponential of minus the midpoint potential is the original
finite-window two-wall Gibbs density. -/
theorem brownianTwoWallMidpointWeight_eq_exp_potential (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) (x : ℝ) :
    brownianTwoWallMidpointWeight σ T (scaledPrefactorExponentialBridgeHamiltonian κ c) p (r,x) =
      ENNReal.ofReal (exp (-brownianTwoWallMidpointPotential σ κ T c p r x)) := by
  unfold brownianTwoWallMidpointWeight brownianSoftTwoWallWeight brownianSoftBridgeInteraction bridgeSoftWeight
  simp_rw [upperInteraction_eq σ κ T c p r x,lowerInteraction_eq σ κ T c p r x]
  rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
  unfold brownianTwoWallMidpointPotential integratedExponentialPotential midpointTimeMeasure
  rw [integral_const_mul,integral_const_mul]
  congr 2
  ring

private theorem midpointForce_eq_integrated (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) (x : ℝ) :
    brownianTwoWallMidpointForce σ κ T c p r x =
      κ*(c:ℝ)^2*(integratedExponentialForce (midpointTimeMeasure T) (upperExponent σ T c p r)
        (exponentDirection σ T c) x+
        integratedExponentialForce (midpointTimeMeasure T) (lowerExponent σ T c p r)
          (-exponentDirection σ T c) x) := by
  unfold brownianTwoWallMidpointForce bridgeTentEnergy
  simp_rw [upperInteraction_eq σ κ T c p r x,lowerInteraction_eq σ κ T c p r x]
  let U (t : ℝ) := exp (upperExponent σ T c p r t+x*exponentDirection σ T c t)
  let L (t : ℝ) := exp (lowerExponent σ T c p r t+x*(-exponentDirection σ T c) t)
  let b (t : ℝ) := brownianBridgeMidpointTent T t.toNNReal
  let E := κ*(c:ℝ)^2
  let B := (c:ℝ)*σ
  let μ := midpointTimeMeasure T
  change B*((∫ t, b t*(E*U t) ∂μ)-(∫ t, b t*(E*L t) ∂μ)) =
    E*((∫ t, (B*b t)*U t ∂μ)+(∫ t, (-(B*b t))*L t ∂μ))
  have hInt (f : ℝ → ℝ) : (∫ t, b t*(E*f t) ∂μ) = E*(∫ t, b t*f t ∂μ) := by
    simp_rw [mul_left_comm (b _),integral_const_mul]
  rw [hInt U,hInt L]
  simp_rw [neg_mul,mul_assoc B,integral_neg,integral_const_mul]
  ring

/-- Nonnegativity and convexity of the actual scalar potential, with its
signed coordinate derivative and an absolute force bound. -/
theorem brownianTwoWallMidpointPotential_spec (σ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {T : ℝ≥0}
    (hT : 0 < T) (c : ℝ≥0) (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) :
    let φ := brownianTwoWallMidpointPotential σ κ T c p r
    let ψ := brownianTwoWallMidpointForce σ κ T c p r
    ConvexOn ℝ univ φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, HasDerivAt φ (ψ x) x) ∧
      (∀ x, |ψ x| ≤ (c:ℝ)*|σ| * φ x) := by
  intro φ ψ
  let μ := midpointTimeMeasure T
  let A := upperExponent σ T c p r
  let D := lowerExponent σ T c p r
  let B := exponentDirection σ T c
  let U := integratedExponentialPotential μ A B
  let L := integratedExponentialPotential μ D (-B)
  let E := κ*(c:ℝ)^2
  have hE : 0 ≤ E := by unfold E; positivity
  let M := (c:ℝ)*|σ|
  have hM : 0 ≤ M := by unfold M; positivity
  have cA := continuous_upperExponent σ T c p r
  have cD := continuous_lowerExponent σ T c p r
  have cB := continuous_exponentDirection σ T c
  obtain ⟨K,hK⟩ := exists_ae_abs_le_midpointTimeMeasure (T := T) cA
  obtain ⟨J,hJ⟩ := exists_ae_abs_le_midpointTimeMeasure (T := T) cD
  have hB : ∀ᵐ t ∂μ, |B t| ≤ M := ae_of_all _ (abs_exponentDirection_le σ hT c)
  have hN : ∀ᵐ t ∂μ, |(-B) t| ≤ M := by simpa only [Pi.neg_apply,abs_neg] using hB
  have hConvU : ConvexOn ℝ univ U := convexOn_integratedExponentialPotential μ cA.measurable cB.measurable hK hB
  have hConvL : ConvexOn ℝ univ L := convexOn_integratedExponentialPotential μ cD.measurable cB.neg.measurable hJ hN
  have hDerU := hasDerivAt_integratedExponentialPotential μ cA.measurable cB.measurable hK hB hM
  have hDerL := hasDerivAt_integratedExponentialPotential μ cD.measurable cB.neg.measurable hJ hN hM
  have hAbsU := abs_integratedExponentialForce_le μ cA.measurable cB.measurable hK hB hM
  have hAbsL := abs_integratedExponentialForce_le μ cD.measurable cB.neg.measurable hJ hN hM
  have hC : ConvexOn ℝ univ φ := by
    change ConvexOn ℝ univ (fun x ↦ E*(U x+L x))
    simpa only [Pi.add_apply,smul_eq_mul] using (hConvU.add hConvL).smul hE
  refine ⟨hC,fun x ↦ mul_nonneg hE
    (add_nonneg (integratedExponentialPotential_nonneg μ A B x) (integratedExponentialPotential_nonneg μ D (-B) x)),?_,?_⟩
  · intro x
    unfold ψ
    rw [midpointForce_eq_integrated]
    exact ((hDerU x).add (hDerL x)).const_mul E
  · intro x
    unfold ψ
    rw [midpointForce_eq_integrated,abs_mul,abs_of_nonneg hE]
    calc
      _ ≤ E*(M*U x+M*L x) := mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (hAbsU x) (hAbsL x))) hE
      _ = M*φ x := by unfold φ brownianTwoWallMidpointPotential E U L μ A B D; ring

/-- The scalar coordinate kernel after observing the Brownian midpoint residual. -/
@[expose] def brownianTwoWallMidpointCoordinateKernel (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianSoftCompactTwoWallData T) : Kernel C(ℝ≥0,ℝ) ℝ :=
  normalizedWeightedSectionKernel (gaussianReal 0 (T/4)) (brownianTwoWallMidpointWeight σ T H p)

/-- The compact Gibbs bridge has exactly this scalar conditional law in its
weighted midpoint representation. -/
theorem brownianSoftCompactTwoWallKernel_eq_midpoint_compProd (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (p : BrownianSoftCompactTwoWallData T) :
    let W := brownianTwoWallMidpointWeight σ T H p
    let ρ := ((brownianTwoWallMidpointResidualLaw σ T p).prod (gaussianReal 0 (T/4))).withDensity W
    let η := (ρ univ)⁻¹ • ρ
    brownianSoftCompactTwoWallKernel σ hT H p =
      (η.fst ⊗ₘ brownianTwoWallMidpointCoordinateKernel σ T H p).map (brownianTwoWallMidpointPath σ T) := by
  intro W ρ η
  have hWPos (z) : 0 < W z := ENNReal.mul_pos (brownianSoftBridgeInteraction_pos ..).ne'
    (brownianSoftBridgeInteraction_pos ..).ne'
  have hWLe (z) : W z ≤ 1 := mul_le_one' (brownianSoftBridgeInteraction_le_one T H hH _ _)
    (brownianSoftBridgeInteraction_le_one T H hH _ _)
  have hη : η = η.fst ⊗ₘ brownianTwoWallMidpointCoordinateKernel σ T H p := by
    unfold η ρ W brownianTwoWallMidpointCoordinateKernel
    simpa only [one_mul] using normalized_weightedProduct_eq_fst_compProd
      (brownianTwoWallMidpointResidualLaw σ T p) (gaussianReal 0 (T/4))
      (fun _ ↦ (1:ℝ≥0∞)) measurable_const (measurable_brownianTwoWallMidpointWeight σ T H p) hWPos hWLe
  rw [← hη]
  exact brownianSoftCompactTwoWallKernel_eq_midpoint σ hT H p

/-- The midpoint-coordinate section in the two-wall kernel is a convex
exponential tilt of its centered reference Gaussian. -/
theorem brownianTwoWallMidpointCoordinateKernel_eq_gaussianPotential (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) :
    let ν := gaussianPotentialMeasure 0 (T/4) (brownianTwoWallMidpointPotential σ κ T c p r)
    brownianTwoWallMidpointCoordinateKernel σ T (scaledPrefactorExponentialBridgeHamiltonian κ c) p r =
      (ν univ)⁻¹ • ν := by
  intro ν
  let γ := gaussianReal 0 (T/4)
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let W := brownianTwoWallMidpointWeight σ T H p
  let w (x : ℝ) := W (r,x)
  have mW : Measurable W := measurable_brownianTwoWallMidpointWeight _ _ _ _
  have mw : Measurable w := mW.comp measurable_prodMk_left
  have hν : ν = γ.withDensity w := by
    unfold ν gaussianPotentialMeasure
    congr 1
    funext x
    exact (brownianTwoWallMidpointWeight_eq_exp_potential σ κ T c p r x).symm
  rw [brownianTwoWallMidpointCoordinateKernel,normalizedWeightedSectionKernel_apply _ mW,hν,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  let s := (∫⁻ x, w x ∂γ)⁻¹
  change γ.withDensity (s • w) = s • γ.withDensity w
  exact withDensity_smul s mw

/-- On each residual section of the actual two-wall law, the midpoint
mean is controlled by absolute force and centered fluctuations have a
Gaussian tail with variance `T/4`. -/
theorem brownianTwoWallMidpointCoordinateKernel_mean_and_tail (σ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {T : ℝ≥0}
    (hT : 0 < T) (c : ℝ≥0) (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ)) :
    let μ := brownianTwoWallMidpointCoordinateKernel σ T (scaledPrefactorExponentialBridgeHamiltonian κ c) p r
    let ψ := brownianTwoWallMidpointForce σ κ T c p r
    let v : ℝ≥0 := T/4
    let m := ∫ x, x ∂μ
    |m| ≤ (v:ℝ)*(∫ x, |ψ x| ∂μ) ∧
      ∀ d : ℝ, 0 ≤ d → μ {x | d+2*exp (1/2)*√(v:ℝ) ≤ |x-m|} ≤
        2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ)))) := by
  intro μ ψ v m
  let φ := brownianTwoWallMidpointPotential σ κ T c p r
  obtain ⟨hConv,hφ₀,hDer,hAbs⟩ := brownianTwoWallMidpointPotential_spec σ hκ hT c p r
  have mψ : Measurable ψ := by
    have hEq : ψ = deriv φ := funext fun x ↦ (hDer x).deriv.symm
    rw [hEq]
    exact measurable_deriv φ
  have hv : 0 < v := by unfold v; positivity
  unfold m μ
  rw [brownianTwoWallMidpointCoordinateKernel_eq_gaussianPotential]
  exact ⟨normalizedGaussianPotential_abs_mean_le_force v hφ₀ hDer mψ hAbs,
    fun _ hd ↦ normalizedGaussianPotential_abs_sub_mean_le hv hConv (fun x ↦ (hDer x).differentiableAt) hφ₀ hd⟩

end HalfSpaceKPZ
