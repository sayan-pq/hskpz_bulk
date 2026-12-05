module

public import HalfSpaceKPZ.Polymer.QuenchedBridgeClosed
public import HalfSpaceKPZ.Probability.SHEContinuousSymmetry

/-! # The compact composition mass as a quenched bridge cylinder -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The fraction of the full Chapman–Kolmogorov mass retained by a spatial restriction at a cut. -/
@[expose] def fullSHECutMassRatio (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (a b : SpaceTime) (r : ℝ) (har : a.2 < r) (hrb : r < b.2) (S : Set ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  (∫ z in S, Z.kernel ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω *
      Z.kernel ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω) /
    Z.kernel ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩ ω

/-- The one-point quenched skeleton law gives exactly the retained mass fraction. -/
theorem ae_quenchedBridgeSkeletonLaw_oneCut_massRatio
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (a b : SpaceTime) (r : ℝ)
    (har : a.2 < r) (hrb : r < b.2) {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      (quenchedBridgeSkeletonLaw Z ω a b (fun _ : Fin 1 => r)) {x | x 0 ∈ S} =
        ENNReal.ofReal (fullSHECutMassRatio Z a b r har hrb S ω) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he : MeasurePreserving e volume volume := volume_preserving_piUnique _
  filter_upwards [Z.ae_pos_full,Z.ae_compose_full_apply] with ω hpos hC
  let A : SHEEndpointDomain univ := ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩
  let L (z : ℝ) : SHEEndpointDomain univ := ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩
  let R (z : ℝ) : SHEEndpointDomain univ := ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩
  let g (z : ℝ) := Z.kernel (L z) ω * Z.kernel (R z) ω
  let Q := Z.kernel A ω
  have hQ : 0 < Q := hpos A
  have hI : Integrable g := Integrable.of_integral_ne_zero (by
    have h : (∫ z, g z) = Q := hC a b r har hrb
    rw [h]
    exact hQ.ne')
  have hg (z : ℝ) : 0 ≤ g z := mul_nonneg (hpos (L z)).le (hpos (R z)).le
  have hD (x : Fin 1 → ℝ) : inhomogeneousBridgeDensity (quenchedSpaceTimeKernel Z ω) a b
      (fun _ : Fin 1 => r) x = ENNReal.ofReal (g (e x)/Q) := by
    unfold inhomogeneousBridgeDensity
    simp only [bridgeChain,quenchedSpaceTimeKernel,dite_eq_left har,dite_eq_left hrb,
      dite_eq_left (har.trans hrb)]
    change ENNReal.ofReal (Z.kernel (L (e x)) ω) * ENNReal.ofReal (Z.kernel (R (e x)) ω) /
        ENNReal.ofReal Q = _
    rw [← ENNReal.ofReal_mul (hpos (L (e x))).le, ENNReal.ofReal_div_of_pos hQ]
  have hE : MeasurableSet {x : Fin 1 → ℝ | x 0 ∈ S} := hS.preimage (measurable_pi_apply 0)
  rw [quenchedBridgeSkeletonLaw,inhomogeneousBridgeSkeletonLaw,withDensity_apply _ hE]
  simp only [hD]
  change (∫⁻ x in e ⁻¹' S, ENNReal.ofReal (g (e x)/Q)) =
    ENNReal.ofReal ((∫ z in S, g z)/Q)
  rw [(he.restrict_preimage_emb e.measurableEmbedding S).lintegral_comp_emb e.measurableEmbedding
      (fun z => ENNReal.ofReal (g z/Q)),
    ← ofReal_integral_eq_lintegral_ofReal (hI.restrict.div_const Q)
      (ae_of_all _ (fun z => div_nonneg (hg z) hQ.le)),integral_div]

/-- For a continuous quenched bridge the same fraction is the probability of the cut event. -/
theorem ae_quenchedContinuousBridge_oneCut_massRatio
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {a b : SpaceTime} (r : Ioo a.2 b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ))
    (hP : ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f (_ : Fin 1) => f (bridgeInteriorTime r)) =
        quenchedBridgeSkeletonLaw Z ω a b (fun _ : Fin 1 => r.val))
    {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂whiteNoiseLaw, P ω {f | f (bridgeInteriorTime r) ∈ S} =
      ENNReal.ofReal (fullSHECutMassRatio Z a b r.val r.property.1 r.property.2 S ω) := by
  filter_upwards [hP,ae_quenchedBridgeSkeletonLaw_oneCut_massRatio Z a b r.val r.property.1 r.property.2 hS]
    with ω hPω hMass
  have mE : Measurable (fun (f : C(Icc a.2 b.2,ℝ)) (_ : Fin 1) => f (bridgeInteriorTime r)) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hE : MeasurableSet {x : Fin 1 → ℝ | x 0 ∈ S} := hS.preimage (measurable_pi_apply 0)
  rw [← hMass,← hPω,Measure.map_apply mE hE]
  rfl

/-- The affine space shear transports the retained fraction on a common event.
The product of the two segment factors equals the whole endpoint factor. -/
theorem ae_fullSHECutMassRatio_spatialShear (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (v c : ℝ) : let F := spatialAffineOnTime 1 v c
    let η := reindexWhiteNoise (measurePreserving_spatialAffineOnTime (by norm_num : (1:ℝ)^2 = 1) v c)
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (a b : SpaceTime) (r : ℝ) (har : a.2 < r) (hrb : r < b.2) (S : Set ℝ),
      fullSHECutMassRatio Z (F a) (F b) r har hrb ((fun z => z+(v*r+c)) '' S) (η ω) =
        fullSHECutMassRatio Z a b r har hrb S ω := by
  intro F η
  filter_upwards [Z.ae_spatialAffineOnTime (by norm_num : (1:ℝ)^2 = 1) v c] with ω hω
  intro a b r har hrb S
  let h (p q : SpaceTime) := Real.exp (-v*(q.1-p.1)-v^2*(q.2-p.2)/2)
  let e := (Homeomorph.addRight (v*r+c)).toMeasurableEquiv
  have har' : (F a).2 < r := har
  have hrb' : r < (F b).2 := hrb
  change fullSHECutMassRatio Z (F a) (F b) r har' hrb' (e '' S) (η ω) = _
  unfold fullSHECutMassRatio
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume _
  rw [he.setIntegral_image_emb e.measurableEmbedding]
  have hAB : Z.kernel ⟨(F a,F b),mem_univ _,mem_univ _,har'.trans hrb'⟩ (η ω) =
      h a b * Z.kernel ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩ ω := by
    simpa only [F,η,spatialAffineSHEEndpoint,neg_mul,one_mul,h] using
      hω (⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩ : SHEEndpointDomain univ)
  have hL (z : ℝ) : Z.kernel ⟨(F a,(e z,r)),mem_univ _,mem_univ _,har'⟩ (η ω) =
      h a (z,r) * Z.kernel ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω := by
    have hF : F (z,r) = (e z,r) := by simp [F,e,spatialAffineOnTime]; ring
    have hh := hω (⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ : SHEEndpointDomain univ)
    change Z.kernel ⟨(F a,F (z,r)),mem_univ _,mem_univ _,har'⟩ (η ω) = _ at hh
    simpa only [neg_mul,one_mul,hF,h] using hh
  have hR (z : ℝ) : Z.kernel ⟨((e z,r),F b),mem_univ _,mem_univ _,hrb'⟩ (η ω) =
      h (z,r) b * Z.kernel ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω := by
    have hF : F (z,r) = (e z,r) := by simp [F,e,spatialAffineOnTime]; ring
    have hh := hω (⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ : SHEEndpointDomain univ)
    change Z.kernel ⟨(F (z,r),F b),mem_univ _,mem_univ _,hrb'⟩ (η ω) = _ at hh
    simpa only [neg_mul,one_mul,hF,h] using hh
  have hFactor (z : ℝ) : h a (z,r) * h (z,r) b = h a b := by
    unfold h
    rw [← Real.exp_add]
    congr 1
    ring
  have hl (z : ℝ) :
      Z.kernel ⟨(F a,(e z,r)),mem_univ _,mem_univ _,har'⟩ (η ω) *
          Z.kernel ⟨((e z,r),F b),mem_univ _,mem_univ _,hrb'⟩ (η ω) =
        h a b * (Z.kernel ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω *
          Z.kernel ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω) := by
    rw [hL,hR,← hFactor z]
    ring
  simp_rw [hl,integral_const_mul,hAB]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

end HalfSpaceKPZ.Polymer
