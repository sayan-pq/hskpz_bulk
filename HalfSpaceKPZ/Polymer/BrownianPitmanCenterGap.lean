module

public import HalfSpaceKPZ.Polymer.BrownianPitmanOnePoint
public import HalfSpaceKPZ.Probability.BrownianCompactTube
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Center and gap for the two-line Brownian Pitman transform -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The orthonormal center coordinate of two independent Brownian paths. -/
@[expose] def normalizedBrownianCenter (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  (√2)⁻¹ • (p.1+p.2)

/-- The orthonormal difference, with the sign used in the tropical transform. -/
@[expose] def normalizedBrownianDifference (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  (√2)⁻¹ • (p.2-p.1)

theorem measurable_normalizedBrownianCenter : Measurable normalizedBrownianCenter :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval t).comp measurable_fst).add
      ((ContinuousMap.measurable_eval t).comp measurable_snd)).const_mul _

theorem measurable_normalizedBrownianDifference : Measurable normalizedBrownianDifference :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval t).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval t).comp measurable_fst)).const_mul _

private abbrev Ω := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
private abbrev μ : Measure Ω := brownianPathLaw.prod brownianPathLaw
private def X (t : ℝ≥0) (p : Ω) : ℝ := p.1 t
private def Y (t : ℝ≥0) (p : Ω) : ℝ := p.2 t

private theorem isPreBrownianReal_X : IsPreBrownianReal X μ := ⟨fun I ↦
  (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw I).comp measurePreserving_fst.hasLaw⟩

private theorem isPreBrownianReal_Y : IsPreBrownianReal Y μ := ⟨fun I ↦
  (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw I).comp measurePreserving_snd.hasLaw⟩

private theorem isGaussianProcess_normalizedCenter_sum_difference : IsGaussianProcess
    (Sum.elim (fun t p ↦ normalizedBrownianCenter p t) (fun t p ↦ normalizedBrownianDifference p t)) μ := by
  classical
  constructor
  intro S
  let t : ℝ≥0 ⊕ ℝ≥0 → ℝ≥0 := Sum.elim id id
  let J := S.image t
  let j (a : S) : J := ⟨t a,Finset.mem_image.mpr ⟨a,a.property,rfl⟩⟩
  let e : ℝ≥0 ⊕ ℝ≥0 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let V (p : Ω) := (J.restrict (fun s ↦ X s p),J.restrict (fun s ↦ Y s p))
  have hx : HasGaussianLaw (fun p : Ω ↦ J.restrict (fun s ↦ X s p)) μ :=
    isPreBrownianReal_X.isGaussianProcess.hasGaussianLaw J
  have hy : HasGaussianLaw (fun p : Ω ↦ J.restrict (fun s ↦ Y s p)) μ :=
    isPreBrownianReal_Y.isGaussianProcess.hasGaussianLaw J
  have hI : IndepFun (fun p : Ω ↦ J.restrict (fun s ↦ X s p)) (fun p : Ω ↦ J.restrict (fun s ↦ Y s p)) μ :=
    indepFun_prod (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _)
      (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _)
  let L : ((J → ℝ) × (J → ℝ)) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun f a ↦ (√2)⁻¹*(f.2 (j a)+e a*f.1 (j a))
      map_add' := by intro v w; funext a; simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply]; ring
      map_smul' := by
        intro c v
        funext a
        change (√2)⁻¹*(c*v.2 (j a)+e a*(c*v.1 (j a))) = c*((√2)⁻¹*(v.2 (j a)+e a*v.1 (j a)))
        ring }
  have hV : HasGaussianLaw V μ := hI.hasGaussianLaw hx hy
  convert hV.map_fun L.toContinuousLinearMap using 1
  funext p a
  change Sum.elim (fun t p ↦ normalizedBrownianCenter p t) (fun t p ↦ normalizedBrownianDifference p t) a p =
    (√2)⁻¹*(Y (t a) p+e a*X (t a) p)
  obtain ⟨a,ha⟩ := a
  cases a <;> simp [normalizedBrownianCenter,normalizedBrownianDifference,e,t,X,Y,add_comm,sub_eq_add_neg] <;> ring

private theorem covariance_normalizedCenter_difference_zero (s t : ℝ≥0) :
    cov[(fun p ↦ normalizedBrownianCenter p s),(fun p ↦ normalizedBrownianDifference p t);μ] = 0 := by
  have hX (u) : MemLp (X u) 2 μ := isPreBrownianReal_X.isGaussianProcess.hasGaussianLaw_eval u |>.memLp_two
  have hY (u) : MemLp (Y u) 2 μ := isPreBrownianReal_Y.isGaussianProcess.hasGaussianLaw_eval u |>.memLp_two
  have hXY : cov[X s,Y t;μ] = 0 := covariance_fst_snd_prod
    (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hYX : cov[Y s,X t;μ] = 0 := by
    rw [covariance_comm]
    exact covariance_fst_snd_prod
      (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  change cov[fun p ↦ (√2)⁻¹*(X s p+Y s p),fun p ↦ (√2)⁻¹*(Y t p-X t p);μ] = 0
  rw [covariance_const_mul_left,covariance_const_mul_right]
  change (√2)⁻¹*((√2)⁻¹*cov[X s+Y s,Y t-X t;μ]) = 0
  rw [covariance_sub_right ((hX s).add (hY s)) (hY t) (hX t),
    covariance_add_left (hX s) (hY s) (hY t),covariance_add_left (hX s) (hY s) (hX t),
    hXY,hYX,isPreBrownianReal_X.covariance_eval,isPreBrownianReal_Y.covariance_eval]
  ring

private theorem comap_continuousMap_all_eval :
    MeasurableSpace.comap ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) inferInstance =
      (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
  change MeasurableSpace.comap ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) MeasurableSpace.pi =
    ContinuousMap.measurableSpace
  rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup,ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.comap_comp,Function.comp_def]

/-- The entire normalized center and difference paths are independent. -/
theorem indepFun_normalizedBrownianCenter_difference : IndepFun normalizedBrownianCenter
    normalizedBrownianDifference (brownianPathLaw.prod brownianPathLaw) := by
  have h := isGaussianProcess_normalizedCenter_sum_difference.indepFun_of_covariance_eq_zero
    (fun t ↦ ((ContinuousMap.measurable_eval t).comp measurable_normalizedBrownianCenter).aemeasurable)
    (fun t ↦ ((ContinuousMap.measurable_eval t).comp measurable_normalizedBrownianDifference).aemeasurable)
    covariance_normalizedCenter_difference_zero
  change IndepFun (((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) ∘ normalizedBrownianCenter)
    (((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) ∘ normalizedBrownianDifference) μ at h
  unfold IndepFun ProbabilityTheory.Kernel.IndepFun at h ⊢
  simpa only [← MeasurableSpace.comap_comp,comap_continuousMap_all_eval] using h

/-- Orthogonal center-gap change of coordinates preserves the product Brownian law. -/
theorem map_normalizedBrownianCenter_difference :
    (brownianPathLaw.prod brownianPathLaw).map
      (fun p ↦ (normalizedBrownianCenter p,normalizedBrownianDifference p)) =
      brownianPathLaw.prod brownianPathLaw := by
  let D (p : Ω) := (√2)⁻¹ • (p.1-p.2)
  let R (p : Ω) := (p.2,p.1)
  let N (p : Ω) := (p.1,-p.2)
  have mR : Measurable R := measurable_snd.prodMk measurable_fst
  have mN : Measurable N := measurable_fst.prodMk (measurePreserving_neg_brownianPath.measurable.comp measurable_snd)
  have mD : Measurable D := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval t).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval t).comp measurable_snd)).const_mul _
  have hR : μ.map R = μ := Measure.prod_swap
  have hN : μ.map N = μ := by
    change μ.map (Prod.map id (fun p : C(ℝ≥0,ℝ) ↦ -p)) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurePreserving_neg_brownianPath.measurable,
      Measure.map_id,measurePreserving_neg_brownianPath.map_eq]
  have hD : μ.map D = brownianPathLaw := map_brownianPathLaw_prod_normalized_difference
  have hC : μ.map normalizedBrownianCenter = brownianPathLaw := by
    have he : normalizedBrownianCenter = D ∘ N := by
      funext p
      simp only [normalizedBrownianCenter,D,N,Function.comp_apply,sub_neg_eq_add]
    rw [he,← Measure.map_map mD mN,hN,hD]
  have hG : μ.map normalizedBrownianDifference = brownianPathLaw := by
    change μ.map (D ∘ R) = _
    rw [← Measure.map_map mD mR,hR,hD]
  rw [indepFun_normalizedBrownianCenter_difference.map_prod_eq_prod_map_map
    measurable_normalizedBrownianCenter.aemeasurable measurable_normalizedBrownianDifference.aemeasurable,hC,hG]

end HalfSpaceKPZ.Polymer
