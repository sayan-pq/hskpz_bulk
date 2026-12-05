module

public import HalfSpaceKPZ.Polymer.MatsumotoYorBrownianGrid
public import HalfSpaceKPZ.Probability.DyadicEighthHolder
import HalfSpaceKPZ.Probability.GaussianStein

/-! # Almost-sure local Hölder bounds for the half-variance Brownian driver -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem hasLaw_matsumotoYorBrownianLaw_sub (s t : ℝ≥0) :
    HasLaw (fun p : C(ℝ≥0,ℝ) ↦ p s-p t) (gaussianReal 0 (nnDist (s/2) (t/2)))
      matsumotoYorBrownianLaw := by
  let E (p : C(ℝ≥0,ℝ)) := p.comp ⟨fun t ↦ t/2,continuous_id.div_const 2⟩
  let f (p : C(ℝ≥0,ℝ)) := p s-p t
  have mE : Measurable E := ContinuousMap.measurable_iff_eval.mpr
    fun _ ↦ ContinuousMap.measurable_eval _
  have mf : Measurable f := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  refine ⟨mf.aemeasurable,?_⟩
  change matsumotoYorBrownianLaw.map f = _
  rw [←map_brownianPathLaw_halfTime_eq_matsumotoYorBrownianLaw,Measure.map_map mf mE]
  exact (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw_sub (s/2) (t/2)).map_eq

/-- The eighth moment of each increment is the exact centered Gaussian
eighth moment at one half of the time difference. -/
theorem matsumotoYorBrownianLaw_eighth_increment (s t : ℝ≥0) :
    Integrable (fun p : C(ℝ≥0,ℝ) ↦ (p s-p t)^8) matsumotoYorBrownianLaw ∧
      (∫ p : C(ℝ≥0,ℝ), (p s-p t)^8 ∂matsumotoYorBrownianLaw) =
        105*(dist (s:ℝ) (t:ℝ)/2)^4 := by
  let v := nnDist (s/2) (t/2)
  have hLaw := hasLaw_matsumotoYorBrownianLaw_sub s t
  have hv : (v:ℝ) = dist (s:ℝ) (t:ℝ)/2 := by
    change dist (s/2) (t/2) = _
    rw [NNReal.dist_eq,Real.dist_eq]
    simp only [NNReal.coe_div, NNReal.coe_ofNat]
    rw [←sub_div,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
  have hMeas : Measurable (fun z : ℝ ↦ z^8) := measurable_id.pow_const _
  refine ⟨hLaw.integrable_comp (integrable_pow_centeredGaussianReal v 8),?_⟩
  calc
    _ = ∫ z, z^8 ∂gaussianReal 0 v := hLaw.integral_comp hMeas.aestronglyMeasurable
    _ = _ := by rw [integral_gaussianReal_eighth,hv]

/-- The hidden Brownian driver has a compact-window Hölder exponent
strictly greater than one third. -/
theorem ae_matsumotoYorBrownianLaw_holder (T : ℝ≥0) :
    ∀ᵐ p : C(ℝ≥0,ℝ) ∂matsumotoYorBrownianLaw, ∃ K ≥ (0:ℝ),
      ∀ s ≤ T, ∀ t ≤ T, |p s-p t| ≤ K * |(s:ℝ)-t|^(17/48:ℝ) := by
  by_cases hT : T = 0
  · subst T
    exact ae_of_all _ fun p ↦ ⟨0,le_rfl,by simp⟩
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hT)
  let X (s : ℝ) (p : C(ℝ≥0,ℝ)) := p (T*s.toNNReal)
  have hCont : ∀ᵐ p ∂matsumotoYorBrownianLaw, Continuous (fun s ↦ X s p) :=
    ae_of_all _ fun p ↦ p.continuous.comp (continuous_real_toNNReal.const_mul T)
  have hM (s : ℝ) (hs : s ∈ Icc (0:ℝ) (0+1)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (0+1)) :
      Integrable (fun p ↦ (X s p-X t p)^8) matsumotoYorBrownianLaw ∧
        (∫ p, (X s p-X t p)^8 ∂matsumotoYorBrownianLaw) ≤
          (105*((T:ℝ)/2)^4)*dist s t^4 := by
    obtain ⟨hI,hB⟩ := matsumotoYorBrownianLaw_eighth_increment (T*s.toNNReal) (T*t.toNNReal)
    refine ⟨hI, le_of_eq (hB.trans ?_)⟩
    simp only [NNReal.coe_mul,Real.coe_toNNReal _ hs.1,Real.coe_toNNReal _ ht.1,Real.dist_eq,
      ←mul_sub,abs_mul,abs_of_pos hT']
    ring
  filter_upwards [ae_holderOn_unitInterval_of_eighthMoment hCont 0 (by positivity) hM] with p hp
  obtain ⟨K,hK,hp⟩ := hp
  refine ⟨K*(T:ℝ)⁻¹^(17/48:ℝ), by positivity,?_⟩
  intro s hs t ht
  have hMem (u : ℝ≥0) (hu : u ≤ T) : (u:ℝ)/(T:ℝ) ∈ Icc (0:ℝ) (0+1) := by
    refine ⟨by positivity,?_⟩
    rw [zero_add,div_le_one hT']
    exact_mod_cast hu
  have hX (u : ℝ≥0) : X ((u:ℝ)/(T:ℝ)) p = p u := by
    unfold X
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity)]
    field_simp
  have h := hp ((s:ℝ)/(T:ℝ)) (hMem s hs) ((t:ℝ)/(T:ℝ)) (hMem t ht)
  rw [hX,hX,←sub_div,abs_div,abs_of_pos hT',div_eq_inv_mul,Real.mul_rpow (by positivity)
    (abs_nonneg _),←mul_assoc] at h
  exact h

end HalfSpaceKPZ.Polymer
