import AggarwalHuang.CompactSourceMixtureLimit
import SixVertexJams.DysonMotionScaling

/-!
# Dilation of the exact random-source mixture

Scaling every observed coordinate by a positive factor scales the
source by the same factor and the Dyson time by its square.  The
almost-everywhere source interval and compact support scale with it.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

theorem dysonSourceMixture_map_mul {n : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) :
    (dysonSourceMixture ht R).map
        (fun (z : Fin n → ℝ) (i : Fin n) => c * z i) =
      dysonSourceMixture (mul_pos (sq_pos_of_pos hc) ht)
        (R.map (scaleChamberPoint c hc.le)) := by
  let S (z : Fin n → ℝ) : Fin n → ℝ := fun i => c*z i
  have hS : Measurable S := (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  have hC := (continuous_scaleChamberPoint (n := n) c hc.le).measurable
  apply Subtype.ext
  apply Measure.ext
  intro E hE
  change ((dysonSourceMixture ht R : Measure (Fin n → ℝ)).map S) E =
    (dysonSourceMixture (mul_pos (sq_pos_of_pos hc) ht)
      (R.map (scaleChamberPoint c hc.le)) : Measure (Fin n → ℝ)) E
  rw [Measure.map_apply hS hE,dysonSourceMixture_apply ht R (hS hE)]
  rw [dysonSourceMixture_apply (mul_pos (sq_pos_of_pos hc) ht)
    (R.map (scaleChamberPoint c hc.le)) hE]
  change (∫⁻ x,dysonMotionMeasure t x (S ⁻¹' E) ∂(R : Measure (closedChamber n))) =
    ∫⁻ x,dysonMotionMeasure (c^2*t) x E ∂((R : Measure (closedChamber n)).map (scaleChamberPoint c hc.le))
  rw [lintegral_map (measurable_dysonMotionMeasure_source_apply
    (mul_pos (sq_pos_of_pos hc) ht) hE) hC]
  apply lintegral_congr
  intro x
  rw [← dysonMotionMeasure_map_mul hc ht x,Measure.map_apply hS hE]

theorem ae_scaleChamberSource_mem_Icc {n : ℕ} {c a b : ℝ} (hc : 0 < c)
    (R : ProbabilityMeasure (closedChamber n))
    (hR : ∀ᵐ v ∂(R : Measure (closedChamber n)),∀ i,v.val i ∈ Icc a b) :
    ∀ᵐ v ∂(R.map (scaleChamberPoint c hc.le) :
      Measure (closedChamber n)),∀ i,v.val i ∈ Icc (c*a) (c*b) := by
  have hSet : MeasurableSet {v : closedChamber n | ∀ i,v.val i ∈ Icc (c*a) (c*b)} := by
    have hEq : {v : closedChamber n | ∀ i,v.val i ∈ Icc (c*a) (c*b)} =
        ⋂ i : Fin n,{v : closedChamber n | v.val i ∈ Icc (c*a) (c*b)} := by
      ext v
      simp only [mem_setOf_eq,mem_iInter]
    rw [hEq]
    apply MeasurableSet.iInter
    intro i
    exact isClosed_Icc.measurableSet.preimage ((continuous_apply i).comp continuous_subtype_val).measurable
  apply (ae_map_iff (continuous_scaleChamberPoint c hc.le).measurable.aemeasurable hSet).mpr
  exact hR.mono fun v hv i => ⟨mul_le_mul_of_nonneg_left (hv i).1 hc.le,
    mul_le_mul_of_nonneg_left (hv i).2 hc.le⟩

theorem exists_compact_scaledChamberSource_support {n : ℕ} {c : ℝ} (hc : 0 < c)
    (R : ProbabilityMeasure (closedChamber n)) {C : Set (closedChamber n)} (hC : IsCompact C)
    (hR : ∀ᵐ v ∂(R : Measure (closedChamber n)),v ∈ C) :
    ∃ D : Set (closedChamber n),IsCompact D ∧
      ∀ᵐ v ∂(R.map (scaleChamberPoint c hc.le) :
        Measure (closedChamber n)),v ∈ D := by
  let D := scaleChamberPoint c hc.le '' C
  have hD : IsCompact D := hC.image (continuous_scaleChamberPoint c hc.le)
  refine ⟨D,hD,?_⟩
  apply (ae_map_iff (continuous_scaleChamberPoint c hc.le).measurable.aemeasurable hD.measurableSet).mpr
  exact hR.mono fun v hv => ⟨v,hv,rfl⟩

end
end AggarwalHuang
