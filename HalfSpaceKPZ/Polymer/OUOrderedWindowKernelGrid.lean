module

public import HalfSpaceKPZ.Polymer.OUBridgeTimeMajorGrid
public import HalfSpaceKPZ.Polymer.OUOrderedWindowKernel

/-! # Ascending finite reads of the descending ordered OU window kernel -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {n k : ℕ}

private theorem strictAnti_iff_strictMono_rev (x : Fin n → ℝ) :
    StrictAnti x ↔ StrictMono (x ∘ Fin.revPerm) := by
  constructor
  · intro h i j hij
    exact h (Fin.rev_lt_rev.mpr hij)
  · intro h i j hij
    have he := h (Fin.rev_lt_rev.mpr hij)
    simpa only [Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev] using he

/-- Evaluate the descending OU window kernel and reverse ranks at each
observation time to recover the ascending all-configuration grid density. -/
theorem map_ouOrderedBridgeWindowKernel_ascendingGrid_eq_withDensity
    {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin n → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    (ouOrderedBridgeWindowKernel n hT (x,y)).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun j i ↦ p i.rev (τ j)) =
      volume.withDensity ({z : Fin k → Fin n → ℝ | ∀ j, StrictMono (z j)}.indicator
        (fun z ↦ ENNReal.ofReal (timeMajorOUBridgeGridDensity T τ (x ∘ Fin.revPerm) (y ∘ Fin.revPerm) z))) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let R (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) := p i.rev
  let B (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) := ornsteinUhlenbeckBridgePath T (x i) (y i) (p i)
  let F := B ∘ R
  let E (p : Fin n → C(ℝ≥0,ℝ)) (j : Fin k) (i : Fin n) := p i.rev (τ j)
  let S : Set (Fin n → C(ℝ≥0,ℝ)) := {p | ∀ t ≤ T, StrictAnti (fun i ↦ p i t)}
  have mR : Measurable R := Measurable.of_eval fun i ↦ measurable_pi_apply i.rev
  have mB : Measurable B := Measurable.of_eval fun i ↦
    (measurable_ornsteinUhlenbeckBridgePath T (x i) (y i)).comp (measurable_pi_apply i)
  have mF : Measurable F := mB.comp mR
  have mE : Measurable E := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (τ j)).comp (measurable_pi_apply i.rev)
  have heR : R = MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ C(ℝ≥0,ℝ)) Fin.revPerm := by
    funext p i
    simpa only [R,Fin.revPerm_apply,Fin.rev_rev] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ C(ℝ≥0,ℝ)) Fin.revPerm p i.rev).symm
  have hR : μ.map R = μ := by
    rw [heR]
    exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ brownianPathLaw) Fin.revPerm).map_eq
  have hν : μ.map F = ouOrderedBridgeReference T x y := by
    unfold F
    rw [← Measure.map_map mB mR,hR]
    have hP (i : Fin n) : IsProbabilityMeasure (brownianPathLaw.map (ornsteinUhlenbeckBridgePath T (x i) (y i))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_ornsteinUhlenbeckBridgePath _ _ _).aemeasurable).2 inferInstance
    exact Measure.pi_map_pi fun i ↦ (measurable_ornsteinUhlenbeckBridgePath T (x i) (y i)).aemeasurable
  have mS : MeasurableSet S := by
    have hS : S = R ⁻¹' brownianChamberSurvival 0 T := by
      ext p
      change (∀ t ≤ T, StrictAnti (fun i ↦ p i t)) ↔ ∀ t ≤ T, StrictMono (fun i : Fin n ↦ (0 : ℝ)+p i.rev t)
      simp only [zero_add]
      exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ strictAnti_iff_strictMono_rev (fun i ↦ p i t)
    rw [hS]
    exact (measurableSet_brownianChamberSurvival 0 hT).preimage mR
  have hS : F ⁻¹' S = ouBridgeChamberSurvival T (x ∘ Fin.revPerm) (y ∘ Fin.revPerm) := by
    ext p
    change (∀ t ≤ T, StrictAnti (fun i ↦ ornsteinUhlenbeckBridgePath T (x i) (y i) (p i.rev) t)) ↔ _
    rw [ouBridgeChamberSurvival]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ by
      have he : (fun i : Fin n ↦ ornsteinUhlenbeckBridgePath T (x i) (y i) (p i.rev) t) ∘ Fin.revPerm =
          fun i ↦ ornsteinUhlenbeckBridgePath T ((x ∘ Fin.revPerm) i) ((y ∘ Fin.revPerm) i) (p i) t := by
        funext i
        simp only [Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev]
      rw [strictAnti_iff_strictMono_rev,he]
  rw [ouOrderedBridgeWindowKernel_apply_of_strictAnti hT x y hx hy]
  change (((ouOrderedBridgeReference T x y) S)⁻¹ • (ouOrderedBridgeReference T x y).restrict S).map E = _
  rw [← hν,Measure.map_apply mF mS,Measure.restrict_map mF mS,
    ← Measure.map_smul _ mF.aemeasurable,Measure.map_map mE mF,hS]
  have hRead : E ∘ F = fun p j i ↦
      ornsteinUhlenbeckBridgePath T ((x ∘ Fin.revPerm) i) ((y ∘ Fin.revPerm) i) (p i) (τ j) := by
    funext p j i
    simp only [E,F,B,R,Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev]
  rw [hRead]
  exact map_ouBridgeFamily_interiorGrid_cond_survival_eq_ordered_timeMajor hT τ hτ hBetween
    (x ∘ Fin.revPerm) (y ∘ Fin.revPerm) ((strictAnti_iff_strictMono_rev x).1 hx) ((strictAnti_iff_strictMono_rev y).1 hy)

end HalfSpaceKPZ.Polymer
