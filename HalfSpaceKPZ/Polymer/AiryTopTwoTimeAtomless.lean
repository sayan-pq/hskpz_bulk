module

public import HalfSpaceKPZ.Polymer.KPZHardPointAtomless
public import HalfSpaceKPZ.Polymer.KPZHardAiryIdentification

/-! # Atomless two-time differences of the parabolic Airy top line -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- At distinct times the top-line difference avoids every prescribed
real value, by resampling a window that contains just the first time. -/
theorem ae_parabolicAiryRankedPathLaw_top_sub_ne {s t : ℝ} (hst : s ≠ t) (d : ℝ) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, f 0 s-f 0 t ≠ d := by
  let r : ℝ≥0 := ⟨|t-s|/2,div_nonneg (abs_nonneg _) (by norm_num)⟩
  let a : ℝ := s-r
  let T : ℝ≥0 := 2*r
  have hr : 0 < r := by
    have hP : 0 < |t-s| := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
    exact_mod_cast (half_pos hP)
  have hrT : r < T := by dsimp [T]; exact lt_two_mul_self hr
  have ht : t ∈ (Iic a ∪ Ici (a+(T:ℝ))) := by
    rcases lt_or_gt_of_ne hst with h | h
    · apply Or.inr
      change s-|t-s|/2+2*(|t-s|/2) ≤ t
      rw [abs_of_pos (sub_pos.mpr h)]
      linarith
    · apply Or.inl
      change t ≤ s-|t-s|/2
      rw [abs_of_neg (sub_neg.mpr h)]
      linarith
  let tq : OYSpatialOutsideTime a T := ⟨t,ht⟩
  let rq : Iic T := ⟨r,hrT.le⟩
  let hT := hr.trans hrT
  let E := oySpatialTopBlockExterior 0 a T
  let I := oySpatialTopBlockWindow 0 a T
  let K := kpzHardKernel 0 a hT
  let q (e : OYSpatialTopBlockExterior 0 a T) := e.2 0 tq+d
  let H (f : Fin 1 → C(Iic T,ℝ)) := f 0 rq
  let A := {p : OYSpatialTopBlockExterior 0 a T × (Fin 1 → C(Iic T,ℝ)) | H p.2 ≠ q p.1}
  have mR : Measurable (fun e : OYSpatialTopBlockExterior 0 a T ↦ e.2) := measurable_snd
  have mq : Measurable q := (((ContinuousMap.measurable_eval tq).comp (measurable_pi_apply (0:Fin 1))).comp mR).add_const _
  have mH : Measurable H := (ContinuousMap.measurable_eval rq).comp (measurable_pi_apply (0:Fin 1))
  have mA : MeasurableSet A := (measurableSet_eq_fun (mH.comp measurable_snd) (mq.comp measurable_fst)).compl
  have hJ : parabolicAiryRankedPathLaw.map (fun f ↦ (E f,I f)) = (parabolicAiryRankedPathLaw.map E).compProd K :=
    parabolicAiryRankedPathLaw_kpzHardGibbs 0 a T hT
  have hSec : ∀ᵐ p ∂parabolicAiryRankedPathLaw.map E, ∀ᵐ f ∂K p, (p,f) ∈ A :=
    Eventually.of_forall fun p ↦ by
      unfold K
      rw [kpzHardKernel_apply_eq_prefix 0 0 a hT,kpzHardPrefixKernel_apply]
      exact ae_hardWindow_ne_at (by positivity) hr hrT _ 0 (q p)
  have hAE := (Measure.ae_compProd_iff mA).mpr hSec
  rw [← hJ,ae_map_iff ((measurable_oySpatialTopBlockExterior 0 a T).prodMk
    (continuous_oySpatialTopBlockWindow 0 a T).measurable).aemeasurable mA] at hAE
  filter_upwards [hAE] with f hf
  have hS : a+(r:ℝ) = s := by unfold a; ring
  change f 0 (a+(r:ℝ)) ≠ f 0 t+d at hf
  rw [hS] at hf
  exact fun hh ↦ hf (by linarith)

/-- A pair at distinct times gives probability zero to the diagonal,
whereas the coincident-time readout gives it probability one. -/
theorem parabolicAiryRankedPathLaw_top_pair_ne_diagonal {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    parabolicAiryRankedPathLaw.map (fun f i ↦ f 0 (y i)) ≠
      parabolicAiryRankedPathLaw.map (fun f (_ : Fin 2) ↦ f 0 0) := by
  let Δ := {z : Fin 2 → ℝ | z 0 = z 1}
  have mΔ : MeasurableSet Δ := measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  let E (f : ℕ → C(ℝ,ℝ)) (i : Fin 2) := f 0 (y i)
  let D (f : ℕ → C(ℝ,ℝ)) (_ : Fin 2) := f 0 0
  have mE : Measurable E := Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (y i)).comp (measurable_pi_apply 0)
  have mD : Measurable D := Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval (0:ℝ)).comp (measurable_pi_apply 0)
  have hE : parabolicAiryRankedPathLaw.map E Δ = 0 := by
    have h : ∀ᵐ f ∂parabolicAiryRankedPathLaw, E f 0 ≠ E f 1 := by
      filter_upwards [ae_parabolicAiryRankedPathLaw_top_sub_ne hy 0] with f hf he
      exact hf (sub_eq_zero.mpr he)
    rw [Measure.map_apply mE mΔ]
    change parabolicAiryRankedPathLaw {f | E f 0 = E f 1} = 0
    simpa only [not_not] using (ae_iff.mp h)
  have hD : parabolicAiryRankedPathLaw.map D Δ = 1 := by
    rw [Measure.map_apply mD mΔ,show D ⁻¹' Δ = univ from eq_univ_of_forall (fun _ ↦ rfl),measure_univ]
  intro he
  exact zero_ne_one (hE.symm.trans ((congrArg (fun μ : Measure (Fin 2 → ℝ) ↦ μ Δ) he).trans hD))

end HalfSpaceKPZ.Polymer
