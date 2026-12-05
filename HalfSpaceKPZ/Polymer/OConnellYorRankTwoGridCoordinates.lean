module

public import HalfSpaceKPZ.Polymer.BrownianTodaRankTwoFactorization
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Lebesgue change of coordinates for the two-line ranked grid -/

noncomputable section
public section

open MeasureTheory
open scoped ENNReal Matrix

namespace HalfSpaceKPZ.Polymer

/-- The ordered coordinates obtained from a centre and signed half-gap. -/
@[expose] def oyRankTwoRow (c x : ℝ) : Fin 2 → ℝ := ![c+x,c-x]

theorem measurable_oyRankTwoRow :
    Measurable (fun p : ℝ × ℝ ↦ oyRankTwoRow p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_fst.add measurable_snd
  · exact measurable_fst.sub measurable_snd

/-- The invertible centre and half-gap change of coordinates on one row. -/
@[expose] def oyRankTwoRowEquiv : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun p := oyRankTwoRow p.1 p.2
  invFun y := (brownianTodaRankTwoCenter y,brownianTodaRankTwoRelative y)
  left_inv p := by
    ext <;> simp only [oyRankTwoRow,brownianTodaRankTwoCenter,brownianTodaRankTwoRelative,
      Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring
  right_inv y := by
    funext i
    fin_cases i
    · change (y 0+y 1)/2+(y 0-y 1)/2 = y 0
      ring
    · change (y 0+y 1)/2-(y 0-y 1)/2 = y 1
      ring
  measurable_toFun := measurable_oyRankTwoRow
  measurable_invFun := (((measurable_pi_apply 0).add (measurable_pi_apply 1)).div_const 2).prodMk
    (((measurable_pi_apply 0).sub (measurable_pi_apply 1)).div_const 2)

theorem map_oyRankTwoRowEquiv_volume :
    (volume : Measure (ℝ × ℝ)).map oyRankTwoRowEquiv = (2:ℝ≥0∞)⁻¹ • volume := by
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,-1]
  have hA : (⇑A.mulVecLin : (Fin 2 → ℝ) → Fin 2 → ℝ) = oyRankTwoRowEquiv ∘ E := by
    funext z i
    fin_cases i <;>
      simp [A,oyRankTwoRowEquiv,E,MeasurableEquiv.piFinTwo_apply,oyRankTwoRow,Matrix.mulVec,dotProduct,
        Fin.sum_univ_two,sub_eq_add_neg]
  have hD : A.det = -2 := by norm_num [A,Matrix.det_fin_two]
  have hVol : (volume : Measure (Fin 2 → ℝ)).map E = volume :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))).map_eq
  rw [←hVol,Measure.map_map oyRankTwoRowEquiv.measurable E.measurable,←hA,
    Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hD]; norm_num),hD]
  rw [show |(-2:ℝ)⁻¹| = (2:ℝ)⁻¹ by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- Simultaneously change each pair of centre and half-gap coordinates
to its two ranked observations. -/
@[expose] def oyRankTwoGridEquiv (k : ℕ) :
    ((Fin k → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin k → Fin 2 → ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm.trans
    (MeasurableEquiv.piCongrRight (fun _ ↦ oyRankTwoRowEquiv))

theorem oyRankTwoGridEquiv_apply (k : ℕ) (z : (Fin k → ℝ) × (Fin k → ℝ)) (j : Fin k) :
    oyRankTwoGridEquiv k z j = oyRankTwoRow (z.1 j) (z.2 j) := rfl

theorem oyRankTwoGridEquiv_symm_apply (k : ℕ) (z : Fin k → Fin 2 → ℝ) :
    (oyRankTwoGridEquiv k).symm z =
      (fun j ↦ brownianTodaRankTwoCenter (z j),fun j ↦ brownianTodaRankTwoRelative (z j)) := rfl

/-- There is one factor of one half from the row Jacobian at each
observation time. -/
theorem map_oyRankTwoGridEquiv_volume (k : ℕ) :
    (volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).map (oyRankTwoGridEquiv k) =
      ((2:ℝ≥0∞)⁻¹)^k • volume := by
  let F := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm
  let E := oyRankTwoRowEquiv
  let c : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹
  have hF : MeasurePreserving F volume volume :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm _
  have hn : ∀ _ : Fin k, SigmaFinite ((volume : Measure (ℝ × ℝ)).map E) := fun _ ↦ E.sigmaFinite_map
  have hc : ∀ _ : Fin k, SigmaFinite (c • (volume : Measure (Fin 2 → ℝ))) := fun _ ↦
    map_oyRankTwoRowEquiv_volume ▸ E.sigmaFinite_map
  have mE : Measurable (fun (z : Fin k → ℝ × ℝ) j ↦ E (z j)) :=
    Measurable.of_eval fun j ↦ E.measurable.comp (measurable_pi_apply j)
  change ((volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).map
    ((fun (z : Fin k → ℝ × ℝ) j ↦ E (z j)) ∘ F)) = _
  rw [←Measure.map_map mE F.measurable,hF.map_eq,volume_pi,
    Measure.pi_map_pi (hμ := hn) (fun (_ : Fin k) ↦ E.measurable.aemeasurable)]
  simp_rw [show (volume : Measure (ℝ × ℝ)).map E = c • volume from map_oyRankTwoRowEquiv_volume]
  refine @Measure.pi_eq (Fin k) (fun _ ↦ Fin 2 → ℝ) _ _ (fun _ ↦ c • volume) hc _ ?_
  intro S mS
  rw [smul_apply,smul_eq_mul,show (volume : Measure (Fin k → Fin 2 → ℝ)) =
    Measure.pi (fun _ : Fin k ↦ volume) from volume_pi,Measure.pi_pi]
  simp only [smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]
  rfl

end HalfSpaceKPZ.Polymer
