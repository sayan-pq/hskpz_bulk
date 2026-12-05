module

public import HalfSpaceKPZ.Polymer.WhittakerRightBoundaryBarnesProfiles
public import HalfSpaceKPZ.Polymer.WhittakerRightBoundaryPinned

/-! # Pinning the unit-rate right boundary rank step -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 650000

private theorem whittakerBoundaryBarnesLeft_eq_gauge {n : ℕ}
    (ell : Fin (n+2) → ℂ) (c : ℝ) (d : Fin (n+1) → ℝ) :
    whittakerBoundaryBarnesLeft ell c d =
      Complex.exp (-(c:ℂ)*∑ i, (d i:ℂ))*whittakerPinnedUpper ell (-d) := by
  unfold whittakerBoundaryBarnesLeft whittakerPinnedUpper
  let x (i : Fin (n+2)) := -Fin.snoc (α := fun _ ↦ ℝ) (-d) 0 i
  have hS : (∑ i, (x i:ℂ)) = ∑ i, (d i:ℂ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [x,Fin.snoc_castSucc,Fin.snoc_last,Pi.neg_apply,neg_neg,neg_zero,Complex.ofReal_zero,add_zero]
  have h := grskComplexWhittakerIntegral_shift (fun i ↦ -ell i) (c:ℂ) x
  have hSpec : (fun i ↦ -(ell i-(c:ℂ))) = fun i ↦ -ell i+(c:ℂ) := by
    funext i
    ring
  change grskComplexWhittakerIntegral (fun i ↦ -(ell i-(c:ℂ))) x = _
  simpa only [hSpec,hS] using h

private theorem whittakerBoundaryBarnesRight_eq_gauge {n : ℕ} (b c : ℝ) (d : Fin (n+1) → ℝ) :
    whittakerBoundaryBarnesRight b c d =
      Complex.exp ((c:ℂ)*∑ i, (d i:ℂ))*normalizedRightBaxter (2*b) (-d) := by
  let X := Fin (n+1) → ℝ
  let a := 2*b
  let P := whittakerNormalizedRightBoundary n (a:ℂ) 1
  let E := MeasurableEquiv.neg X
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg volume
  have hS (y : X) : bwTrapezoidRightProfile b c (1/2) y =
      Complex.exp ((c:ℂ)*∑ i, (y i:ℂ))*P (-y) := by
    unfold bwTrapezoidRightProfile
    rw [show (2:ℝ)*(1/2) = 1 by norm_num,whittakerRightTrapezoidProfile_eq_character]
    change _* (whittakerLogCharacter (a:ℂ) (-y)*P (-y)) = _
    rw [← mul_assoc]
    congr 1
    unfold whittakerLogCharacter
    have hy (i : Fin (n+1)) : (-y) i = -y i := rfl
    simp only [hy,sum_neg_distrib,← Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_sum]
    congr 1
    unfold a
    push_cast
    ring
  have hK (y : X) : bwStripLink (2*b+c) d y*Complex.exp ((c:ℂ)*∑ i, (y i:ℂ)) =
      Complex.exp ((c:ℂ)*∑ i, (d i:ℂ))*
        whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates (-d)) (whittakerLogCoordinates (-y)) := by
    unfold bwStripLink whittakerBaxterKernel whittakerLogCoordinates
    have hy (i : Fin (n+1)) : (-y) i = -y i := rfl
    have hd (i : Fin (n+1)) : (-d) i = -d i := rfl
    simp only [hy,hd,Real.log_exp,sum_neg_distrib,← Complex.exp_add]
    congr 1
    unfold a
    push_cast
    ring
  unfold whittakerBoundaryBarnesRight bwStripRightStep normalizedRightBaxter
  rw [← hE.integral_comp' (fun z : X ↦ whittakerBaxterKernel (a:ℂ)
    (whittakerLogCoordinates (-d)) (whittakerLogCoordinates z)*P z),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change bwStripLink (2*b+c) d y*bwTrapezoidRightProfile b c (1/2) y =
    Complex.exp ((c:ℂ)*∑ i, (d i:ℂ))*
      (whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates (-d)) (whittakerLogCoordinates (-y))*P (-y))
  rw [hS,← mul_assoc,hK,mul_assoc]

theorem conj_whittakerBoundaryBarnesRight {n : ℕ} (b c : ℝ) (d : Fin (n+1) → ℝ) :
    conj (whittakerBoundaryBarnesRight b c d) = whittakerBoundaryBarnesRight b c d := by
  rw [whittakerBoundaryBarnesRight_eq_gauge]
  have hz : (c:ℂ)*∑ i, (d i:ℂ) = ((c*∑ i, d i:ℝ):ℂ) := by push_cast; rfl
  rw [map_mul,hz,← Complex.ofReal_exp,Complex.conj_ofReal]
  congr 1
  nth_rewrite 1 [← normalizedRightBaxter_ofReal_norm (2*b) (-d)]
  rw [Complex.conj_ofReal,normalizedRightBaxter_ofReal_norm]

/-- The pinned physical rank step is the inner product of the two
square-integrable profiles used for the spectral Barnes evaluation. -/
theorem rightTransform_eq_boundaryBarnesPairing {n : ℕ}
    (ell : Fin (n+2) → ℂ) (b c : ℝ) (hb : 0 < b) (hell : ∀ i, 0 < (ell i).re) :
    whittakerRightTrapezoidTransform ell (b:ℂ) 1 =
      (∏ i, Complex.Gamma (ell i))*∫ d, whittakerBoundaryBarnesLeft ell c d *
        conj (whittakerBoundaryBarnesRight b c d) := by
  rw [rightTransform_eq_pinned ell b hb hell]
  congr 1
  let X := Fin (n+1) → ℝ
  let E := MeasurableEquiv.neg X
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg volume
  rw [← hE.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
  change whittakerPinnedUpper ell (-d)*normalizedRightBaxter (2*b) (-d) =
    whittakerBoundaryBarnesLeft ell c d*conj (whittakerBoundaryBarnesRight b c d)
  rw [conj_whittakerBoundaryBarnesRight,whittakerBoundaryBarnesLeft_eq_gauge,whittakerBoundaryBarnesRight_eq_gauge]
  let z := (c:ℂ)*∑ i, (d i:ℂ)
  rw [neg_mul]
  change _ = (Complex.exp (-z)*whittakerPinnedUpper ell (-d))*
    (Complex.exp z*normalizedRightBaxter (2*b) (-d))
  rw [mul_mul_mul_comm,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

end HalfSpaceKPZ.Polymer
