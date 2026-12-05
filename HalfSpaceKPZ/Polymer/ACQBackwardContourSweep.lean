module

public import HalfSpaceKPZ.Polymer.ACQBackwardContourCell
public import HalfSpaceKPZ.Polymer.ACQBackwardGammaComposition
import HalfSpaceKPZ.Polymer.ACQBackwardSineCell

/-! # The Gamma and sine residues from each backward Mellin shift -/

public section

open Complex MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem backwardOppositePoint_eq_vertical (t : ℝ) :
    backwardOppositePoint t = initialVerticalPoint (1/2) t := by
  norm_num [backwardOppositePoint, initialVerticalPoint]

/-- The difference of consecutive negatively oriented far contours equals the
crossed sine residue and that residue composed with the initial split kernel. -/
theorem farLeftMellinKernel_succ_sub (n J : ℕ) {γ r : ℝ}
    (hγ : 3/2 ≤ γ) (hr : 0 < r) (t' t : ℝ) :
    farLeftMellinKernel (n+1) γ r (J+1) t' t-farLeftMellinKernel (n+1) γ r J t' t =
      backwardSineResidueKernel (n+1) (J+1) γ r t' t+
      ∫ y : ℝ, backwardSineResidueKernel (n+1) (J+1) γ r t' y*
        initialHomogeneousSplitKernel n γ r y t := by
  let m := J+1
  have hm : 0 < m := Nat.succ_pos J
  let w := backwardOppositePoint t
  let w' := backwardOppositePoint t'
  have hw : w.re = 1/2 := backwardOppositePoint_re _
  have hw' : w'.re = 1/2 := backwardOppositePoint_re _
  let H := backwardContourCellIntegrand (n+1) m γ r w w'
  let V (a : ℝ) := ∫ y : ℝ, H (initialVerticalPoint a y)
  let A := backwardContourCellAmplitude (n+1) m γ r 0 w w'
  let P : ℂ := 2*(Real.pi:ℂ)
  let L : ℂ := (-1:ℂ)^m*P⁻¹^2
  have hGap : (3/4:ℝ) < w'.re+(m:ℝ) := by
    have hM : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨hA,C,_,hBound⟩ := backwardContourCellAmplitude_properties (n+1) m
    (γ := γ) (r := r) (δ := 0) (a := 1/4) (b := 3/4) w w'
      (by norm_num) (by linarith) (by norm_num) (by linarith) hGap
  have hSine : V (3/4)-V (1/4) = P*A w := by
    unfold V H
    simp_rw [backwardContourCellIntegrand_eq_sine_mul_amplitude]
    exact verticalIntegral_sub_sineCell A hw hA hBound
  have hGamma : (∮ z in C(0,1/4), H z) = I*(V (1/4)-V (-(1/4))) :=
    circleIntegral_backwardContourCell_eq_gamma_verticalSub n m hγ r w w' hw hw'
  have hComp :
      (∫ y : ℝ, backwardSineResidueKernel (n+1) m γ r t' y*
        initialHomogeneousSplitKernel n γ r y t) =
      L*(V (1/4)-V (-(1/4))) := by
    rw [integral_backwardSineResidueKernel_mul_initialSplit n m hm hγ]
    change L*I⁻¹*(∮ z in C(0,1/4), H z) = _
    rw [hGamma,mul_assoc L,← mul_assoc I⁻¹,inv_mul_cancel₀ I_ne_zero,one_mul]
  have hRes :
      backwardSineResidueKernel (n+1) m γ r t' t = L*(V (3/4)-V (1/4)) := by
    rw [hSine]
    unfold A
    rw [backwardContourCellAmplitude_at_opposite (n+1) m hγ hw]
    unfold L backwardSineResidueKernel
    change P⁻¹*(-1:ℂ)^m*backwardMellinRatio (n+1) m γ r w/(w'-w+(m:ℂ)) =
      (-1:ℂ)^m*P⁻¹^2*(P*(backwardMellinRatio (n+1) m γ r w*(w'+(m:ℂ)-w)⁻¹))
    rw [show w'-w+(m:ℂ) = w'+(m:ℂ)-w by ring]
    have hP : P ≠ 0 := by
      unfold P
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hP]
  have hLeft : farLeftMellinKernel (n+1) γ r m t' t = -L*V (-(1/4)) := by
    have he : -(m:ℝ)-1/4 = -(1/4:ℝ)-(m:ℝ) := by ring
    unfold farLeftMellinKernel farLeftMellinPoint
    rw [he,← backwardOppositePoint_eq_vertical,← backwardOppositePoint_eq_vertical]
    rw [integral_logGammaContourPair_sub_nat_eq_backwardContourCell (n+1) m hr (by norm_num)
      (by linarith)]
    change (-1:ℂ)*P⁻¹^2*((-1:ℂ)^m*V (-(1/4))) = _
    unfold L
    ring
  have hRight : farLeftMellinKernel (n+1) γ r J t' t = -L*V (3/4) := by
    have he : -(J:ℝ)-1/4 = (3/4:ℝ)-(m:ℝ) := by
      unfold m
      push_cast
      ring
    unfold farLeftMellinKernel farLeftMellinPoint
    rw [he,← backwardOppositePoint_eq_vertical,← backwardOppositePoint_eq_vertical]
    rw [integral_logGammaContourPair_sub_nat_eq_backwardContourCell (n+1) m hr (by norm_num)
      (by linarith)]
    change (-1:ℂ)*P⁻¹^2*((-1:ℂ)^m*V (3/4)) = _
    unfold L
    ring
  change farLeftMellinKernel (n+1) γ r m t' t-farLeftMellinKernel (n+1) γ r J t' t =
    backwardSineResidueKernel (n+1) m γ r t' t+
      ∫ y : ℝ, backwardSineResidueKernel (n+1) m γ r t' y*
        initialHomogeneousSplitKernel n γ r y t
  rw [hLeft,hRight,hComp,hRes]
  ring

end HalfSpaceKPZ.Polymer
