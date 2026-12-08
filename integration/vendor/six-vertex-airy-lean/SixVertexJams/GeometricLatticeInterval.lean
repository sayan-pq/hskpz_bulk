import SixVertexJams.GeometricLatticeFourier
import SixVertexJams.GeometricContourForward

/-! # Scalar convolution on a space-like geometric Schur path -/

namespace SixVertexJams.SchurProcess

open SixVertexJams.GeometricLPP Set MeasureTheory

noncomputable section

private theorem forwardCoeff_swap (a : ℝ) (P Q : ℕ) (x y : ℤ) :
    pngForwardCoefficient a Q P (x-y) = pngForwardCoefficient a P Q (y-x) := by
  unfold pngForwardCoefficient
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun ij : ℕ × ℕ => if (ij.1:ℤ)-ij.2=x-y
    then geometricTransferCoeff a Q ij.1*geometricTransferCoeff a P ij.2 else 0)]
  apply tsum_congr
  intro ij
  change (if (ij.2:ℤ)-ij.1=x-y then geometricTransferCoeff a Q ij.2*geometricTransferCoeff a P ij.1 else 0) =
    if (ij.1:ℤ)-ij.2=y-x then geometricTransferCoeff a P ij.1*geometricTransferCoeff a Q ij.2 else 0
  simp only [show (ij.2:ℤ)-ij.1=x-y ↔ (ij.1:ℤ)-ij.2=y-x by omega]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- The interval transfer is the coefficient of the convolution of its up and down steps. -/
theorem latticeTransferInterval_geometricStepTransfer_apply {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (dir : ℕ → Bool) (s d : ℕ) (x y : ℤ) :
    latticeTransferInterval (fun i => geometricStepTransfer a ha ha' (dir i)) s d x y =
      pngForwardCoefficient a (geometricIntervalCount dir true s d) (geometricIntervalCount dir false s d)
        (y-x) := by
  let K := latticeTransferInterval (fun i => geometricStepTransfer a ha ha' (dir i)) s d
  let P := geometricIntervalCount dir true s d
  let Q := geometricIntervalCount dir false s d
  let C := (1-a)^(Q+P)
  let Z := pngContourCircle 0
  have hC : C ≠ 0 := (pow_pos (sub_pos.mpr ha') _).ne'
  have hZ (t : ℝ) : ‖Z t‖ = 1 := by simp [Z,norm_pngContourCircle]
  have hF (t : ℝ) :
      pngCircularWave a 0 P y (Z t) / pngCircularWave a Q 0 x (Z t) =
        (C:ℂ)*(Z t^(x-y)*K.symbol (Z t)) := by
    rw [pngCircularWave_div_eq ha ha' (Nat.zero_le Q) (Nat.zero_le P) y x (hZ t),
      Nat.sub_zero, Nat.sub_zero, ← Complex.ofReal_pow]
    have hs := symbol_geometricInterval ha ha' dir s d (hZ t)
    change K.symbol (Z t) = (1-(a:ℂ)*Z t)⁻¹^P*(1-(a:ℂ)/Z t)⁻¹^Q at hs
    rw [hs]
    unfold C
    ring
  have hI := K.integral_symbol_eq (shiftInvariant_geometricInterval ha ha' dir s d) x y
  have hT := pngUnscaledTransition_eq_forwardCoeff ha ha' (Nat.zero_le Q) (Nat.zero_le P) y x
  simp only [Nat.sub_zero] at hT
  rw [forwardCoeff_swap] at hT
  unfold pngUnscaledTransition at hT
  have hμ : MeasurableSet pngAngularInterval := measurableSet_Icc
  rw [integral_indicator hμ] at hT
  change (∫ t in pngAngularInterval, pngCircularWave a 0 P y (Z t) /
    pngCircularWave a Q 0 x (Z t)).re / (2*Real.pi) = C*pngForwardCoefficient a P Q (y-x) at hT
  simp_rw [hF] at hT
  rw [integral_const_mul,hI] at hT
  push_cast at hT
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero,
    zero_mul,add_zero] at hT
  have hEq : C*K x y = C*pngForwardCoefficient a P Q (y-x) := by
    calc
      _ = C*(2*Real.pi*K x y)/(2*Real.pi) := by field_simp [Real.pi_ne_zero]
      _ = _ := hT
  exact mul_left_cancel₀ hC hEq

/-- Position cutoff obtained by summing directions within an interval. -/
theorem geometricIntervalCount_add (dir : ℕ → Bool) (b : Bool) (s d e : ℕ) :
    geometricIntervalCount dir b s (d+e) =
      geometricIntervalCount dir b s d + geometricIntervalCount dir b (s+d) e := by
  induction d generalizing s with
  | zero => simp [geometricIntervalCount]
  | succ d ih =>
    rw [show d+1+e = d+e+1 by omega, geometricIntervalCount, ih, geometricIntervalCount]
    rw [show s+(d+1) = s+1+d by omega]
    omega

end

end SixVertexJams.SchurProcess
