module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckOrderedBridgeDensity
public import HalfSpaceKPZ.Polymer.BrownianKilledDeterminant

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The Brownian clock Jacobian in the ordered OU bridge determinant -/

noncomputable section

public section

open Finset Matrix Real MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The Brownian clock transforms the killed determinant with one inverse
arrival-space factor per particle. -/
theorem brownianDeterminantTransition_ouBrownianClock {n : ℕ} {s t : ℝ≥0} (hst : s < t)
    (x y : Fin n → ℝ) :
    brownianDeterminantTransition (ouBrownianClock t-ouBrownianClock s)
      (fun i ↦ exp (s:ℝ)*x i) (fun i ↦ exp (t:ℝ)*y i) =
    (exp (t:ℝ))⁻¹^n * ouDeterminantTransition ((t:ℝ)-(s:ℝ)) x y := by
  let C := (exp (t:ℝ))⁻¹
  have hst' : (s:ℝ) < (t:ℝ) := by exact_mod_cast hst
  have hNN : ouBrownianClock s ≤ ouBrownianClock t := ouBrownianClock_strictMono.monotone hst.le
  have hM : (Matrix.of (fun i j ↦ heatKernel (ouBrownianClock t-ouBrownianClock s)
      (exp (t:ℝ)*y j-exp (s:ℝ)*x i)) : Matrix (Fin n) (Fin n) ℝ) =
    C • Matrix.of (fun i j ↦ ouElapsedKernel ((t:ℝ)-(s:ℝ)) (x i) (y j)) := by
    ext i j
    have h := fullChainKernel_ouBrownianClockReal hst' (x i) (y j)
    change heatKernel (ouBrownianClock t-ouBrownianClock s) (exp (t:ℝ)*y j-exp (s:ℝ)*x i) =
      C*ouElapsedKernel ((t:ℝ)-(s:ℝ)) (x i) (y j)
    have he : ((ouBrownianClock t-ouBrownianClock s : ℝ≥0):ℝ) =
        ouBrownianClockReal t-ouBrownianClockReal s := by
      rw [NNReal.coe_sub hNN,coe_ouBrownianClock,coe_ouBrownianClock]
    rw [← he,fullChainKernel,Real.toNNReal_coe] at h
    exact h
  rw [brownianDeterminantTransition,hM,Matrix.det_smul,Fintype.card_fin,ouDeterminantTransition]

/-- In the Brownian bridge grid density, the terminal determinant cancels
the terminal Jacobian and the remaining factors cancel the Jacobians of
the interior configurations. -/
theorem brownianDeterminantBridgeGrid_ouClockJacobian {n m : ℕ}
    (t : Fin (m+2) → ℝ≥0) (ht : StrictMono t) (x : Fin (m+2) → Fin n → ℝ)
    (hx : ∀ i, Function.Injective (x i)) :
    ((∏ j : Fin (m+1), brownianDeterminantTransition
        (ouBrownianClock (t j.succ)-ouBrownianClock (t j.castSucc))
        (fun i ↦ exp (t j.castSucc:ℝ)*x j.castSucc i)
        (fun i ↦ exp (t j.succ:ℝ)*x j.succ i)) /
      brownianDeterminantTransition (ouBrownianClock (t (Fin.last (m+1)))-ouBrownianClock (t 0))
        (fun i ↦ exp (t 0:ℝ)*x 0 i)
        (fun i ↦ exp (t (Fin.last (m+1)):ℝ)*x (Fin.last (m+1)) i)) *
      (∏ j : Fin m, exp (t j.succ.castSucc:ℝ)^n) =
    (∏ j : Fin (m+1), ouOrderedTransitionDensity
        ((t j.succ:ℝ)-(t j.castSucc:ℝ)) (x j.castSucc) (x j.succ)) /
      ouOrderedTransitionDensity ((t (Fin.last (m+1)):ℝ)-(t 0:ℝ)) (x 0) (x (Fin.last (m+1))) := by
  let s (i : Fin (m+2)) : ℝ := t i
  let J (i : Fin (m+2)) : ℝ := exp (t i:ℝ)^n
  have he (i : Fin (m+2)) : J i ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have hP (j : Fin (m+1)) :
      brownianDeterminantTransition (ouBrownianClock (t j.succ)-ouBrownianClock (t j.castSucc))
        (fun i ↦ exp (t j.castSucc:ℝ)*x j.castSucc i)
        (fun i ↦ exp (t j.succ:ℝ)*x j.succ i) =
      (J j.succ)⁻¹ * ouDeterminantTransition (s j.succ-s j.castSucc) (x j.castSucc) (x j.succ) := by
    rw [brownianDeterminantTransition_ouBrownianClock (ht (Fin.castSucc_lt_succ (i := j))),inv_pow]
  have hb : brownianDeterminantTransition (ouBrownianClock (t (Fin.last (m+1)))-ouBrownianClock (t 0))
        (fun i ↦ exp (t 0:ℝ)*x 0 i) (fun i ↦ exp (t (Fin.last (m+1)):ℝ)*x (Fin.last (m+1)) i) =
      (J (Fin.last (m+1)))⁻¹ *
        ouDeterminantTransition (s (Fin.last (m+1))-s 0) (x 0) (x (Fin.last (m+1))) := by
    rw [brownianDeterminantTransition_ouBrownianClock (ht (Fin.last_pos (n := m))),inv_pow]
  simp_rw [hP,Finset.prod_mul_distrib]
  rw [hb,ouOrderedBridge_gridDensity_eq_det s x hx]
  have hj : (∏ j : Fin (m+1), (J j.succ)⁻¹) =
      (∏ j : Fin m, (J j.succ.castSucc)⁻¹)*(J (Fin.last (m+1)))⁻¹ := by
    rw [Fin.prod_univ_castSucc,Fin.succ_last]
    simp only [Fin.castSucc_succ]
  rw [hj,Finset.prod_inv_distrib]
  let P := ∏ j : Fin (m+1), ouDeterminantTransition (s j.succ-s j.castSucc) (x j.castSucc) (x j.succ)
  let D := ouDeterminantTransition (s (Fin.last (m+1))-s 0) (x 0) (x (Fin.last (m+1)))
  let C := (J (Fin.last (m+1)))⁻¹
  let I := ∏ j : Fin m, J j.succ.castSucc
  change (I⁻¹*C*P)/(C*D)*I = P/D
  have hJ : (∏ j : Fin m, J j.succ.castSucc) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ he _)
  rw [show I⁻¹*C*P=C*(I⁻¹*P) by ring,mul_div_mul_left _ _ (inv_ne_zero (he _))]
  calc
    _ = (I⁻¹*I)*(P/D) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hJ,one_mul]

end HalfSpaceKPZ.Polymer
