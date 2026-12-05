module

public import HalfSpaceKPZ.Polymer.BrownianBridgeLatticeDensity
import Mathlib.Tactic.Ring

/-! # Gaussian tilt from a deterministic height deformation of a bridge grid -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem heatKernel_add_eq_mul_exp (t : ℝ≥0) (x a : ℝ) :
    heatKernel t (x+a) = heatKernel t x *
      exp (-((x+a)^2-x^2)/(2*(t:ℝ))) := by
  rw [heatKernel_apply t (x+a),heatKernel_apply t x,mul_assoc _ (exp _) (exp _),← exp_add]
  congr 2
  ring

private theorem augmentBridgeGrid_add {k : ℕ} (x y a b : ℝ) (z ξ : Fin k → ℝ) :
    augmentBridgeGrid (x+a) (y+b) (z+ξ) =
      augmentBridgeGrid x y z + augmentBridgeGrid a b ξ := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [augmentBridgeGrid_zero,Pi.add_apply]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last,Pi.add_apply]
    · simp only [Pi.add_apply,augmentBridgeGrid_interior]

private theorem sum_fin_discrete_parts {k : ℕ} (v : Fin (k+1) → ℝ) (q : Fin (k+2) → ℝ) :
    (∑ j : Fin (k+1), v j*(q j.succ-q j.castSucc)) =
      v (Fin.last k)*q (Fin.last (k+1))-v 0*q 0+
        ∑ j : Fin k, (v j.castSucc-v j.succ)*q j.succ.castSucc := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j : Fin (k+1) ↦ v j*q j.succ),
    Fin.sum_univ_succ (fun j : Fin (k+1) ↦ v j*q j.castSucc)]
  simp only [Fin.succ_last,Fin.castSucc_zero,Fin.succ_castSucc,sub_mul,Finset.sum_sub_distrib]
  ring

/-- The physical slope of the common height deformation on each time gap. -/
@[expose] def bridgeGridHeightShiftSlope {k : ℕ} (T : ℝ≥0) (τ : Fin k → ℝ≥0)
    (a b : ℝ) (ξ : Fin k → ℝ) (j : Fin (k+1)) : ℝ :=
  (augmentBridgeGrid a b ξ j.succ - augmentBridgeGrid a b ξ j.castSucc) /
    ((augmentBridgeGrid 0 T τ j.succ - augmentBridgeGrid 0 T τ j.castSucc : ℝ≥0) : ℝ)

/-- The part of the Gaussian tilt depending on interior heights is supported
on grid times where the imposed height deformation changes slope. -/
@[expose] def bridgeGridHeightShiftLinear {m k : ℕ} (v : Fin (k+1) → ℝ)
    (z : Fin m → Fin k → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, (v j.succ-v j.castSucc)*z i j

/-- Shifting every observed rank by a common deterministic deformation
changes the exact normalized Gaussian bridge density by an exponential
linear tilt. Only changes of slope enter the position-dependent part.
The remaining factor depends on the shift, pins and grid alone. -/
theorem exists_bridgeGridProductDensity_heightShift_eq {m k : ℕ}
    (T : ℝ≥0) (τ : Fin k → ℝ≥0) (x y : Fin m → ℝ) (a b : ℝ) (ξ : Fin k → ℝ) :
    ∃ c : ℝ, ∀ z : Fin m → Fin k → ℝ,
      bridgeGridProductDensity T τ (fun i ↦ x i+a) (fun i ↦ y i+b) (fun i j ↦ z i j+ξ j) =
        bridgeGridProductDensity T τ x y z *
          exp (c+bridgeGridHeightShiftLinear (bridgeGridHeightShiftSlope T τ a b ξ) z) := by
  let t := augmentBridgeGrid 0 T τ
  let δ (j : Fin (k+1)) := t j.succ-t j.castSucc
  let d := augmentBridgeGrid a b ξ
  let Δ (j : Fin (k+1)) := d j.succ-d j.castSucc
  let v (j : Fin (k+1)) := bridgeGridHeightShiftSlope T τ a b ξ j
  let q (z : Fin m → Fin k → ℝ) (i : Fin m) := augmentBridgeGrid (x i) (y i) (z i)
  let Δq (z : Fin m → Fin k → ℝ) (i : Fin m) (j : Fin (k+1)) := (q z i j.succ)-(q z i j.castSucc)
  let C := ∑ i : Fin m, ((y i-x i+(b-a))^2-(y i-x i)^2)/(2*(T:ℝ))
  let A := ∑ i : Fin m, (v 0*x i-v (Fin.last k)*y i)
  let B := ∑ j : Fin (k+1), ∑ _ : Fin m, -(Δ j)^2/(2*(δ j:ℝ))
  refine ⟨C+A+B,fun z ↦ ?_⟩
  have hRaw :
      bridgeGridProductDensity T τ (fun i ↦ x i+a) (fun i ↦ y i+b) (fun i j ↦ z i j+ξ j) =
        bridgeGridProductDensity T τ x y z *
          exp (C + ∑ j : Fin (k+1), ∑ i : Fin m,
            -((Δq z i j+Δ j)^2-(Δq z i j)^2)/(2*(δ j:ℝ))) := by
    have hh (i : Fin m) (j : Fin (k+1)) :
        (augmentBridgeGrid (x i+a) (y i+b) (fun j ↦ z i j+ξ j) j.succ)-
          (augmentBridgeGrid (x i+a) (y i+b) (fun j ↦ z i j+ξ j) j.castSucc) =
        Δq z i j+Δ j := by
      rw [show (fun j ↦ z i j+ξ j) = z i+ξ from rfl,augmentBridgeGrid_add]
      simp only [Pi.add_apply,Δq,q,Δ,d]
      ring
    have he (i : Fin m) : y i+b-(x i+a) = y i-x i+(b-a) := by ring
    simp only [bridgeGridProductDensity,independentHeatDensity,hh,he,
      heatKernel_add_eq_mul_exp,Finset.prod_mul_distrib,← exp_sum]
    rw [exp_add]
    have hC : (∑ i : Fin m, -((y i-x i+(b-a))^2-(y i-x i)^2)/(2*(T:ℝ))) = -C := by
      unfold C
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [neg_div]
    rw [hC,exp_neg,div_eq_mul_inv, mul_inv_rev,inv_inv]
    dsimp only [δ,t,Δq,q]
    ring
  have hParts (i : Fin m) :
      (∑ j : Fin (k+1), -v j * Δq z i j) =
        (v 0*x i-v (Fin.last k)*y i)+
          ∑ j : Fin k, (v j.succ-v j.castSucc)*z i j := by
    have h := sum_fin_discrete_parts (fun j ↦ -v j) (q z i)
    have hDiff (j : Fin k) : -v j.castSucc - -v j.succ = v j.succ-v j.castSucc := by ring
    have hQ (j : Fin k) : q z i j.succ.castSucc = z i j := by
      simpa only [Fin.succ_castSucc] using augmentBridgeGrid_interior (x i) (y i) (z i) j
    have hEnds : -v (Fin.last k)*y i-(-v 0*x i) = v 0*x i-v (Fin.last k)*y i := by ring
    simp_rw [hQ,hDiff] at h
    rw [show q z i (Fin.last (k+1)) = y i from augmentBridgeGrid_last _ _ _,
      show q z i 0 = x i from rfl] at h
    change (∑ j : Fin (k+1), -v j * Δq z i j) =
      -v (Fin.last k)*y i-(-v 0*x i)+
        ∑ j : Fin k, (v j.succ-v j.castSucc)*z i j at h
    rwa [hEnds] at h
  have hTerm (i : Fin m) (j : Fin (k+1)) :
      -((Δq z i j+Δ j)^2-(Δq z i j)^2)/(2*(δ j:ℝ)) =
        -v j * Δq z i j + -(Δ j)^2/(2*(δ j:ℝ)) := by
    change _ = -(Δ j/(δ j:ℝ))*Δq z i j + _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hRaw]
  congr 2
  rw [show (∑ j : Fin (k+1), ∑ i : Fin m,
      -((Δq z i j+Δ j)^2-(Δq z i j)^2)/(2*(δ j:ℝ))) =
        (∑ j : Fin (k+1), ∑ i : Fin m, -v j * Δq z i j)+B by
    simp_rw [hTerm,Finset.sum_add_distrib]; rfl]
  rw [Finset.sum_comm]
  simp_rw [hParts,Finset.sum_add_distrib]
  unfold A bridgeGridHeightShiftLinear
  ring

/-- A common deterministic grid shift preserves the chamber and translates
a pointwise lower barrier by exactly the same amount. -/
theorem bridgeGrid_shift_order_and_wall_iff {m k : ℕ} (z : Fin (m+1) → Fin k → ℝ)
    (ξ h : Fin k → ℝ) :
    ( (fun i j ↦ z i j + ξ j) ∈ brownianBridgeDescendingGrid (m+1) k ∧
        ∀ j, h j+ξ j ≤ z (Fin.last m) j+ξ j) ↔
      z ∈ brownianBridgeDescendingGrid (m+1) k ∧ ∀ j, h j ≤ z (Fin.last m) j := by
  simp only [brownianBridgeDescendingGrid,mem_ofPred_eq,StrictAnti,
    add_lt_add_iff_right,add_le_add_iff_right]

end HalfSpaceKPZ.Polymer
