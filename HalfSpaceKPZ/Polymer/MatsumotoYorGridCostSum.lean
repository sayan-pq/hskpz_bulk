module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointFiniteLaw
public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointCostBound

/-! # Summing the Gaussian cost on a compact midpoint grid -/

noncomputable section
public section

open Real
open scoped Matrix

namespace HalfSpaceKPZ.Polymer

private theorem firstDifferenceMatrix_mulVec_eq_midpointExtend {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    (firstDifferenceMatrix n).mulVec z i = matsumotoYorMidpointExtend z (i.val+1) -
      matsumotoYorMidpointExtend z i.val := by
  rw [firstDifferenceMatrix_mulVec_eval,matsumotoYorMidpointExtend_succ]
  by_cases hi : i.val = 0
  · rw [dite_eq_left hi,hi,matsumotoYorMidpointExtend_zero]
  · rw [dite_eq_right hi]
    let j : Fin n := ⟨i.val-1,by omega⟩
    have hj : j.val+1 = i.val := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)
    congr 1
    change z j = matsumotoYorMidpointExtend z i.val
    rw [←hj,matsumotoYorMidpointExtend_succ]

/-- The complete finite cost differs from the terminal telescoping term
by at most the number of intervals times the per-interval cubic error. -/
theorem abs_matsumotoYorMidpointGaussianCost_sub_telescope_le {n : ℕ}
    (z : Fin n → ℝ) {c r h M K : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hh : 0 < h) (hK : 0 ≤ K)
    (hPos : ∀ i ≤ n, h ≤ 1-c*matsumotoYorMidpointMass (fun _ ↦ r^48) (matsumotoYorMidpointExtend z) i)
    (hBound : ∀ i ≤ n, matsumotoYorMidpointExtend z i ≤ M)
    (hEdge : ∀ i < n, |matsumotoYorMidpointExtend z (i+1)-matsumotoYorMidpointExtend z i| ≤ K*r^17) :
    let B := |c| * exp (2*M)/h
    let W := K+B
    B*r^48 ≤ 1 → W*r^17 ≤ 1 →
    let H := 1-c*matsumotoYorMidpointMass (fun _ ↦ r^48) (matsumotoYorMidpointExtend z) n
    |matsumotoYorMidpointGaussianCost (fun _ ↦ r^48) c z -
      (c*exp (2*matsumotoYorMidpointExtend z n)/H-c)| ≤
      (4*B^3*W+2*B*W^3)*(n:ℝ)*r^51 := by
  intro B W hSmallB hSmallW Hn
  let y := matsumotoYorMidpointExtend z
  let hD (i : ℕ) := 1-c*matsumotoYorMidpointMass (fun _ ↦ r^48) y i
  let F (i : ℕ) := c*exp (2*y i)/hD i
  let b (i : ℕ) := log (hD i/hD (i+1))
  let q (i : ℕ) := ((y (i+1)-y i+b i)^2-(y (i+1)-y i)^2)/r^48
  have hDom (i : ℕ) (hi : i ≤ n) : 0 < hD i := hh.trans_le (hPos i hi)
  have hStep (i : ℕ) : hD (i+1) = hD i-c*r^48*exp (y i+y (i+1)) := by
    unfold hD
    rw [matsumotoYorMidpointMass_succ]
    ring
  have hCoord (i : Fin n) :
      (firstDifferenceMatrix n).mulVec (matsumotoYorMidpointVectorShift (fun _ ↦ r^48) (-c) z) i =
        y (i.val+1)-y i.val+b i.val := by
    rw [firstDifferenceMatrix_mulVec_eq_midpointExtend,matsumotoYorMidpointExtend_vectorShift _ _ _ i.isLt,
      matsumotoYorMidpointExtend_vectorShift _ _ _ i.isLt.le]
    change ((y (i.val+1)-log (1 + -c*matsumotoYorMidpointMass (fun _ ↦ r^48) y (i.val+1))) -
        (y i.val-log (1 + -c*matsumotoYorMidpointMass (fun _ ↦ r^48) y i.val))) = _
    rw [neg_mul,neg_mul,←sub_eq_add_neg,←sub_eq_add_neg]
    change (y (i.val+1)-log (hD (i.val+1))) - (y i.val-log (hD i.val)) = _
    unfold b
    rw [log_div (hDom i.val i.isLt.le).ne' (hDom (i.val+1) i.isLt).ne']
    ring
  have hCost : matsumotoYorMidpointGaussianCost (fun _ ↦ r^48) c z =
      ∑ i ∈ Finset.range n, q i := by
    unfold matsumotoYorMidpointGaussianCost
    simp_rw [hCoord,firstDifferenceMatrix_mulVec_eq_midpointExtend]
    exact Fin.sum_univ_eq_sum_range q n
  have hF₀ : F 0 = c := by simp [F,hD,y,matsumotoYorMidpointMass]
  have hFSum := Finset.sum_range_sub F n
  change |matsumotoYorMidpointGaussianCost (fun _ ↦ r^48) c z - (F n-c)| ≤ _
  rw [hCost,←hF₀,←hFSum,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |q i-(F (i+1)-F i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (4*B^3*W+2*B*W^3)*r^51 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact abs_matsumotoYorMidpointCost_sub_telescope_le hr hr₁ hh
        (hPos i hi'.le) (hPos (i+1) hi') (hBound i hi'.le) (hBound (i+1) hi') hK
        (hStep i) (hEdge i hi') hSmallB hSmallW
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end HalfSpaceKPZ.Polymer
