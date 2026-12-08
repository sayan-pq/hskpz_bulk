import SixVertexJams.GeometricToeplitzProjectionLimit
import SixVertexJams.GeometricContourForward

/-!
# Cancelling geometric transfer factors in Toeplitz waves
-/

namespace SixVertexJams.SchurProcess

open GeometricLPP Matrix

noncomputable section

def geometricArrivalCoeff (a : ℝ) (q : ℕ) (x : ℤ) : ℝ :=
  if 0 ≤ x then geometricTransferCoeff a q x.toNat else 0

theorem geometricArrivalCoeff_nonneg {a : ℝ} (ha : 0 ≤ a) (q : ℕ) (x : ℤ) :
    0 ≤ geometricArrivalCoeff a q x := by
  unfold geometricArrivalCoeff
  split_ifs
  · exact geometricTransferCoeff_nonneg ha _ _
  · exact le_rfl

theorem geometricArrivalCoeff_le_tsum {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (q : ℕ) (x : ℤ) :
    geometricArrivalCoeff a q x ≤ ∑' k, geometricTransferCoeff a q k := by
  unfold geometricArrivalCoeff
  split_ifs
  · exact geometricTransferCoeff_le_tsum ha ha' _ _
  · exact tsum_nonneg (geometricTransferCoeff_nonneg ha q)

theorem pngForwardCoefficient_eq_tsum_arrival {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (p q : ℕ) (x : ℤ) :
    pngForwardCoefficient a p q x =
      ∑' j : ℕ, geometricTransferCoeff a q j * geometricArrivalCoeff a p (x+(j : ℤ)) := by
  let F (ij : ℕ × ℕ) :=
    if (ij.1 : ℤ)-ij.2 = x then geometricTransferCoeff a p ij.1 * geometricTransferCoeff a q ij.2 else 0
  let G (ij : ℕ × ℕ) := F (ij.2,ij.1)
  have hF : Summable F := by
    have hs := (summable_geometricTransferCoeff ha ha' p).mul_of_nonneg
      (summable_geometricTransferCoeff ha ha' q)
      (geometricTransferCoeff_nonneg ha p) (geometricTransferCoeff_nonneg ha q)
    apply hs.of_nonneg_of_le
    · intro ij
      unfold F
      split_ifs
      · exact mul_nonneg (geometricTransferCoeff_nonneg ha _ _) (geometricTransferCoeff_nonneg ha _ _)
      · exact le_rfl
    · intro ij
      unfold F
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (geometricTransferCoeff_nonneg ha _ _) (geometricTransferCoeff_nonneg ha _ _)
  have hG : Summable G := hF.prod_symm
  change (∑' ij, F ij) = _
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq F]
  change (∑' ij, G ij) = _
  rw [hG.tsum_prod]
  apply tsum_congr
  intro j
  by_cases hj : 0 ≤ x + (j : ℤ)
  · let i := (x + (j : ℤ)).toNat
    have hi : (i : ℤ) - j = x := by
      unfold i
      omega
    rw [tsum_eq_single i]
    · simp [G, F, hi, i, geometricArrivalCoeff, hj, mul_comm]
    · intro k hk
      have hki : ¬ (k : ℤ) - j = x := by
        intro h
        exact hk (by omega)
      simp [G, F, hki]
  · rw [geometricArrivalCoeff, if_neg hj, mul_zero]
    calc
      _ = ∑' i : ℕ, (0 : ℝ) := tsum_congr fun i => by
        have hI : ¬ (i : ℤ)-j=x := by omega
        simp [G, F, hI]
      _ = _ := tsum_zero

theorem pngForwardCoefficient_swap (a : ℝ) (p q : ℕ) (x : ℤ) :
    pngForwardCoefficient a p q x = pngForwardCoefficient a q p (-x) := by
  unfold pngForwardCoefficient
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq
    (fun ij : ℕ × ℕ => if (ij.1 : ℤ)-ij.2 = -x then
       geometricTransferCoeff a q ij.1 * geometricTransferCoeff a p ij.2 else 0)]
  apply tsum_congr
  intro ij
  have e : ((ij.2 : ℤ) - ij.1 = -x) ↔ ((ij.1 : ℤ) - ij.2 = x) := by omega
  simp [e, mul_comm]

/-- The equal positive and negative geometric convolution is the
one-sided Gram pairing of two vacuum ranks. -/
theorem pngForwardCoefficient_eq_toeplitzPairing {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (N i j : ℕ) :
    pngForwardCoefficient a N N ((i : ℤ)-j) = geometricToeplitzPairing a N i j := by
  rw [pngForwardCoefficient_eq_tsum_arrival ha ha']
  let E : ℕ ↪ ℕ := ⟨fun k => i+k, fun _ _ h => Nat.add_left_cancel h⟩
  let F (k : ℕ) := geometricLowerTransfer a N k i * geometricLowerTransfer a N k j
  have hZ (k : ℕ) (h : k ∉ Set.range E) : F k = 0 := by
    have hi : ¬ i ≤ k := by
      intro hk
      exact h ⟨k-i, by dsimp [E]; omega⟩
    simp [F, geometricLowerTransfer, lowerToeplitz, hi]
  unfold geometricToeplitzPairing
  change _ = ∑' k, F k
  have hE : (∑' k, F (E k)) = ∑' k, F k :=
    E.injective.tsum_eq (fun k hk => by by_contra h; exact hk (hZ k h))
  rw [← hE]
  apply tsum_congr
  intro k
  change geometricTransferCoeff a N k * geometricArrivalCoeff a N ((i:ℤ)-j+(k:ℤ)) = F (i+k)
  have he : ((i:ℤ)-j+(k:ℤ)) = (((i+k:ℕ):ℤ)-j) := by push_cast; ring
  rw [he]
  by_cases hk : j ≤ i+k
  · have he' : (((i+k:ℕ):ℤ)-j).toNat = i+k-j := by omega
    rw [geometricArrivalCoeff, if_pos (by omega : 0 ≤ (((i+k:ℕ):ℤ)-j)), he']
    simp [F, geometricLowerTransfer, lowerToeplitz, hk]
  · have hnot : ¬ 0 ≤ (((i+k:ℕ):ℤ)-j) := by omega
    rw [geometricArrivalCoeff, if_neg hnot]
    simp [F, geometricLowerTransfer, lowerToeplitz, hk]

private theorem summable_norm_geometricInverseCoeff (a : ℝ) (m : ℕ) :
    Summable (fun k => ‖geometricInverseCoeff a m k‖) := by
  apply summable_of_finite_support ((Finset.range (m+1)).finite_toSet.subset ?_)
  intro k hk
  by_contra h
  have h' : m < k := by
    simp only [Finset.mem_coe, Finset.mem_range] at h
    omega
  exact hk (by simp [geometricInverseCoeff_eq_zero h'])

set_option maxHeartbeats 1000000 in
theorem geometricInverse_transfer_sum_bounded {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {p N : ℕ} (hp : p ≤ N) (T : ℕ → ℝ) {C : ℝ} (hC : ∀ k, ‖T k‖ ≤ C) :
    (∑ j ∈ Finset.range (N+1), geometricInverseCoeff a N j *
      ∑' i, geometricTransferCoeff a (N-p) i * T (j+i)) =
        ∑ j ∈ Finset.range (p+1), geometricInverseCoeff a p j * T j := by
  let b := geometricTransferCoeff a (N-p)
  let c := geometricInverseCoeff a N
  let W (ij : ℕ × ℕ) := c ij.1 * b ij.2 * T (ij.1+ij.2)
  have hb : Summable (fun i => ‖b i‖) :=
    (summable_geometricTransferCoeff ha ha' _).congr
      fun i => (Real.norm_of_nonneg (geometricTransferCoeff_nonneg ha _ _)).symm
  have hW : Summable (fun ij => ‖W ij‖) := by
    have h : Summable (fun ij : ℕ × ℕ => ‖c ij.1‖ * ‖b ij.2‖) :=
      (summable_norm_geometricInverseCoeff a N).mul_of_nonneg hb (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)
    apply (h.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) _
    intro ij
    unfold W
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (mul_nonneg (norm_nonneg (c ij.1)) (norm_nonneg (b ij.2)))
  let e := Finset.sigmaAntidiagonalEquivProd (A := ℕ)
  calc
    _ = ∑' j : ℕ, c j * ∑' i : ℕ, b i * T (j+i) := by
      symm
      apply tsum_eq_sum
      intro j hj
      have hv : N < j := by simp only [Finset.mem_range] at hj; omega
      simp [c, geometricInverseCoeff_eq_zero hv]
    _ = ∑' ij, W ij := by
      rw [hW.of_norm.tsum_prod]
      apply tsum_congr
      intro j
      have h : Summable (fun i => b i * T (j+i)) :=
        (hb.mul_right C).of_norm_bounded fun i => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      simp only [W, mul_assoc]
      exact (h.tsum_mul_left _).symm
    _ = ∑' j : ℕ, (∑ q ∈ Finset.antidiagonal j, c q.1 * b q.2) * T j := by
      rw [← e.tsum_eq W]
      have he := (e.summable_iff.mpr hW.of_norm).tsum_sigma
      simp only [Function.comp_apply] at he
      rw [he]
      apply tsum_congr
      intro j
      rw [tsum_fintype, Finset.sum_mul]
      calc
        (∑ ij : {q // q ∈ Finset.antidiagonal j}, W (e ⟨j,ij⟩)) =
            ∑ ij : {q // q ∈ Finset.antidiagonal j}, c ij.val.1 * b ij.val.2 * T j := by
          apply Finset.sum_congr rfl
          intro ij _
          change c ij.val.1 * b ij.val.2 * T (ij.val.1+ij.val.2) = _
          rw [Finset.mem_antidiagonal.mp ij.property]
        _ = _ := (Finset.sum_subtype (Finset.antidiagonal j) (fun _ => Iff.rfl)
          (fun ij => c ij.1 * b ij.2 * T j)).symm
    _ = _ := by
      simp_rw [show ∀ j, (∑ q ∈ Finset.antidiagonal j, c q.1 * b q.2) =
        geometricInverseCoeff a p j from geometricInverse_transfer_convolution_cancel a hp]
      apply tsum_eq_sum
      intro j hj
      have hv : p < j := by simp only [Finset.mem_range] at hj; omega
      simp [geometricInverseCoeff_eq_zero hv]

theorem geometricToeplitzWave_cancel {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {p N : ℕ} (hp : p ≤ N) (q : ℕ) (x : ℤ) :
    (∑ j ∈ Finset.range (N+1), geometricInverseCoeff a N j *
      pngForwardCoefficient a q (N-p) (x+j)) = pngWaveCoefficient a p q x := by
  let T (k : ℕ) := geometricArrivalCoeff a q (x+k)
  have hC : ∀ k, ‖T k‖ ≤ ∑' i, geometricTransferCoeff a q i := by
    intro k
    rw [Real.norm_of_nonneg (geometricArrivalCoeff_nonneg ha q _)]
    exact geometricArrivalCoeff_le_tsum ha ha' q _
  have hsum : (∑ j ∈ Finset.range (N+1), geometricInverseCoeff a N j *
      pngForwardCoefficient a q (N-p) (x+j)) =
      ∑ j ∈ Finset.range (N+1), geometricInverseCoeff a N j *
        ∑' i, geometricTransferCoeff a (N-p) i * T (j+i) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [pngForwardCoefficient_eq_tsum_arrival ha ha']
    congr 1
    apply tsum_congr
    intro i
    unfold T
    push_cast
    rw [add_assoc]
  rw [hsum]
  change _ = ∑ j ∈ Finset.range (p+1), geometricInverseCoeff a p j * T j
  exact geometricInverse_transfer_sum_bounded ha ha' hp T hC

end

end SixVertexJams.SchurProcess
