module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceShape
import Mathlib.LinearAlgebra.Vandermonde

/-! # Exact factorial centering at arbitrary O'Connell–Yor width -/

noncomputable section
public section

open Filter Real
open scoped Topology BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem det_unitFactorial_matrix (b k : ℕ) :
    (Matrix.of (fun i j : Fin k ↦ if i.val ≤ b+j.val then ((b+j.val-i.val).factorial : ℝ)⁻¹ else 0)).det =
      (∏ i : Fin k, (i.val.factorial : ℝ))/(∏ i : Fin k, ((b+i.val).factorial : ℝ)) := by
  let A := Matrix.of (fun i j : Fin k ↦ if i.val ≤ b+j.val then ((b+j.val-i.val).factorial : ℝ)⁻¹ else 0)
  let z (j : Fin k) : ℝ := ((b+j.val).factorial : ℝ)
  let v (j : Fin k) : ℝ := (b+j.val : ℕ)
  let D := Matrix.of (fun j i : Fin k ↦ (descPochhammer ℝ i.val).eval (v j))
  have hD : D = Matrix.of (fun j i : Fin k ↦ z j * A i j) := by
    ext j i
    simp only [D,Matrix.of_apply,v,descPochhammer_eval_eq_descFactorial]
    by_cases h : i.val ≤ b+j.val
    · have hF : (((b+j.val-i.val).factorial : ℕ) : ℝ) * ((b+j.val).descFactorial i.val : ℝ) = z j := by
        dsimp [z]
        exact_mod_cast Nat.factorial_mul_descFactorial h
      simp only [A,Matrix.of_apply,ite_eq_left h]
      rw [mul_comm] at hF
      exact (eq_mul_inv_iff_mul_eq₀ (by positivity)).mpr hF
    · simp only [A,Matrix.of_apply,ite_eq_right h,Nat.descFactorial_of_lt (lt_of_not_ge h),Nat.cast_zero,mul_zero]
  have hMul : D.det = (∏ j, z j)*A.det := by
    rw [hD,← Matrix.det_transpose A]
    exact Matrix.det_mul_column z A.transpose
  have hV : D.det = ∏ i : Fin k, (i.val.factorial : ℝ) := by
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v _
      (fun i ↦ descPochhammer_natDegree ℝ i.val) (fun i ↦ monic_descPochhammer ℝ i.val)]
    have hv : v = fun i : Fin k ↦ (i.val:ℝ)+(b:ℝ) := by
      funext i
      simp only [v,Nat.cast_add,add_comm]
    rw [hv,Matrix.det_vandermonde_add]
    cases k with
    | zero => simp
    | succ k =>
        rw [Matrix.det_vandermonde_id_eq_superFactorial,Fin.prod_univ_succ]
        simp only [Fin.val_zero,Nat.factorial_zero,Nat.cast_one,one_mul,Fin.val_succ]
        rw [Fin.prod_univ_eq_prod_range (fun j ↦ ((j+1).factorial : ℝ)) k,← Nat.cast_prod,
          Nat.prod_range_factorial_succ]
  change A.det = _ / (∏ j, z j)
  have hZ : (∏ j, z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ by dsimp [z]; positivity)
  exact (eq_div_iff hZ).mpr (by rw [mul_comm,← hMul,hV])

/-- At unit time, the ranked zero-driver multilayer partition is a
factorial ratio, obtained from the consecutive-endpoint determinant. -/
theorem oyRankedPartition_zeroDriver_factorials (n k : ℕ) (hk : k ≤ n+1) :
    oyRankedPartition n k 1 oyEntranceZeroDrivers 1 =
      (∏ i : Fin k, (i.val.factorial : ℝ))/(∏ i : Fin k, ((n+1-k+i.val).factorial : ℝ)) := by
  let b := n+1-k
  let a := oyConsecutiveParticleConfiguration k 0
  let c := oyConsecutiveParticleConfiguration k b
  have hc (j : Fin k) : c.level j ≤ n := by
    change b+j.val ≤ n
    have := j.isLt
    dsimp [b]
    omega
  change oyNonintersectingLinePartition 1 oyEntranceZeroDrivers n a c 0 1 = _
  rw [← det_oyPartition_eq_nonintersecting 1 oyEntranceZeroDrivers n a c zero_le_one hc]
  have hEq (i j : Fin k) : (if a.level i ≤ c.level j then
      oyPartition 1 oyEntranceZeroDrivers (n-c.level j) (c.level j-a.level i) 0 1 else 0) =
        if i.val ≤ b+j.val then ((b+j.val-i.val).factorial : ℝ)⁻¹ else 0 := by
    have hA : a.level i = i.val := by simp [a,oyConsecutiveParticleConfiguration]
    have hC : c.level j = b+j.val := rfl
    rw [hA,hC]
    change (if i.val ≤ b+j.val then oyPartition 1 oyEntranceZeroDrivers
      (n-(b+j.val)) (b+j.val-i.val) 0 1 else 0) = _
    simp only [oyPartition_zeroDriver _ _ zero_le_one,sub_zero,one_pow,one_div]
  simp_rw [hEq]
  exact det_unitFactorial_matrix b k

/-- The finite entrance offset of line `i` is the log of its exact
factorial ratio. -/
theorem oyEntranceOffset_factorial (n : ℕ) (i : Fin (n+1)) :
    oyRankedLogPartition n 1 oyEntranceZeroDrivers i 1 =
      log ((i.val.factorial : ℝ)/((n-i.val).factorial : ℝ)) := by
  let k := i.val
  have hk := i.isLt
  have hk₀ : k ≤ n+1 := hk.le
  have hk₁ : k+1 ≤ n+1 := hk
  let A := ∏ j : Fin k, (j.val.factorial : ℝ)
  let B := ∏ j : Fin k, ((n+1-k+j.val).factorial : ℝ)
  have hA : 0 < A := Finset.prod_pos fun j _ ↦ by positivity
  have hB : 0 < B := Finset.prod_pos fun j _ ↦ by positivity
  have hF : 0 < (k.factorial:ℝ) := by positivity
  have hG : 0 < ((n-k).factorial:ℝ) := by positivity
  have hNum : (∏ j : Fin (k+1), (j.val.factorial : ℝ)) = A*(k.factorial:ℝ) := by
    rw [Fin.prod_univ_castSucc]
    rfl
  have hDen : (∏ j : Fin (k+1), ((n+1-(k+1)+j.val).factorial : ℝ)) =
      ((n-k).factorial:ℝ)*B := by
    rw [Fin.prod_univ_succ]
    congr 1
    · rw [Fin.val_zero,add_zero,show n+1-(k+1) = n-k by omega]
    · apply Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, show n+1-(k+1)+(j.val+1) = n+1-k+j.val by omega]
  change log (oyRankedPartition n (k+1) 1 oyEntranceZeroDrivers 1)-
    log (oyRankedPartition n k 1 oyEntranceZeroDrivers 1) = _
  rw [oyRankedPartition_zeroDriver_factorials n (k+1) hk₁,oyRankedPartition_zeroDriver_factorials n k hk₀,hNum,hDen]
  change log (A*(k.factorial:ℝ)/(((n-k).factorial:ℝ)*B))-log (A/B) = _
  rw [← log_div (div_pos (mul_pos hA hF) (mul_pos hG hB)).ne' (div_pos hA hB).ne']
  congr 1
  change A*(k.factorial:ℝ)/(((n-k).factorial:ℝ)*B)/(A/B) = (k.factorial:ℝ)/((n-k).factorial:ℝ)
  field_simp

/-- Actual continuous drivers have the same factorial entrance
centering whenever all Brownian lines start at zero. -/
theorem tendsto_oyRankedLogPartition_sub_log_factorial_entrance (n : ℕ) (i : Fin (n+1))
    (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0) :
    Tendsto (fun t ↦ oyRankedLogPartition n 1 f i t-((n:ℝ)-2*i.val)*log t) (𝓝[>] 0)
      (𝓝 (log ((i.val.factorial : ℝ)/((n-i.val).factorial : ℝ)))) := by
  rw [← oyEntranceOffset_factorial n i]
  exact tendsto_oyRankedLogPartition_sub_log_entrance n i f h₀

end HalfSpaceKPZ.Polymer
