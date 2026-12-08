import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Determinant expansion at a singular leading principal block
-/

namespace AggarwalHuang

open Matrix

noncomputable section

/-- A right null vector of a singular matrix can be normalized at its
last entry when its leading principal submatrix is invertible. -/
theorem exists_last_one_mulVec_zero {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hA : A.det = 0) (hP : (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) :
    ∃ v, v (Fin.last m) = 1 ∧ A *ᵥ v = 0 := by
  obtain ⟨v,hv,hZ⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have hL : v (Fin.last m) ≠ 0 := by
    intro h
    let u : Fin m → ℝ := v ∘ Fin.castSucc
    have hU : u ≠ 0 := by
      intro hu
      apply hv
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact h
      · exact congrFun hu i
    have hZero : (A.submatrix Fin.castSucc Fin.castSucc) *ᵥ u = 0 := by
      ext i
      have hF := congrFun hZ i.castSucc
      change (∑ j, A i.castSucc j*v j) = 0 at hF
      rw [Fin.sum_univ_castSucc,h,mul_zero,add_zero] at hF
      exact hF
    exact hP (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u,hU,hZero⟩)
  refine ⟨(v (Fin.last m))⁻¹ • v,?_ ,?_⟩
  · simp [hL]
  · rw [Matrix.mulVec_smul,hZ,smul_zero]

/-- The corresponding normalized left null vector. -/
theorem exists_last_one_vecMul_zero {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hA : A.det = 0) (hP : (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) :
    ∃ v, v (Fin.last m) = 1 ∧ v ᵥ* A = 0 := by
  obtain ⟨v,hV,hZ⟩ := exists_last_one_mulVec_zero (A := Aᵀ) (by rwa [Matrix.det_transpose])
    (by rwa [← Matrix.transpose_submatrix,Matrix.det_transpose])
  exact ⟨v,hV,by rwa [← Matrix.mulVec_transpose]⟩

/-- The signs at adjacent pencil roots come from two scalar border
moments. Here (u) and (v) are the normalized null vectors of the
leading principal block. -/
theorem det_eq_neg_leading_det_mul_borders {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ)
    (u v : Fin (m+1) → ℝ) (hu : u (Fin.last m)=1) (hv : v (Fin.last m)=1)
    (huZero : u ᵥ* (A.submatrix Fin.castSucc Fin.castSucc) = 0)
    (hvZero : (A.submatrix Fin.castSucc Fin.castSucc) *ᵥ v = 0) :
    A.det = -((A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det) *
      (∑ i : Fin (m+1), u i*A i.castSucc (Fin.last (m+1))) *
      (∑ i : Fin (m+1), A (Fin.last (m+1)) i.castSucc*v i) := by
  let k := (Fin.last m).castSucc
  let l := Fin.last (m+1)
  let U : Fin (m+2) → ℝ := Fin.snoc u 0
  let V : Fin (m+2) → ℝ := Fin.snoc v 0
  let R := A.updateRow k (∑ i, (U i) • A i)
  let B := R.updateCol k (fun j => ∑ i, (V i) • R j i)
  let M := A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)
  let uB := ∑ i : Fin (m+1), u i * A i.castSucc l
  let vB := ∑ i : Fin (m+1), A l i.castSucc * v i
  have hkL : k ≠ l := (Fin.castSucc_lt_last (Fin.last m)).ne
  have hk0 (j : Fin m) : j.castSucc.castSucc ≠ k :=
    fun h => (Fin.castSucc_lt_last j).ne (Fin.castSucc_inj.mp h)
  have hDet : B.det = A.det := by
    unfold B R
    rw [Matrix.det_updateCol_sum,Matrix.det_updateRow_sum,show U k = 1 by simp [U,k,hu],
      show V k = 1 by simp [V,k,hv],one_smul,one_smul]
  have hRk (j : Fin (m+2)) : R k j = ∑ i : Fin (m+1), u i*A i.castSucc j := by
    unfold R
    rw [Matrix.updateRow_self,Finset.sum_apply,Fin.sum_univ_castSucc]
    simp [U]
  have hRkZero (j : Fin (m+1)) : R k j.castSucc = 0 := by
    rw [hRk]
    exact congrFun huZero j
  have hRne {i : Fin (m+2)} (hi : i ≠ k) (j : Fin (m+2)) : R i j = A i j := by
    exact congrFun (Matrix.updateRow_ne hi) j
  have hBk (i : Fin (m+2)) : B i k = ∑ j : Fin (m+1), R i j.castSucc*v j := by
    unfold B
    rw [Matrix.updateCol_self,Fin.sum_univ_castSucc]
    simp [V,mul_comm]
  have hBkZero (i : Fin (m+1)) : B i.castSucc k = 0 := by
    rw [hBk]
    by_cases hi : i.castSucc = k
    · simp [hi,hRkZero]
    · simp_rw [hRne hi]
      exact congrFun hvZero i
  have hBne (i : Fin (m+2)) {j : Fin (m+2)} (hj : j ≠ k) : B i j = R i j := by
    exact Matrix.updateCol_ne hj
  have hBRow (j : Fin (m+1)) : B k j.castSucc = 0 := by
    by_cases hj : j.castSucc = k
    · rw [hj]
      exact hBkZero (Fin.last m)
    · rw [hBne _ hj,hRkZero]
  have hBu : B k l = uB := by rw [hBne _ hkL.symm,hRk]
  have hBv : B l k = vB := by rw [hBk]; simp_rw [hRne hkL.symm]; rfl
  let L := B.submatrix k.succAbove Fin.castSucc
  have hL (i : Fin m) : k.succAbove i.castSucc = i.castSucc.castSucc := by
    exact Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last i)
  have hLL : k.succAbove (Fin.last m) = l := by
    apply Fin.ext
    exact congrArg Fin.val (Fin.succAbove_castSucc_self (Fin.last m))
  have hLM : L.submatrix Fin.castSucc Fin.castSucc = M := by
    ext i j
    simp only [L,M,Matrix.submatrix_apply,Function.comp_apply,hL]
    rw [hBne _ (hk0 j),hRne (hk0 i)]
  have hLZ (i : Fin m) : L i.castSucc (Fin.last m) = 0 := by
    change B (k.succAbove i.castSucc) k = 0
    rw [hL]
    exact hBkZero i.castSucc
  have hLV : L (Fin.last m) (Fin.last m) = vB := by
    change B (k.succAbove (Fin.last m)) k = vB
    rw [hLL,hBv]
  have hLDet : L.det = vB*M.det := by
    rw [Matrix.det_succ_column _ (Fin.last m),Fin.sum_univ_castSucc,Fin.succAbove_last]
    simp only [hLZ,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,hLV,hLM,Fin.val_last,
      ← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  have hSign : (-1:ℝ)^((k:ℕ)+(l:ℕ)) = -1 := by
    have he : (k:ℕ)+(l:ℕ) = 2*m+1 := by simp [k,l]; omega
    rw [he,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
  change A.det = -M.det*uB*vB
  rw [← hDet,Matrix.det_succ_row _ k,Fin.sum_univ_castSucc]
  change (∑ j : Fin (m+1), (-1:ℝ)^((k:ℕ)+(j.castSucc:ℕ))*B k j.castSucc*
    (B.submatrix k.succAbove j.castSucc.succAbove).det) +
      (-1:ℝ)^((k:ℕ)+(l:ℕ))*B k l*(B.submatrix k.succAbove l.succAbove).det = _
  rw [show l.succAbove = Fin.castSucc from Fin.succAbove_last]
  simp only [hBRow,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,hSign,hBu,show
    B.submatrix k.succAbove Fin.castSucc = L from rfl,hLDet]
  ring

end
end AggarwalHuang
