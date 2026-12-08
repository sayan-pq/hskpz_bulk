import AggarwalHuang.HeatDetSignTest
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Real zeros of combinations of strictly ordered Gaussian translates
-/

namespace AggarwalHuang

open Matrix Set
open SixVertexJams.Dyson

noncomputable section

/-- A combination of equal-variance Gaussian translates. -/
def heatLinearCombination {n : ℕ} (t : ℝ) (x c : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ i, c i*heatDensity t (z-x i)

theorem continuous_heatLinearCombination {n : ℕ} (t : ℝ) (x c : Fin n → ℝ) :
    Continuous (heatLinearCombination t x c) := by
  unfold heatLinearCombination heatDensity
  fun_prop

/-- A nontrivial combination in a strict Gaussian family has fewer real
zeros than the size of the family. -/
theorem exists_finset_heatLinearCombination_zeros {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x c : Fin n → ℝ} (hx : StrictMono x) (hc : c ≠ 0) :
    ∃ T : Finset ℝ, T.card < n ∧ ∀ z, heatLinearCombination t x c z = 0 ↔ z ∈ T := by
  classical
  let Z := {z | heatLinearCombination t x c z = 0}
  have hNo (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Z) (hCard : S.card = n) : False := by
    let y := S.orderEmbOfFin hCard
    have hZero (j : Fin n) : heatLinearCombination t x c (y j) = 0 :=
      hS (S.orderEmbOfFin_mem hCard j)
    have hV : c ᵥ* heatMatrix t x y = 0 := by
      ext j
      exact hZero j
    have hD : (heatMatrix t x y).det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨c,hc,hV⟩
    have hPos : 0 < (heatMatrix t x y).det := by
      rw [det_heatMatrix_eq_vandermonde ht.ne']
      exact mul_pos (mul_pos (det_vandermonde_pos hx) (det_vandermonde_pos y.strictMono))
        (normalizedHeatKernel_pos_of_strictMono ht x y hx y.strictMono)
    exact hPos.ne' hD
  have hF : Z.Finite := by
    by_contra! hI
    obtain ⟨S,hS,hCard⟩ := (show Z.Infinite from hI).exists_subset_card_eq n
    exact hNo S hS hCard
  refine ⟨hF.toFinset,?_ ,fun z => (hF.mem_toFinset).symm⟩
  by_contra! hCard
  obtain ⟨S,hS,hC⟩ := Finset.exists_subset_card_eq hCard
  exact hNo S (fun _ hz => hF.mem_toFinset.mp (hS hz)) hC

/-- When the preceding roots fill all available dimensions, a combination
with last coefficient one has positive sign to the right of these roots. -/
theorem heatLinearCombination_sign_of_all_roots {m : ℕ} {t : ℝ} (ht : 0 < t)
    {x c : Fin (m+1) → ℝ} (hx : StrictMono x) (hc : c (Fin.last m) = 1)
    {a : Fin m → ℝ} (ha : StrictMono a) (hzero : ∀ i, heatLinearCombination t x c (a i) = 0)
    {z : ℝ} (hz : ∀ i, z ≠ a i) :
    ∃ b > 0, heatLinearCombination t x c z = b*(∏ i, (z-a i)) := by
  let A := heatMatrix t x (Fin.snoc a z)
  let B := A.updateRow (Fin.last m) (fun j => heatLinearCombination t x c ((Fin.snoc a z : Fin (m+1) → ℝ) j))
  have hRow : (fun j => heatLinearCombination t x c ((Fin.snoc a z : Fin (m+1) → ℝ) j)) =
      ∑ k, (c k) • A k := by
    ext j
    simp [A,heatLinearCombination,heatMatrix,Finset.sum_apply]
  have hEq : B.det = A.det := by
    unfold B
    rw [hRow,Matrix.det_updateRow_sum,hc,one_smul]
  let M := heatMatrix t (x ∘ Fin.castSucc) a
  have hLast : ∀ j : Fin m, B (Fin.last m) j.castSucc = 0 := by
    intro j
    simp only [B,Matrix.updateRow_self,Fin.snoc_castSucc,hzero]
  have hFin : B (Fin.last m) (Fin.last m) = heatLinearCombination t x c z := by
    simp only [B,Matrix.updateRow_self,Fin.snoc_last]
  have hM : B.submatrix Fin.castSucc Fin.castSucc = M := by
    ext i j
    simp only [Matrix.submatrix_apply]
    simp [B,M,A,Matrix.updateRow_ne,(Fin.castSucc_lt_last i).ne,heatMatrix]
  have hProd : B.det = heatLinearCombination t x c z*M.det := by
    rw [Matrix.det_succ_row _ (Fin.last m),Fin.sum_univ_castSucc,Fin.succAbove_last]
    simp only [hLast,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,hFin,hM,Fin.val_last,
      ← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  have hx' : StrictMono (x ∘ Fin.castSucc) := hx.comp Fin.strictMono_castSucc
  have hMPos : 0 < M.det := by
    unfold M
    rw [det_heatMatrix_eq_vandermonde ht.ne']
    exact mul_pos (mul_pos (det_vandermonde_pos hx') (det_vandermonde_pos ha))
      (normalizedHeatKernel_pos_of_strictMono ht _ _ hx' ha)
  obtain ⟨b,hb,hb'⟩ := heatDet_snoc_sign_factorization ht hx ha hz
  refine ⟨b/M.det,div_pos hb hMPos,?_⟩
  calc
    heatLinearCombination t x c z = A.det/M.det := (eq_div_iff hMPos.ne').2 (hProd.symm.trans hEq)
    _ = (b/M.det)*(∏ i, (z-a i)) := by rw [show A.det = _ from hb']; ring

end
end AggarwalHuang
