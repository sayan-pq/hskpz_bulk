import AggarwalHuang.PolynomialRealRootLabels
import Mathlib.Algebra.Polynomial.Splits

/-!
# Real interlacing roots from alternating signs
-/

namespace AggarwalHuang

open Set Polynomial

noncomputable section

private theorem exists_root_in_open_bracket {p : Polynomial ℝ}
    {a b : ℝ} (hab : a ≤ b) (hSign : p.eval a*p.eval b < 0) :
    ∃ z ∈ Ioo a b, p.eval z = 0 := by
  rcases mul_neg_iff.mp hSign with h | h
  · exact intermediate_value_Ioo' hab p.continuous.continuousOn (show (0:ℝ) ∈ Ioo (p.eval b) (p.eval a)
      from ⟨h.2,h.1⟩)
  · exact intermediate_value_Ioo hab p.continuous.continuousOn (show (0:ℝ) ∈ Ioo (p.eval a) (p.eval b)
      from ⟨h.1,h.2⟩)

/-- Alternating signs at increasing bracket endpoints force exactly one
simple real root in each open bracket. -/
theorem exists_interlacing_roots_of_alternating {n : ℕ} {p : Polynomial ℝ}
    (hDeg : p.natDegree ≤ n) (e : Fin (n+1) → ℝ) (he : StrictMono e)
    (hSign : ∀ i : Fin (n+1), 0 < (-1:ℝ)^(i:ℕ)*p.eval (e i)) :
    ∃ a : Fin n → ℝ, StrictMono a ∧ (∀ i, a i ∈ Ioo (e i.castSucc) (e i.succ)) ∧
      (∀ j, p.eval (a j) = 0) ∧ p.natDegree = n ∧ p.roots.Nodup ∧
      p.Splits := by
  classical
  have hp : p ≠ 0 := by
    intro h
    have hz := hSign (0 : Fin (n+1))
    rw [h,eval_zero,mul_zero] at hz
    exact (lt_irrefl 0) hz
  have hE (i : Fin n) : p.eval (e i.castSucc)*p.eval (e i.succ) < 0 := by
    have hh := mul_pos (hSign i.castSucc) (hSign i.succ)
    have hSq : (-1:ℝ)^(i:ℕ)*(-1:ℝ)^(i:ℕ) = 1 := by
      rw [← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow]
    have hP : (-1:ℝ)^(i.castSucc:ℕ)*(-1:ℝ)^(i.succ:ℕ) = -1 := by
      simp only [Fin.coe_castSucc,Fin.val_succ,pow_succ]
      rw [← mul_assoc,hSq,one_mul]
    have hR : 0 < -(p.eval (e i.castSucc)*p.eval (e i.succ)) := by
      convert hh using 1
      rw [show
        (-1:ℝ)^(i.castSucc:ℕ)*p.eval (e i.castSucc)*((-1:ℝ)^(i.succ:ℕ)*p.eval (e i.succ)) =
          ((-1:ℝ)^(i.castSucc:ℕ)*(-1:ℝ)^(i.succ:ℕ))*
            (p.eval (e i.castSucc)*p.eval (e i.succ)) by ring,hP,neg_one_mul]
    exact neg_pos.mp hR
  choose a ha hZ using fun i => exists_root_in_open_bracket (he (Fin.castSucc_lt_succ (i := i))).le (hE i)
  have hA : StrictMono a := by
    intro i j hij
    have h := he.monotone (show i.succ ≤ j.castSucc by
      simp only [Fin.le_def,Fin.val_succ,Fin.coe_castSucc]
      exact hij)
    exact (ha i).2.trans_le (h.trans (ha j).1.le)
  let T := Finset.univ.image a
  have hC : T.card = n := by unfold T; rw [Finset.card_image_of_injective _ hA.injective]; simp
  have hSub : T ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).2 (hZ i))
  have hn : n ≤ p.roots.toFinset.card := hC.symm.le.trans (Finset.card_le_card hSub)
  have hC' : p.roots.card = p.natDegree :=
    le_antisymm p.card_roots' (hDeg.trans (hn.trans p.roots.toFinset_card_le))
  have hn' : p.natDegree = n := le_antisymm hDeg (hn.trans (p.roots.toFinset_card_le.trans p.card_roots'))
  have hN : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm p.roots.toFinset_card_le (p.card_roots'.trans (hDeg.trans hn)))
  exact ⟨a,hA,ha,hZ,hn',hN,splits_iff_card_roots.mpr hC'⟩

end
end AggarwalHuang
