module

public import HalfSpaceKPZ.Polymer.OConnellYorBinomialEnsemble
public import HalfSpaceKPZ.Polymer.OConnellYorBoundedConfigurationSets
public import HalfSpaceKPZ.Polymer.OConnellYorKrawtchoukFrame
public import HalfSpaceKPZ.Polymer.OConnellYorKrawtchoukGrowth

/-! # Uniform one-cut replica overlap at every fixed particle rank -/

noncomputable section

public section

open Finset Matrix
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem oyKrawtchoukFrame_sq {K m : ℕ} (hm : m ≤ K+1) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (i : Fin m) (x : Fin (K+1)) :
    (oyKrawtchoukFrame K m p i x)^2 =
      oyBinomialCutAtom K x.val p * oyKrawtchoukValue K i.val x.val p ^ 2 /
        ((K.choose i.val:ℝ)*(p*(1-p))^i.val) := by
  have hi : 0 < oyMonicKrawtchoukNormSq K i.val p :=
    oyMonicKrawtchoukNormSq_pos (by omega) hp
  have hFactorial : (i.val.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i.val
  unfold oyKrawtchoukFrame
  rw [Matrix.of_apply,eval_oyMonicKrawtchouk (Nat.le_of_lt_succ x.isLt),mul_pow,mul_pow,mul_pow,
    inv_pow,Real.sq_sqrt hi.le,Real.sq_sqrt (oyBinomialCutAtom_nonneg K x.val ⟨hp.1.le,hp.2.le⟩),
    oyMonicKrawtchoukNormSq]
  field_simp [hFactorial]

theorem sum_col_oyKrawtchoukFrame_sq {K m : ℕ} (hm : m ≤ K+1) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (i : Fin m) : (∑ x, oyKrawtchoukFrame K m p i x ^ 2) = 1 := by
  have hA := oyKrawtchoukFrame_mul_transpose hm hp
  have h := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A i i) hA
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,pow_two] using h

/-- The expected number of common sites at a fixed time for two independent
consecutive Poisson bridges. -/
@[expose] def oyConsecutiveExpectedSharedSites (m k : ℕ) (p : ℝ) : ℝ :=
  ∑ x : Fin (k+(m-1)+1), (∑ i : Fin m, oyKrawtchoukFrame (k+(m-1)) m p i x ^ 2)^2

theorem exists_oyConsecutiveExpectedSharedSites_le_inv_sqrt (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k+(m-1) → ∀ {p : ℝ}, p ∈ Set.Ioo 0 1 →
      oyConsecutiveExpectedSharedSites m k p ≤ C / √(((k+(m-1):ℕ):ℝ)*p*(1-p)) := by
  choose B hB hBnd using exists_oyKrawtchoukValue_sq_weighted_le_inv_sqrt_all
  let C := 1+∑ i : Fin m, B i.val
  have hC : 0 < C := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hB i.val).le)
  refine ⟨C*((m:ℝ)+1),by positivity,?_⟩
  intro k hk p hp
  let K := k+(m-1)
  let V := (K:ℝ)*p*(1-p)
  let A := oyKrawtchoukFrame K m p
  let g (x : Fin (K+1)) := ∑ i : Fin m, A i x ^ 2
  have hm : m ≤ K+1 := by dsimp [K]; omega
  have hV : 0 < V := mul_pos (mul_pos (Nat.cast_pos.mpr hk) hp.1) (sub_pos.mpr hp.2)
  have hg (x : Fin (K+1)) : g x ≤ C/√V := by
    unfold g
    calc
      _ ≤ ∑ i : Fin m, B i.val / √V := by
        apply sum_le_sum
        intro i _
        rw [oyKrawtchoukFrame_sq hm hp]
        exact hBnd i.val hk (by omega) (Nat.le_of_lt_succ x.isLt) hp
      _ ≤ C/√V := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) (Real.sqrt_nonneg _)
  have hgTotal : (∑ x, g x) = m := by
    unfold g
    rw [Finset.sum_comm]
    simp only [A,sum_col_oyKrawtchoukFrame_sq hm hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change (∑ x, g x ^ 2) ≤ _
  calc
    _ ≤ ∑ x, (C/√V)*g x := by
      apply Finset.sum_le_sum
      intro x _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hg x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (C*(m:ℝ))/√V := by rw [← Finset.mul_sum,hgTotal]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg V)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC.le

end HalfSpaceKPZ.Polymer
