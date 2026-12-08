import AggarwalHuang.DysonQuantileLogSixBudget

/-!
# Extending an eventual logarithmic-square tail to every dimension

The finitely many initial dimensions are covered by the probability
bound one.  Increasing the exponential prefactor preserves the exact
spatial event and the original decay exponent.
-/

namespace AggarwalHuang

open Filter
open scoped ENNReal Topology

noncomputable section

theorem exists_all_dimension_logSquare_bound_of_eventually
    {ι : ℕ → Type*} (P : ∀ m : ℕ,ι m → ℝ≥0∞)
    (hP : ∀ m i,P m i ≤ 1) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hTail : ∀ᶠ m : ℕ in atTop,∀ i,P m i ≤
      ENNReal.ofReal (M*Real.exp (-c*(Real.log ((m:ℝ)+1))^2))) :
    ∃ C > (0:ℝ),∀ m i,P m i ≤ ENNReal.ofReal (C*Real.exp (-c*(Real.log ((m:ℝ)+1))^2)) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hTail
  let C := M+Real.exp (c*(Real.log ((K:ℝ)+1))^2)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hMC : M ≤ C := le_add_of_nonneg_right (Real.exp_nonneg _)
  refine ⟨C,hC,?_⟩
  intro m i
  by_cases hm : K ≤ m
  · exact (hK m hm i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hMC (Real.exp_nonneg _)))
  · have hDim : (m:ℝ)+1 ≤ (K:ℝ)+1 := by exact_mod_cast (show m+1 ≤ K+1 by omega)
    have hLm : 0 ≤ Real.log ((m:ℝ)+1) := Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg m))
    have hLog := Real.log_le_log (by positivity : 0 < (m:ℝ)+1) hDim
    have hSq : (Real.log ((m:ℝ)+1))^2 ≤ (Real.log ((K:ℝ)+1))^2 :=
      pow_le_pow_left₀ hLm hLog 2
    have hExp : 1 ≤ Real.exp (c*(Real.log ((K:ℝ)+1))^2)*
        Real.exp (-c*(Real.log ((m:ℝ)+1))^2) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hSq hc.le]
    have hEC : Real.exp (c*(Real.log ((K:ℝ)+1))^2) ≤ C := le_add_of_nonneg_left hM
    have hRate := hExp.trans (mul_le_mul_of_nonneg_right hEC (Real.exp_nonneg _))
    exact (hP m i).trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hRate)

theorem exists_all_dimension_logSquare_bound_on_of_eventually
    {ι : ℕ → Type*} (P : ∀ m : ℕ,ι m → ℝ≥0∞) (H : ∀ m : ℕ,ι m → Prop)
    (hP : ∀ m i,H m i → P m i ≤ 1) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hTail : ∀ᶠ m : ℕ in atTop,∀ i,H m i → P m i ≤
      ENNReal.ofReal (M*Real.exp (-c*(Real.log ((m:ℝ)+1))^2))) :
    ∃ C > (0:ℝ),∀ m i,H m i →
      P m i ≤ ENNReal.ofReal (C*Real.exp (-c*(Real.log ((m:ℝ)+1))^2)) := by
  let Q (m : ℕ) (i : {i : ι m // H m i}) : ℝ≥0∞ := P m i.val
  obtain ⟨C,hC,hAll⟩ := exists_all_dimension_logSquare_bound_of_eventually Q
    (fun m i => hP m i.val i.property) hM hc (hTail.mono (fun _ hm i => hm i.val i.property))
  exact ⟨C,hC,fun m i hi => hAll m ⟨i,hi⟩⟩

end
end AggarwalHuang
