import AggarwalHuang.DysonCappedFarResidueAssembly

/-! # The actual nine residue blocks have the stated finite source budget -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def dysonResidueNineCellBudget (core farFirst farSecond plain exponential : ℝ)
    (i : Fin 3 × Fin 3) : ℝ :=
  if i.1=1 then (if i.2=1 then core else farSecond)
  else if i.2=1 then farFirst
  else if i.1=0 ∧ i.2=2 then plain
  else if i.1=2 ∧ i.2=0 then exponential else 0

theorem dysonResidueNineCellBudget_sum (core farFirst farSecond plain exponential : ℝ) :
    (∑ i : Fin 3 × Fin 3,dysonResidueNineCellBudget core farFirst farSecond plain exponential i)=
      core+2*farFirst+2*farSecond+plain+exponential := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ,dysonResidueNineCellBudget]
  ring

theorem dyson_residue_nine_source_budget {P : ℝ} (hP : 1000000 ≤ P) :
    2*(∑ i : Fin 3 × Fin 3,dysonResidueNineCellBudget
      (1000000000*Real.log P+256) (100000000000000000*(Real.log P)^4)
      (100000000000000000*(Real.log P)^4) (19*Real.log P) (1000*Real.log P) i) ≤
      1000000000000000000*(Real.log P)^4 := by
  have hP0 : 0 < P := by linarith only [hP]
  have hExp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hL : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (hExp.trans (by linarith only [hP]))
  have hFourth : 1 ≤ (Real.log P)^4 := one_le_pow₀ hL
  have hLinear : Real.log P ≤ (Real.log P)^4 := le_self_pow₀ hL (by decide : (4:ℕ) ≠ 0)
  rw [dysonResidueNineCellBudget_sum]
  linarith only [hFourth,hLinear]

end
end AggarwalHuang
