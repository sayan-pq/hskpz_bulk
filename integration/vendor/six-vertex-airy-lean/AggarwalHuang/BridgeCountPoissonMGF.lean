import AggarwalHuang.BridgeCountConcentration
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The all-parameter Poisson moment bound for bridge particle counts
-/

namespace AggarwalHuang

open Set Matrix Polynomial MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem det_exp_poisson_bound_of_split {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hSplit : M.charpoly.Splits (RingHom.id ℝ))
    (hRoot : ∀ a : ℝ,M.charpoly.IsRoot a → a ∈ Icc (0:ℝ) 1) (θ : ℝ) :
    (1+(Real.exp θ-1) • M).det ≤ Real.exp (M.trace*(Real.exp θ-1)) := by
  classical
  obtain ⟨p,hP,hChar⟩ := exists_realDiagonal_charpoly M hSplit
  have hDiagSplit : (Matrix.diagonal p).charpoly.Splits (RingHom.id ℝ) := by rwa [← hChar]
  have hTrace : M.trace=(Matrix.diagonal p).trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly_of_splits hSplit,hChar,
      ← Matrix.trace_eq_sum_roots_charpoly_of_splits hDiagSplit]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq] at hTrace
  let v := Real.exp θ-1
  have hDiag : 1+v • Matrix.diagonal p=Matrix.diagonal (fun i => 1+v*p i) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,hij]
  have hNonneg (i : Fin n) : 0 ≤ 1+v*p i := by
    obtain ⟨h₀,h₁⟩ := hRoot _ (hP i)
    have hEq : 1+v*p i=(1-p i)+p i*Real.exp θ := by dsimp only [v]; ring
    rw [hEq]
    exact add_nonneg (sub_nonneg.mpr h₁) (mul_nonneg h₀ (Real.exp_nonneg _))
  have hProd : (∏ i,(1+v*p i)) ≤ ∏ i,Real.exp (v*p i) := by
    apply Finset.prod_le_prod (fun i _ => hNonneg i)
    intro i _
    simpa only [add_comm (v*p i)] using Real.add_one_le_exp (v*p i)
  rw [det_one_add_smul_eq_of_charpoly_eq hChar,hDiag,Matrix.det_diagonal]
  refine hProd.trans_eq ?_
  rw [← Real.exp_sum,← Finset.mul_sum,← hTrace]
  congr 1
  dsimp only [v,Matrix.trace,Matrix.diag_apply]
  ring

/-- The true count of arbitrary-endpoint free bridges has a Poisson
exponential-moment bound for every real tilting parameter. -/
theorem mgf_gueCountAbove_bridge_poisson_bound
    {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s θ : ℝ) :
    mgf (fun z : Fin n → ℝ => (gueCountAbove s z:ℝ))
      (dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩) θ ≤
      Real.exp ((heatPairCountCompression t u x y s).trace*(Real.exp θ-1)) := by
  rw [mgf,integral_exp_gueCountAbove_bridge ht hu hx hy]
  apply det_exp_poisson_bound_of_split _ (heatPairCountCompression_splits ht hu hx hy s) _ θ
  intro a ha
  cases n with
  | zero => simpa [Matrix.charpoly,Polynomial.IsRoot] using ha
  | succ m =>
    have hUnit := heatPairCountCompression_real_root ht hu hx hy s a ha
    exact ⟨hUnit.1.le,hUnit.2.le⟩

end
end AggarwalHuang
