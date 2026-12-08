import AggarwalHuang.BridgeCountMeanUpper
import AggarwalHuang.DeformedDysonCountConcentration

/-!
# Count concentration for the actual arbitrary-endpoint bridge law
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem trace_mul_self_nonneg_of_split {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hSplit : M.charpoly.Splits) : 0 ≤ (M*M).trace := by
  obtain ⟨p,hRoot,hChar⟩ := exists_realDiagonal_charpoly M hSplit
  have hTrace := (trace_and_sq_eq_of_charpoly_eq hn hChar).2
  rw [hTrace]
  simp only [Matrix.diagonal_mul_diagonal,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,Pi.mul_apply]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)

theorem centered_det_exp_mean_bound_of_split {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hSplit : M.charpoly.Splits)
    (hRoot : ∀ a : ℝ,M.charpoly.IsRoot a → a ∈ Icc (0:ℝ) 1)
    (θ : ℝ) (hθ : |θ| ≤ 1) :
    Real.exp (-θ*M.trace)*(1+(Real.exp θ-1) • M).det ≤ Real.exp (θ^2*M.trace) := by
  refine (centered_det_exp_bound_of_split hn M hSplit hRoot θ hθ).trans ?_
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (trace_mul_self_nonneg_of_split hn M hSplit)) (sq_nonneg θ)

/-- The actual bridge half-line count has the Poisson-type centered
exponential moment bound, with its true expected count as proxy. -/
theorem centered_exp_gueCountAbove_bridge_mean_bound
    {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s θ : ℝ) (hθ : |θ| ≤ 1) :
    let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
    let M := heatPairCountCompression t u x y s
    let N := fun z : Fin n → ℝ => (gueCountAbove s z:ℝ)-M.trace
    Integrable (fun z => Real.exp (θ*N z)) μ ∧
      (∫ z,Real.exp (θ*N z) ∂μ) ≤ Real.exp (θ^2*M.trace) := by
  intro μ M N
  have hEq : (fun z => Real.exp (θ*N z)) =
      fun z => Real.exp (-θ*M.trace)*Real.exp (θ*(gueCountAbove s z:ℝ)) := by
    funext z
    rw [← Real.exp_add]
    dsimp only [N]
    congr 1
    ring
  rw [hEq]
  constructor
  · exact (integrable_exp_gueCountAbove_bridge ht hu _ _ s θ).const_mul _
  · rw [integral_const_mul,integral_exp_gueCountAbove_bridge ht hu hx hy]
    apply centered_det_exp_mean_bound_of_split hn M (heatPairCountCompression_splits ht hu hx hy s) _ θ hθ
    intro a ha
    cases n with
    | zero => omega
    | succ m =>
      have hUnit := heatPairCountCompression_real_root ht hu hx hy s a ha
      exact ⟨hUnit.1.le,hUnit.2.le⟩

/-- Signed Chernoff bound for the actual bridge count. -/
theorem bridgeCount_signed_tail {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s r σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
      {z | r ≤ σ*((gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace)} ≤
      ENNReal.ofReal (Real.exp (θ^2*(heatPairCountCompression t u x y s).trace-θ*r)) := by
  let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
  let N := fun z : Fin n → ℝ => (gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace
  let V := (heatPairCountCompression t u x y s).trace
  haveI : IsProbabilityMeasure μ := dysonBridgeMarginalMeasure_isProbabilityMeasure ht hu _ _
  have hT : |θ*σ| ≤ 1 := by
    rcases hσ with rfl | rfl <;> simpa only [mul_one,mul_neg,abs_neg,abs_of_nonneg hθ.1] using hθ.2
  have hE := centered_exp_gueCountAbove_bridge_mean_bound hn ht hu hx hy s (θ*σ) hT
  have hIntegrable : Integrable (fun z => Real.exp (θ*(σ*N z))) μ := by
    simpa only [mul_assoc] using hE.1
  have hSq : (θ*σ)^2=θ^2 := by rcases hσ with rfl | rfl <;> simp
  have hBound : mgf (fun z => σ*N z) μ θ ≤ Real.exp (θ^2*V) := by
    have hB := hE.2
    dsimp only at hB
    rw [hSq] at hB
    simpa only [mgf,mul_assoc] using hB
  have hM := measure_ge_le_exp_mul_mgf (X := fun z => σ*N z) (μ := μ) (t := θ) r hθ.1 hIntegrable
  change μ {z | r ≤ σ*N z} ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (hM.trans (mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _))).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- A deterministic upper bound for the expected count gives a
Gaussian two-sided deviation estimate throughout its moderate range. -/
theorem bridgeCount_gaussian_tail_of_mean_le
    {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s : ℝ)
    {B r : ℝ} (hB : 0 < B) (hMean : (heatPairCountCompression t u x y s).trace ≤ B)
    (hr : 0 ≤ r) (hr' : r ≤ 2*Real.sqrt B) :
    dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
      {z | r*Real.sqrt B ≤ |(gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace|} ≤
      ENNReal.ofReal (2*Real.exp (-r^2/4)) := by
  let θ := r/(2*Real.sqrt B)
  have hS : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hθ : θ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hr (by positivity),
    (div_le_one (by positivity : 0 < 2*Real.sqrt B)).mpr hr'⟩
  have hExp : θ^2*(heatPairCountCompression t u x y s).trace-θ*(r*Real.sqrt B) ≤ -r^2/4 := by
    have h := mul_le_mul_of_nonneg_left hMean (sq_nonneg θ)
    have hEq : θ^2*B-θ*(r*Real.sqrt B)=-r^2/4 := by
      dsimp only [θ]
      field_simp [hS.ne']
      simp only [Real.sq_sqrt hB.le]
      ring
    linarith only [h,hEq]
  have hSigned (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :=
    (bridgeCount_signed_tail hn ht hu hx hy s (r*Real.sqrt B) σ hσ hθ).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp))
  have hEvent : {z : Fin n → ℝ | r*Real.sqrt B ≤
      |(gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace|} =
      {z | r*Real.sqrt B ≤ 1*((gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace)} ∪
      {z | r*Real.sqrt B ≤ (-1)*((gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace)} := by
    ext z
    simp only [mem_setOf_eq,mem_union,one_mul,neg_one_mul,abs_eq_max_neg,le_max_iff]
  rw [hEvent]
  refine (measure_union_le _ _).trans ((add_le_add (hSigned 1 (Or.inl rfl)) (hSigned (-1) (Or.inr rfl))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  ring

end
end AggarwalHuang
