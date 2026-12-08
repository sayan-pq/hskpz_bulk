import AggarwalHuang.DeformedDysonRankFromCounts
import AggarwalHuang.ClosedDysonCountConcentration

/-!
# Optimized actual Dyson count tails

The free Chernoff parameter is selected from the actual variance upper
bound. The resulting bound has Gaussian decay below that scale and
exponential decay above it, including coincident starting sources.
-/
namespace AggarwalHuang
open Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal
noncomputable section

def dysonCountOptimizedTheta (a B : ℝ) : ℝ := min 1 (a/(2*max B 1))

lemma dysonCountOptimizedTheta_mem_Icc {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) :
    dysonCountOptimizedTheta a B ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_min zero_le_one (div_nonneg ha (mul_nonneg (by norm_num) (hB.trans (le_max_left _ _)))),min_le_left _ _⟩

lemma dysonCountOptimizedExponent_le {a B V : ℝ} (_ha : 0 ≤ a) (hV : V ≤ B) :
    (dysonCountOptimizedTheta a B)^2*V-dysonCountOptimizedTheta a B*a ≤
      -min (a/2) (a^2/(4*max B 1)) := by
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hVM : V ≤ M := hV.trans (le_max_left _ _)
  by_cases hSmall : a/(2*M) ≤ 1
  · have hθ : dysonCountOptimizedTheta a B=a/(2*M) := min_eq_right hSmall
    rw [hθ]
    have hE : (a/(2*M))^2*M-(a/(2*M))*a= -a^2/(4*M) := by field_simp;ring
    calc
      _ ≤ (a/(2*M))^2*M-(a/(2*M))*a :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hVM (sq_nonneg _)) _
      _ = -a^2/(4*M) := hE
      _ ≤ _ := by simpa only [neg_div] using
        (neg_le_neg (min_le_right (a/2) (a^2/(4*M))))
  · have hLarge : 2*M ≤ a := by
      have h := (lt_div_iff₀ (mul_pos (by norm_num) hM)).mp (lt_of_not_ge hSmall)
      linarith
    have hθ : dysonCountOptimizedTheta a B=1 := min_eq_left (le_of_not_ge hSmall)
    rw [hθ,one_pow,one_mul,one_mul]
    have hE : V-a ≤ -a/2 := by linarith
    exact hE.trans (by simpa only [neg_div] using
      (neg_le_neg (min_le_left (a/2) (a^2/(4*M)))))

theorem deformedDysonCount_signed_tail_optimized {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s a σ B : ℝ) (hσ : σ=1 ∨ σ= -1)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hVar : deformedDysonCountVariance t x.val s ≤ B) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
      {y | a ≤ σ*((gueCountAbove s y:ℝ)-deformedDysonCountMean t x.val s)} ≤
      ENNReal.ofReal (Real.exp (-min (a/2) (a^2/(4*max B 1)))) :=
  (deformedDysonCount_signed_tail hn ht x s a σ hσ
    (dysonCountOptimizedTheta_mem_Icc ha hB)).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (dysonCountOptimizedExponent_le ha hVar)))

theorem deformedDysonCount_abs_tail_optimized {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s a B : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hVar : deformedDysonCountVariance t x.val s ≤ B) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
      {y | a ≤ |(gueCountAbove s y:ℝ)-deformedDysonCountMean t x.val s|} ≤
      ENNReal.ofReal (2*Real.exp (-min (a/2) (a^2/(4*max B 1)))) := by
  have hPlus := deformedDysonCount_signed_tail_optimized hn ht x s a 1 B (Or.inl rfl) ha hB hVar
  have hMinus := deformedDysonCount_signed_tail_optimized hn ht x s a (-1) B (Or.inr rfl) ha hB hVar
  have hSub : {y : Fin n → ℝ | a ≤ |(gueCountAbove s y:ℝ)-deformedDysonCountMean t x.val s|} ⊆
      {y | a ≤ 1*((gueCountAbove s y:ℝ)-deformedDysonCountMean t x.val s)} ∪
      {y | a ≤ (-1)*((gueCountAbove s y:ℝ)-deformedDysonCountMean t x.val s)} := by
    intro y hy
    change a ≤ |(gueCountAbove s y:ℝ)-deformedDysonCountMean t x.val s| at hy
    rcases le_abs.mp hy with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hPlus hMinus).trans_eq ?_))
  rw [←ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  ring

theorem closedDysonCount_signed_tail_optimized {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s a σ B : ℝ) (hσ : σ=1 ∨ σ= -1)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hVar : closedDysonCountVariance t x s ≤ B) :
    dysonMotionMeasure t x {y | a ≤ σ*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)} ≤
      ENNReal.ofReal (Real.exp (-min (a/2) (a^2/(4*max B 1)))) :=
  (closedDysonCount_signed_tail hn ht x s a σ hσ
    (dysonCountOptimizedTheta_mem_Icc ha hB)).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (dysonCountOptimizedExponent_le ha hVar)))

theorem closedDysonCount_abs_tail_optimized {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s a B : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hVar : closedDysonCountVariance t x s ≤ B) :
    dysonMotionMeasure t x {y | a ≤ |(gueCountAbove s y:ℝ)-closedDysonCountMean t x s|} ≤
      ENNReal.ofReal (2*Real.exp (-min (a/2) (a^2/(4*max B 1)))) := by
  have hPlus := closedDysonCount_signed_tail_optimized hn ht x s a 1 B (Or.inl rfl) ha hB hVar
  have hMinus := closedDysonCount_signed_tail_optimized hn ht x s a (-1) B (Or.inr rfl) ha hB hVar
  have hSub : {y : Fin n → ℝ | a ≤ |(gueCountAbove s y:ℝ)-closedDysonCountMean t x s|} ⊆
      {y | a ≤ 1*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)} ∪
      {y | a ≤ (-1)*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)} := by
    intro y hy
    change a ≤ |(gueCountAbove s y:ℝ)-closedDysonCountMean t x s| at hy
    rcases le_abs.mp hy with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hPlus hMinus).trans_eq ?_))
  rw [←ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  ring

end
end AggarwalHuang
