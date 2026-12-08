import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Nat.Find

/-!
# A volume bound for finite metric nets
-/

namespace AggarwalHuang

open Set Metric MeasureTheory MeasureTheory.Measure Module
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

private theorem card_le_packing (μ : Measure E) [IsAddHaarMeasure μ]
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (F : Finset E)
    (hF : (↑F : Set E) ⊆ closedBall (0 : E) r)
    (hSep : (↑F : Set E).Pairwise (fun x y => δ ≤ dist x y)) :
    (F.card : ℝ) ≤ (1 + 2*r/δ)^finrank ℝ E := by
  let s : ℝ := δ/2
  have hs : 0 < s := by dsimp only [s]; positivity
  have hR : 0 < r+s := add_pos_of_nonneg_of_pos hr hs
  have hDis : (↑F : Set E).PairwiseDisjoint (fun x => ball x s) := by
    intro x hx y hy hxy
    change Disjoint (ball x s) (ball y s)
    rw [disjoint_left]
    intro z hzx hzy
    have h := dist_triangle x z y
    have h₁ : dist x z < s := by rw [dist_comm]; exact hzx
    have h₂ : dist z y < s := hzy
    have h₃ := hSep hx hy hxy
    dsimp only [s] at *
    linarith only [h,h₁,h₂,h₃]
  have hsub : (⋃ x ∈ F, ball x s) ⊆ ball (0 : E) (r+s) := by
    intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    obtain ⟨hxF,hzx⟩ := mem_iUnion.mp hx
    change dist z 0 < r+s
    have hx₀ : dist x 0 ≤ r := hF hxF
    have hzx' : dist z x < s := hzx
    exact (dist_triangle z x 0).trans_lt (by linarith only [hzx',hx₀])
  have hμ := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hDis (fun _ _ => measurableSet_ball), addHaar_ball_of_pos μ _ hR] at hμ
  simp_rw [addHaar_ball_of_pos μ _ hs] at hμ
  let v := μ (ball (0 : E) 1)
  have hv : v ≠ ∞ := measure_ball_lt_top.ne
  have hv₀ : 0 < v := measure_ball_pos μ _ zero_lt_one
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv) hμ
  have hReal' : (F.card : ℝ)*s^finrank ℝ E*v.toReal ≤ (r+s)^finrank ℝ E*v.toReal := by
    simpa only [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ s^finrank ℝ E),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (r+s)^finrank ℝ E), mul_assoc, v] using hReal
  have h := le_of_mul_le_mul_right hReal' (ENNReal.toReal_pos hv₀.ne' hv)
  apply le_trans ((le_div_iff₀ (pow_pos hs _)).mpr h)
  apply le_of_eq
  rw [← div_pow]
  congr 1
  dsimp only [s]
  field_simp [hδ.ne']
  ring

/-- A subset of the radius-r ball has a δ-net with at most
`(1 + 2*r/δ)^d` points in real dimension d. -/
theorem exists_finset_net_card_le (μ : Measure E) [IsAddHaarMeasure μ]
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (S : Set E)
    (hS : S ⊆ closedBall (0 : E) r) :
    ∃ F : Finset E, (↑F : Set E) ⊆ S ∧
      (∀ x ∈ S, ∃ y ∈ F, dist x y < δ) ∧
      (F.card : ℝ) ≤ (1 + 2*r/δ)^finrank ℝ E := by
  classical
  let C := (1 + 2*r/δ)^finrank ℝ E
  let Good (F : Finset E) := (↑F : Set E) ⊆ S ∧
    (↑F : Set E).Pairwise (fun x y => δ ≤ dist x y)
  let P (n : ℕ) := ∃ F : Finset E, Good F ∧ F.card = n
  have hC (F : Finset E) (h : Good F) : (F.card : ℝ) ≤ C :=
    card_le_packing μ hr hδ F (h.1.trans hS) h.2
  obtain ⟨B,hB⟩ := exists_nat_gt C
  have hBound (F : Finset E) (h : Good F) : F.card ≤ B := by
    exact_mod_cast (hC F h).trans hB.le
  have hP : P 0 := by
    refine ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  let N := Nat.findGreatest P B
  obtain ⟨F, hF, hFcard⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hP
  refine ⟨F,hF.1,fun x hx => ?_,hC F hF⟩
  by_contra hcov
  push_neg at hcov
  have hnot : x ∉ F := fun hxF => by simpa only [dist_self, not_le.mpr hδ] using hcov x hxF
  have hinsert : Good (insert x F) := by
    refine ⟨by simpa only [Finset.coe_insert, insert_subset_iff] using And.intro hx hF.1, ?_⟩
    intro a ha b hb hab
    rw [Finset.coe_insert, mem_insert_iff] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hcov b hb
    · rcases hb with rfl | hb
      · rw [dist_comm]
        exact hcov a ha
      · exact hF.2 ha hb hab
  have hle := Nat.le_findGreatest (P := P) (hBound _ hinsert)
    (show P (insert x F).card from ⟨insert x F,hinsert,rfl⟩)
  rw [Finset.card_insert_of_notMem hnot, hFcard] at hle
  exact (Nat.not_succ_le_self N) hle

end

end AggarwalHuang
