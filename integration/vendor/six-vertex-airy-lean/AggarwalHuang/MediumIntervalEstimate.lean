import AggarwalHuang.HighPointInterval
import AggarwalHuang.LowIntervalEstimate

/-!
# The interval estimate of Proposition 6.3

Three applications of Lemma 6.4 produce side hits. Lemma 6.5 uses two
of them to bound the line from below. Lemma 6.6 uses the remaining
hit to bound the line from above on the entire central interval.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem measure_union_five_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A B C D E : Set α) {q : ℝ≥0∞}
    (hA : μ A ≤ q) (hB : μ B ≤ q) (hC : μ C ≤ q) (hD : μ D ≤ q) (hE : μ E ≤ q) :
    μ (A ∪ (B ∪ (C ∪ (D ∪ E)))) ≤ 5*q := by
  calc
    _ ≤ μ A + (μ B + (μ C + (μ D + μ E))) :=
      (measure_union_le _ _).trans
        (add_le_add_right ((measure_union_le _ _).trans
          (add_le_add_right ((measure_union_le _ _).trans
            (add_le_add_right (measure_union_le _ _) _)) _)) _)
    _ ≤ q + (q + (q + (q + q))) := by gcongr
    _ = 5*q := by
      rw [show (5 : ℝ≥0∞) = 1+(1+(1+(1+1))) by norm_num,
        add_mul, add_mul, add_mul, add_mul, one_mul]

/-- The local form of Proposition 6.3, before the finite union over
indices and intervals. -/
theorem exists_mediumInterval_logCubeTail_of_snapshot (hSnap : HasHermitianTopSnapshotBound)
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) :
    ∃ C > 1, ∀ (m : ℕ) (T : ℝ),
      let r := onScaleTime (m+1)
      let S := 8*r
      μ (topEvent (r^2/200) (Icc (T-3*S) (T+4*S)) ∩
        (mediumEvent m (r^2/100) (450*r^2) (Icc T (T+S)))ᶜ) ≤
          ENNReal.ofReal (C*Real.exp (-(Real.log ((m+1 : ℕ) : ℝ))^3)) := by
  obtain ⟨C₁,hC₁,hLow⟩ := exists_lowInterval_with_top_logCubeTail hG
  obtain ⟨C₂,hC₂,hPoint⟩ := exists_lowPointInterval_logCubeTail
  obtain ⟨C₃,hC₃,hHigh⟩ := exists_highPointInterval_logCubeTail_of_snapshot hSnap
  let C := C₁+C₂+C₃
  have hC : 1 < 5*C := by dsimp only [C]; linarith only [hC₁,hC₂,hC₃]
  refine ⟨5*C,hC,?_⟩
  intro m T r S
  have hr : 0 < r := onScaleTime_pos (Nat.succ_pos m)
  have hS : 0 < S := mul_pos (by norm_num) hr
  let d := 20*r^2
  let e := Real.exp (-(Real.log ((m+1 : ℕ) : ℝ))^3)
  let Q := ENNReal.ofReal (C*e)
  let U := topEvent (r^2/200) (Icc (T-3*S) (T+4*S))
  let A (a : ℝ) := lowLineOn m d (Icc a (a+S)) ∩ topEvent (r^2) {a,a+S/2,a+S}
  let a₁ := T-3*S
  let a₂ := T+2*S
  let a₃ := T+3*S
  have hA (a : ℝ) :
      μ (A a) ≤ ENNReal.ofReal (C₁*e) := by
    have hh := hLow (m+1) (Nat.succ_pos m) (a+S/2)
    dsimp only at hh
    have ha₁ : a + S/2 - 4*onScaleTime (m+1) = a := by dsimp only [S,r]; ring
    have ha₂ : a + S/2 + 4*onScaleTime (m+1) = a+S := by dsimp only [S,r]; ring
    simpa only [A, d, e, ha₁, ha₂, Nat.add_sub_cancel] using hh
  have hQ₁ : ENNReal.ofReal (C₁*e) ≤ Q :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₂,hC₃]) (Real.exp_nonneg _))
  have hQ₂ : ENNReal.ofReal (C₂*e) ≤ Q :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₁,hC₃]) (Real.exp_nonneg _))
  have hQ₃ : ENNReal.ofReal (C₃*e) ≤ Q :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₁,hC₂]) (Real.exp_nonneg _))
  have hSide (a : ℝ) (ha : T-3*S ≤ a) (hb : a+S ≤ T+4*S) {L : Ensemble}
      (hL : L ∈ U) (hA : L ∉ A a) : ∃ t ∈ Icc a (a+S), L ∈ bottomAboveFloor m d t := by
    have hTop : L ∈ topEvent (r^2) {a,a+S/2,a+S} := by
      refine topEvent_mono (by linarith only [sq_nonneg r] : r^2/200 ≤ r^2) ?_ hL
      intro t ht
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl <;> constructor <;> linarith only [ha,hb,hS]
    by_contra! hNo
    apply hA
    refine ⟨?_,hTop⟩
    intro t ht
    have hNt := hNo t ht
    change ¬ parabolicFloor d t < L m t at hNt
    change L m t ≤ parabolicHeight t - d
    simpa only [parabolicFloor, parabolicHeight, neg_div] using (le_of_not_gt hNt)
  have hSub : U ∩ (mediumEvent m (r^2/100) (450*r^2) (Icc T (T+S)))ᶜ ⊆
      A a₁ ∪ (A a₂ ∪ (A a₃ ∪ (lowPointIntervalEvent m T ∪ highPointIntervalEvent m T))) := by
    rintro L ⟨hL,hNot⟩
    by_cases h₁ : L ∈ A a₁
    · exact Or.inl h₁
    by_cases h₂ : L ∈ A a₂
    · exact Or.inr (Or.inl h₂)
    by_cases h₃ : L ∈ A a₃
    · exact Or.inr (Or.inr (Or.inl h₃))
    obtain ⟨x,hx,hX⟩ := hSide a₁ le_rfl (by dsimp only [a₁]; linarith only [hS]) hL h₁
    obtain ⟨y,hy,hY⟩ := hSide a₂ (by dsimp only [a₂]; linarith only [hS])
      (by dsimp only [a₂]; linarith only [hS]) hL h₂
    obtain ⟨z,hz,hZ⟩ := hSide a₃ (by dsimp only [a₃]; linarith only [hS])
      (by dsimp only [a₃]; linarith only [hS]) hL h₃
    change ¬ (∀ t ∈ Icc T (T+S), -L m t - t^2/Real.sqrt 2 ∈ Icc (r^2/100) (450*r^2)) at hNot
    push_neg at hNot
    obtain ⟨t,ht,hFail⟩ := hNot
    apply Or.inr
    apply Or.inr
    apply Or.inr
    by_cases h : r^2/100 ≤ -L m t-t^2/Real.sqrt 2
    · apply Or.inl
      have htBad : 450*r^2 < -L m t-t^2/Real.sqrt 2 :=
        lt_of_not_ge fun h' => hFail ⟨h,h'⟩
      refine ⟨⟨t,⟨?_,ht.2⟩,?_⟩,⟨x,?_,hX⟩,⟨y,?_,hY⟩⟩
      · linarith only [ht.1,hS]
      · change L m t < parabolicFloor (450*r^2) t
        unfold parabolicFloor
        linarith only [htBad]
      · exact ⟨hx.1,by dsimp only [a₁] at hx; linarith only [hx.2]⟩
      · exact ⟨hy.1,by dsimp only [a₂] at hy; linarith only [hy.2]⟩
    · apply Or.inr
      refine ⟨topEvent_mono le_rfl ?_ hL,⟨t,ht,?_⟩,⟨z,?_,hZ⟩⟩
      · intro w hw
        exact ⟨by linarith only [hw.1,hS],hw.2⟩
      · change parabolicFloor (r^2/100) t < L m t
        unfold parabolicFloor
        linarith only [lt_of_not_ge h]
      · exact ⟨hz.1,by dsimp only [a₃] at hz; linarith only [hz.2]⟩
  refine (measure_mono hSub).trans ?_
  refine (measure_union_five_le μ _ _ _ _ _ ((hA a₁).trans hQ₁) ((hA a₂).trans hQ₁)
    ((hA a₃).trans hQ₁) ((hPoint μ hG m T).trans hQ₂) ((hHigh μ hG m T).trans hQ₃)).trans_eq ?_
  rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]
  congr 1
  ring

end

end AggarwalHuang
