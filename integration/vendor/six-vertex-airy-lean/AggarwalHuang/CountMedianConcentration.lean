import AggarwalHuang.CountTwoTailProduct
import AggarwalHuang.FiniteCountMedian

/-!
# Count concentration about a deterministic median

The two-tail product bound gives the constants in Lemma 4.12 for a
bounded count with the Poisson exponential-moment bound.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory

noncomputable section

/-- A fixed count median gives the concentration bound in Lemma 4.12
for every truncation level and deviation parameter. -/
theorem exists_count_median_concentration_of_poisson_mgf_bounded
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℕ) (hN : Measurable N) (n : ℕ) (hBound : ∀ ω,N ω ≤ n) (m : ℝ)
    (hInt : ∀ θ : ℝ,Integrable (fun ω => Real.exp (θ*(N ω:ℝ))) P)
    (hMgf : ∀ θ : ℝ,mgf (fun ω => (N ω:ℝ)) P θ ≤ Real.exp (m*(Real.exp θ-1))) :
    ∃ Y : ℝ,Y ∈ Icc 0 (n:ℝ) ∧ ∀ B : ℝ,1 ≤ B → ∀ r : ℝ,1 ≤ r →
      P.real {ω | r*Real.sqrt B ≤ |(N ω:ℝ)-Y|} ≤
        4*Real.exp (-r^2/4)+2*P.real {ω | B < (N ω:ℝ)} := by
  obtain ⟨k,hk,hLow,hHigh⟩ := exists_bounded_count_median P N hN n hBound
  let X := fun ω => (N ω:ℝ)
  let Y := (k:ℝ)
  have hY : 0 ≤ Y := Nat.cast_nonneg k
  have hMedianLow : (1/2:ℝ) ≤ P.real {ω | X ω ≤ Y} := by
    simpa only [X,Y,Nat.cast_le] using hLow
  have hMedianHigh : (1/2:ℝ) ≤ P.real {ω | Y ≤ X ω} := by
    simpa only [X,Y,Nat.cast_le] using hHigh
  refine ⟨Y,⟨hY,Nat.cast_le.mpr hk⟩,?_⟩
  intro B hB r hr
  let Bad := {ω | B < X ω}
  let E := {ω | r*Real.sqrt B ≤ |X ω-Y|}
  by_cases hTail : P.real Bad < 1/2
  · have hYB : Y ≤ B := bounded_count_median_le_of_upper_tail P N k hHigh hTail
    have hBp : 0 < B := zero_lt_one.trans_le hB
    let a := r*Real.sqrt B
    let e := Real.exp (-r^2/4)
    have ha : 0 ≤ a := mul_nonneg (zero_le_one.trans hr) (Real.sqrt_nonneg B)
    have hScale : -a^2/(4*B)= -r^2/4 := by
      dsimp only [a]
      rw [mul_pow,Real.sq_sqrt hBp.le]
      field_simp [hBp.ne']
    let Lower := {ω | X ω ≤ Y-a}
    let UpperGood := {ω | Y+a ≤ X ω ∧ X ω ≤ B}
    have hLower : P.real Lower ≤ 2*e := by
      by_cases hThreshold : 0 ≤ Y-a
      · have hProduct := count_two_tail_product_of_poisson_mgf P X m hInt hMgf
          hThreshold (show Y-a ≤ Y by linarith only [ha]) hYB hBp
        rw [show Y-(Y-a)=a by ring,hScale] at hProduct
        have hHalf := mul_le_mul_of_nonneg_left hMedianHigh
          (show 0 ≤ P.real Lower from measureReal_nonneg)
        change P.real Lower*P.real {ω | Y ≤ X ω} ≤ e at hProduct
        nlinarith only [hHalf,hProduct]
      · have hEmpty : Lower=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro ω hω
          have hNon : 0 ≤ X ω := Nat.cast_nonneg (N ω)
          change X ω ≤ Y-a at hω
          linarith only [hNon,hω,lt_of_not_ge hThreshold]
        rw [hEmpty,measureReal_empty]
        positivity
    have hUpper : P.real UpperGood ≤ 2*e := by
      by_cases hThreshold : Y+a ≤ B
      · have hProduct := count_two_tail_product_of_poisson_mgf P X m hInt hMgf
          hY (show Y ≤ Y+a by linarith only [ha]) hThreshold hBp
        rw [show (Y+a)-Y=a by ring,hScale] at hProduct
        have hHalf := mul_le_mul_of_nonneg_right hMedianLow
          (show 0 ≤ P.real {ω | Y+a ≤ X ω} from measureReal_nonneg)
        have hUpperTail : P.real {ω | Y+a ≤ X ω} ≤ 2*e := by
          change P.real {ω | X ω ≤ Y}*P.real {ω | Y+a ≤ X ω} ≤ e at hProduct
          nlinarith only [hHalf,hProduct]
        exact (measureReal_mono (show UpperGood ⊆ {ω | Y+a ≤ X ω} from fun _ h => h.1)).trans hUpperTail
      · have hEmpty : UpperGood=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro ω hω
          change Y+a ≤ X ω ∧ X ω ≤ B at hω
          linarith only [hω.1,hω.2,lt_of_not_ge hThreshold]
        rw [hEmpty,measureReal_empty]
        positivity
    have hSub : E ⊆ (Lower ∪ UpperGood) ∪ Bad := by
      intro ω hω
      have hCases : a ≤ X ω-Y ∨ a ≤ -(X ω-Y) := by
        simpa only [E,a,abs_eq_max_neg,le_max_iff] using hω
      rcases hCases with hUpper | hLower
      · by_cases hBad : B < X ω
        · exact Or.inr hBad
        · exact Or.inl (Or.inr ⟨by linarith only [hUpper],le_of_not_gt hBad⟩)
      · exact Or.inl (Or.inl (by change X ω ≤ Y-a; linarith only [hLower]))
    have hUnion := (measureReal_mono (μ := P) hSub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    have hAll := hUnion.trans (add_le_add_right (measureReal_union_le Lower UpperGood) (P.real Bad))
    have hResult := hAll.trans (add_le_add_right (add_le_add hLower hUpper) (P.real Bad))
    have hBadNon : 0 ≤ P.real Bad := measureReal_nonneg
    change P.real E ≤ 4*e+2*P.real Bad
    nlinarith only [hResult,hBadNon]
  · have hTailLarge : (1/2:ℝ) ≤ P.real Bad := le_of_not_gt hTail
    have hOne : P.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq measureReal_univ_eq_one
    have hExp : 0 ≤ Real.exp (-r^2/4) := Real.exp_nonneg _
    change P.real E ≤ 4*Real.exp (-r^2/4)+2*P.real Bad
    linarith only [hOne,hTailLarge,hExp]

/-- The concentration estimate with only the nonnegativity of the center
retained, for callers that do not need its boundedness. -/
theorem exists_count_median_concentration_of_poisson_mgf
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℕ) (hN : Measurable N) (n : ℕ) (hBound : ∀ ω,N ω ≤ n) (m : ℝ)
    (hInt : ∀ θ : ℝ,Integrable (fun ω => Real.exp (θ*(N ω:ℝ))) P)
    (hMgf : ∀ θ : ℝ,mgf (fun ω => (N ω:ℝ)) P θ ≤ Real.exp (m*(Real.exp θ-1))) :
    ∃ Y : ℝ,0 ≤ Y ∧ ∀ B : ℝ,1 ≤ B → ∀ r : ℝ,1 ≤ r →
      P.real {ω | r*Real.sqrt B ≤ |(N ω:ℝ)-Y|} ≤
        4*Real.exp (-r^2/4)+2*P.real {ω | B < (N ω:ℝ)} := by
  obtain ⟨Y,hY,hTail⟩ := exists_count_median_concentration_of_poisson_mgf_bounded
    P N hN n hBound m hInt hMgf
  exact ⟨Y,hY.1,hTail⟩

end
end AggarwalHuang
