import AggarwalHuang.CompactComplexExteriorLines

/-! # Genuine common exterior lines for both moving native contour windows -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

theorem exists_native_moving_exterior_lines
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂) (margin : ℝ) :
    ∃ cL cR : ℝ → ℝ,∀ T : ℝ,
      cL T < -|margin|-1 ∧ |margin|+1 < cR T ∧
      ∀ r ∈ Icc (-T) T,cL T < (S₁ r).re ∧ (S₁ r).re < cR T ∧
        cL T < (S₂ r).re ∧ (S₂ r).re < cR T := by
  classical
  have hEach (T : ℝ) : ∃ l u : ℝ,l < -|margin|-1 ∧ |margin|+1 < u ∧
      ∀ r ∈ Icc (-T) T,l < (S₁ r).re ∧ (S₁ r).re < u ∧ l < (S₂ r).re ∧ (S₂ r).re < u := by
    have hK : IsCompact (S₁ '' Icc (-T) T ∪ S₂ '' Icc (-T) T) :=
      (isCompact_Icc.image hS₁).union (isCompact_Icc.image hS₂)
    obtain ⟨l,u,hL,hU,hWindow⟩ := IsCompact.exists_strict_real_exterior_lines hK margin
    exact ⟨l,u,hL,hU,fun r hr =>
      ⟨(hWindow _ (Or.inl (mem_image_of_mem S₁ hr))).1,
        (hWindow _ (Or.inl (mem_image_of_mem S₁ hr))).2,
        (hWindow _ (Or.inr (mem_image_of_mem S₂ hr))).1,
        (hWindow _ (Or.inr (mem_image_of_mem S₂ hr))).2⟩⟩
  choose cL cR h using hEach
  exact ⟨cL,cR,h⟩

theorem exists_native_cofinal_moving_exterior_lines
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂) (margin : ℝ)
    (hLeft : Tendsto (fun r => (S₁ r).re) atBot atBot)
    (hRight : Tendsto (fun r => (S₁ r).re) atTop atTop) :
    ∃ cL cR : ℝ → ℝ,Tendsto cL atTop atBot ∧ Tendsto cR atTop atTop ∧
      ∀ T : ℝ,cL T < -|margin|-1 ∧ |margin|+1 < cR T ∧
        ∀ r ∈ Icc (-T) T,cL T < (S₁ r).re ∧ (S₁ r).re < cR T ∧
          cL T < (S₂ r).re ∧ (S₂ r).re < cR T := by
  obtain ⟨cL,cR,h⟩ := exists_native_moving_exterior_lines S₁ S₂ hS₁ hS₂ margin
  refine ⟨cL,cR,?_,?_,h⟩
  · apply tendsto_atBot.2
    intro M
    filter_upwards [eventually_ge_atTop (0:ℝ),(hLeft.comp tendsto_neg_atTop_atBot).eventually_le_atBot M]
      with T hT hM
    exact ((h T).2.2 (-T) ⟨le_rfl,by linarith only [hT]⟩).1.le.trans hM
  · apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (0:ℝ),hRight.eventually_ge_atTop M] with T hT hM
    exact hM.trans (((h T).2.2 T ⟨by linarith only [hT],le_rfl⟩).2.1.le)

end
end AggarwalHuang
