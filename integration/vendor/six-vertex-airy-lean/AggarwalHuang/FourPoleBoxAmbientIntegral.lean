import AggarwalHuang.FourPoleBoxIntegralPermutation

/-! # Ambient-volume and subset forms of the native six-pole-pair box bound -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def fourPoleRealVolume : Measure FourPoleBoxPoint :=
  (((volume : Measure ℝ).prod volume).prod ((volume : Measure ℝ).prod volume))

instance : SFinite fourPoleRealVolume :=
  inferInstanceAs (SFinite (((volume : Measure ℝ).prod volume).prod ((volume : Measure ℝ).prod volume)))

def fourPoleRealBox (R : ℝ) : Set FourPoleBoxPoint :=
  (Icc (-R) R ×ˢ Icc (-R) R) ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)

theorem measurableSet_fourPoleRealBox (R : ℝ) : MeasurableSet (fourPoleRealBox R) :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)

theorem fourPoleBox_product_restrict_eq (R : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    (μ.prod μ).prod (μ.prod μ)=fourPoleRealVolume.restrict (fourPoleRealBox R) := by
  intro μ
  simp only [μ,Measure.prod_restrict,fourPoleRealVolume,fourPoleRealBox]

theorem integrableOn_fourPoleBox_sixPairs_and_integral_le {R : ℝ} (hR : 0 < R)
    (a11 b11 a12 b12 a21 b21 a22 b22 : ℝ) :
    IntegrableOn (fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22)
      (fourPoleRealBox R) fourPoleRealVolume ∧
      (∫ p in fourPoleRealBox R,fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p
        ∂fourPoleRealVolume) ≤ 15000*R^2 := by
  have h := integrable_fourPoleBox_sixPairs_and_integral_le hR a11 b11 a12 b12 a21 b21 a22 b22
  dsimp only at h
  rw [fourPoleBox_product_restrict_eq R] at h
  exact h

/-- The same bound applies to every subset of the ambient box, using
the actual nonnegativity of the six-pair kernel. -/
theorem integrableOn_fourPoleBox_sixPairs_subset_and_integral_le {R : ℝ} (hR : 0 < R)
    {S : Set FourPoleBoxPoint} (hS : S ⊆ fourPoleRealBox R)
    (a11 b11 a12 b12 a21 b21 a22 b22 : ℝ) :
    IntegrableOn (fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22) S fourPoleRealVolume ∧
      (∫ p in S,fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p
        ∂fourPoleRealVolume) ≤ 15000*R^2 := by
  obtain ⟨hI,hB⟩ := integrableOn_fourPoleBox_sixPairs_and_integral_le hR
    a11 b11 a12 b12 a21 b21 a22 b22
  refine ⟨hI.mono_set hS,?_⟩
  exact (setIntegral_mono_set hI
    (ae_of_all _ (fourPoleBoxSixPairs_nonneg a11 b11 a12 b12 a21 b21 a22 b22)) (ae_of_all _ fun _ h => hS h)).trans hB

theorem integrableOn_mul_fourPoleBox_sixPairs_subset_and_integral_le {R c : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c) {S : Set FourPoleBoxPoint} (hS : S ⊆ fourPoleRealBox R)
    (a11 b11 a12 b12 a21 b21 a22 b22 : ℝ) :
    IntegrableOn (fun p => c*fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p)
      S fourPoleRealVolume ∧
      (∫ p in S,c*fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p
        ∂fourPoleRealVolume) ≤ c*(15000*R^2) := by
  obtain ⟨hI,hB⟩ := integrableOn_fourPoleBox_sixPairs_subset_and_integral_le hR hS
    a11 b11 a12 b12 a21 b21 a22 b22
  refine ⟨hI.const_mul c,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hB hc

end
end AggarwalHuang
