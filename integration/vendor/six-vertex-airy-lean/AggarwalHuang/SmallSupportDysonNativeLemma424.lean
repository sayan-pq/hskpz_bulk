import AggarwalHuang.DysonBrownianPathLaw
import AggarwalHuang.SmallSupportDysonLemma424

/-!
# Lemma 4.24 for the uniquely constructed native Dyson process

The simultaneous small-support gap estimate holds for the continuous
native process specified by its genuine Dyson transition kernels. The
good event is written at the paper's physical times and ranks, and the
same constant controls the support width and the probability bound.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

def dysonPaperGapGood (n : ℕ) {B : ℝ} (hB : 0 < B) (R η : ℝ) :
    Set (HermitianBrownianEigenPath n) :=
  {p | ∀ (t : ℝ) (ht : t ∈ Icc B⁻¹ B),∀ i j : Fin n,i < j → j.val < n/2 →
    |p (dysonPaperObservationTime hB ht) i.rev-p (dysonPaperObservationTime hB ht) j.rev| ≤
      (R*Real.sqrt t)*(onScaleRankHeight j-onScaleRankHeight i)+η*onScaleInverseRank i}

theorem dysonPaperGapGood_eq_compl (n : ℕ) {B : ℝ} (hB : 0 < B) (R η : ℝ) :
    dysonPaperGapGood n hB R η=(spectralPathGapFailure n B⁻¹ B R η)ᶜ := by
  ext p
  rw [mem_compl_iff,spectralPathGapFailure_iff_paper_times hB R η p]
  simp only [dysonPaperGapGood,mem_setOf_eq,spectralAbsoluteGapFailure,not_exists,not_and,not_lt]

theorem smallSupport_dysonGap_lemma424_nativePathLaw {B : ℝ} (hB : 1 < B) :
    ∃ κ > (0:ℝ),∀ m : ℕ,∀ x : closedChamber (m+1),
      x.val (Fin.last m)-x.val 0 < κ*onScaleTime (m+1)^2 →
      ∀ μ : Measure (HermitianBrownianEigenPath (m+1)),
        IsDysonBrownianPathLaw (mul_pos (zero_lt_one.trans hB) (onScaleTime_pos (Nat.succ_pos m))) x μ →
        μ (spectralPathGapFailure (m+1) B⁻¹ B 25 ((Real.log (criticalCount m))^20)) ≤
          ENNReal.ofReal (κ⁻¹*Real.exp (-κ*(Real.log (criticalCount m))^2)) := by
  obtain ⟨κ,hκ,hTail⟩ := smallSupport_dysonGap_lemma424 hB
  refine ⟨κ,hκ,?_⟩
  intro m x hx μ hμ
  rw [(isDysonBrownianPathLaw_iff _ x μ).mp hμ]
  exact hTail m x hx

theorem smallSupport_dysonGap_lemma424_goodProbability {B : ℝ} (hB : 1 < B) :
    ∃ κ > (0:ℝ),∀ m : ℕ,∀ x : closedChamber (m+1),
      x.val (Fin.last m)-x.val 0 < κ*onScaleTime (m+1)^2 →
      ∀ μ : Measure (HermitianBrownianEigenPath (m+1)),
        IsDysonBrownianPathLaw (mul_pos (zero_lt_one.trans hB) (onScaleTime_pos (Nat.succ_pos m))) x μ →
        1-κ⁻¹*Real.exp (-κ*(Real.log (criticalCount m))^2) ≤
          μ.real (dysonPaperGapGood (m+1) (zero_lt_one.trans hB) 25 ((Real.log (criticalCount m))^20)) := by
  obtain ⟨κ,hκ,hTail⟩ := smallSupport_dysonGap_lemma424_nativePathLaw hB
  refine ⟨κ,hκ,?_⟩
  intro m x hx μ hμ
  haveI : IsProbabilityMeasure μ := hμ.1
  have hBad := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail m x hx μ hμ)
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hκ.le) (Real.exp_nonneg _))] at hBad
  have hMass := measureReal_add_measureReal_compl (μ := μ)
    (isOpen_spectralPathGapFailure (m+1) B⁻¹ B 25 ((Real.log (criticalCount m))^20)).measurableSet
  rw [measureReal_univ_eq_one] at hMass
  rw [dysonPaperGapGood_eq_compl]
  change μ.real (spectralPathGapFailure (m+1) B⁻¹ B 25 ((Real.log (criticalCount m))^20)) ≤ _ at hBad
  linarith only [hBad,hMass]

end
end AggarwalHuang
