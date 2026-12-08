import AggarwalHuang.RandomEmpiricalProfileQuantiles

/-!
# Measurable good events for the actual random profiles

The rank-bracket event and the uniform density-cap event are measurable
from the finite source configuration and the observed heights.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Continuous parameter sections reduce a uniform upper bound to its
countably many rational tests. -/
theorem measurableSet_forall_continuous_real_le
    {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℝ → ℝ) (C : ℝ → ℝ)
    (hSection : ∀ q : ℚ,Measurable (fun ω => F ω (q:ℝ)))
    (hContinuous : ∀ ω,Continuous (F ω)) (hC : Continuous C) :
    MeasurableSet {ω | ∀ x : ℝ,F ω x ≤ C x} := by
  have hSet : {ω | ∀ x : ℝ,F ω x ≤ C x}={ω | ∀ q : ℚ,F ω (q:ℝ) ≤ C (q:ℝ)} := by
    ext ω
    constructor
    · intro h q
      exact h (q:ℝ)
    · intro h x
      exact Rat.denseRange_cast.induction_on x (isClosed_le (hContinuous ω) hC) h
  rw [hSet]
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun q => measurableSet_le (hSection q) measurable_const

/-- The literal rank/height good event for the actual source
convolution is measurable on the auxiliary coupling space. -/
theorem measurableSet_randomSourceProfileRankBrackets
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A H : Ω → Fin (m+1) → ℝ) (hA : Measurable A) (hH : Measurable H)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (padding : ℕ) (scale δ : ℝ) :
    MeasurableSet {ω | ∀ i : Fin (m+1),
      let ν := semicircleFreeConvolutionMeasure
        (M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hM) hτ
      finiteClassicalLocation ν (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
        ((scale*H ω i:ℝ):EReal) ∧
      ((scale*H ω i:ℝ):EReal) ≤
        finiteClassicalLocation ν (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)} := by
  simp only [setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have hHeight : Measurable (fun ω => ((scale*H ω i:ℝ):EReal)) :=
    continuous_coe_real_ereal.measurable.comp (((measurable_pi_apply i).comp hH).const_mul scale)
  exact (measurableSet_le
    ((measurable_randomSourceConvolution_classicalLocation A hA hM hτ (Nat.succ_pos m)
      ((i.val:ℤ)+1+(padding:ℤ))).sub_const (δ:EReal)) hHeight).inter
    (measurableSet_le hHeight
      ((measurable_randomSourceConvolution_classicalLocation A hA hM hτ (Nat.succ_pos m)
        ((i.val:ℤ)+1-(padding:ℤ))).add_const (δ:EReal)))

/-- Finite classical-location bounds give a measurable good event,
with the integer rank range retained literally. -/
theorem measurableSet_randomSourceProfileLocationBounds
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → Fin (m+1) → ℝ) (hA : Measurable A)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) {n : ℕ} (hn : 0 < n)
    (j₀ : ℤ) (lo hi : ℤ → EReal) :
    MeasurableSet {ω | ∀ j : ℤ,j₀ ≤ j → j ≤ n →
      finiteClassicalLocation
        (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
          (smul_dysonEmpiricalLaw_ne_zero (A ω) hM) hτ) n j ∈ Icc (lo j) (hi j)} := by
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurableSet_le measurable_const
      (measurable_randomSourceConvolution_classicalLocation A hA hM hτ hn j)).inter
      (measurableSet_le (measurable_randomSourceConvolution_classicalLocation A hA hM hτ hn j)
        measurable_const)

/-- The density-cap good event of the actual source convolution is
measurable, including its constraints at every real spatial location. -/
theorem measurableSet_randomSourceProfileDensityCap
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → Fin (m+1) → ℝ) (hA : Measurable A)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ)
    (C : ℝ → ℝ) (hC : Continuous C) :
    MeasurableSet {ω | ∀ x : ℝ,randomEmpiricalConvolutionProfile A hM hτ ω x ≤ C x} := by
  have hMeas := measurable_randomEmpiricalConvolutionProfile A hA hM hτ
  have hSection (q : ℚ) : Measurable (fun ω => randomEmpiricalConvolutionProfile A hM hτ ω (q : ℝ)) := by
    have hMap : Measurable (fun ω : Ω => (ω, (q : ℝ))) := measurable_id.prodMk measurable_const
    have h := hMeas.comp hMap
    simpa only [Function.comp_def, Function.uncurry] using h
  exact measurableSet_forall_continuous_real_le _ C hSection
    (continuous_randomEmpiricalConvolutionProfile A hM hτ) hC

end
end AggarwalHuang
