import AggarwalHuang.ProfileQuantileTailGrowth
import AggarwalHuang.StieltjesConvolutionDensityEnvelope
import AggarwalHuang.StieltjesConvolutionSharpSupport

/-!
# The profile density bounds from its classical-location envelope

This is the deterministic part of the proof of Proposition 11.2. The
quantile upper bound first yields (11.5), which verifies Assumption 9.2.
The actual semicircle-convolution density estimate then gives (11.6).
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Fixed source and depth-envelope constants give all support, density
and tail estimates for the actual convolution, uniformly in its size. -/
theorem exists_convolutionProfile_bounds_of_classical_upper_bounds
    {B P : ℝ} (hB : 1 ≤ B) (hP : 1 ≤ P) :
    ∃ U : ℝ,2 ≤ U ∧ P ≤ U ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
        {L τ : ℝ},∀ (_hL : 1 ≤ L) (hτ : 0 < τ),B⁻¹ ≤ τ → τ ≤ B →
      ∀ {n k : ℕ},0 < n → 0 < k →
      μ.real univ=(n:ℝ)/(k:ℝ) → μ.real univ=L^(3/2:ℝ) →
      (∀ᵐ x ∂μ,x ∈ Icc (-4*B*L) 0) →
      ∀ m₀ : ℕ,((m₀:ℝ)+2)/(k:ℝ) ≤ 1 →
      let ν := semicircleFreeConvolutionMeasure μ hμ hτ
      (∀ j < n,m₀ ≤ j →
        upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)) ≤
          P-P⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) →
      Integrable (semicircleConvolutionDensity μ hμ hτ) volume ∧
      (∀ x,0 ≤ semicircleConvolutionDensity μ hμ hτ x ∧
        semicircleConvolutionDensity μ hμ hτ x ≤ U*(max 1 (-x))^(3/4:ℝ)) ∧
      (∀ x ∉ Icc (-U*L) (U*L^(3/4:ℝ)),semicircleConvolutionDensity μ hμ hτ x=0) ∧
      (∀ x : ℝ,x ≤ -1 → ν.real (Ici x) ≤ U*|x|^(3/2:ℝ)) ∧
      ν.real (Ici U) ≤ ((m₀:ℝ)+1/2)/(k:ℝ) := by
  let C₀ := 1+(P*(P+1))^(3/2:ℝ)
  let B₁ := max B C₀
  let S := 4*B+2*Real.sqrt B
  let C₁ := (32*B₁^2+1)*(2048*B₁^2+1)^2*B₁+1
  let U := 2+P+B₁+S+C₁
  have hBPos : 0 < B := zero_lt_one.trans_le hB
  have hPPos : 0 < P := zero_lt_one.trans_le hP
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hB₁ : 1 ≤ B₁ := hB.trans (le_max_left _ _)
  have hB₁Pos : 0 < B₁ := zero_lt_one.trans_le hB₁
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hU : 2 ≤ U := by dsimp only [U]; linarith only [hP,hB₁,hS,hC₁]
  have hPU : P ≤ U := by dsimp only [U]; linarith only [hB₁,hS,hC₁]
  have hB₁U : B₁ ≤ U := by dsimp only [U]; linarith only [hP,hS,hC₁]
  have hSU : S ≤ U := by dsimp only [U]; linarith only [hP,hB₁,hC₁]
  have hC₁U : C₁ ≤ U := by dsimp only [U]; linarith only [hP,hB₁,hS]
  have hTU : 2*Real.sqrt B ≤ U := by
    have hBS : 2*Real.sqrt B ≤ S := by dsimp only [S]; linarith only [hBPos]
    exact hBS.trans hSU
  refine ⟨U,hU,hPU,?_⟩
  intro μ _ hμ L τ hL hτ hτLower hτUpper n k hn hk hMass hMassL hSource m₀ hRankCost ν hUpper
  have hBound : ∀ᵐ x ∂μ,|x| ≤ 4*B*L := hSource.mono fun x hx => by
    rw [abs_of_nonpos hx.2]
    linarith only [hx.1]
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hBound
  have hνMass : ν.real univ=(n:ℝ)/(k:ℝ) := by
    rw [measureReal_def,show ν=semicircleFreeConvolutionMeasure μ hμ hτ from rfl,
      semicircleFreeConvolutionMeasure_univ μ hμ hτ hBound]
    exact hMass
  have hνSupp : ν (Icc (-S*L) (2*Real.sqrt B*L^(3/4:ℝ)))ᶜ=0 :=
    semicircleFreeConvolutionMeasure_prop93_support μ hμ hτ hτUpper hL hMassL hSource
  have hNegative := polynomial_tail_growth_of_midrank_upper_bounds hn hk hνMass hνSupp hP m₀ hRankCost hUpper
  have hNegativeB₁ (x : ℝ) (hx : x ≤ -1) : ν.real (Ioi x) ≤ B₁*|x|^(3/2:ℝ) := by
    exact ((measureReal_mono (μ := ν) Ioi_subset_Ici_self).trans (hNegative x hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg x) _))
  have hEnvelope := tail_envelope_of_negative_tail ν hNegativeB₁
  have hτLowerB₁ : B₁⁻¹ ≤ τ :=
    ((inv_le_inv₀ hB₁Pos hBPos).mpr (le_max_left _ _)).trans hτLower
  have hτUpperB₁ : τ ≤ B₁ := hτUpper.trans (le_max_left _ _)
  have hDensity (x : ℝ) : semicircleConvolutionDensity μ hμ hτ x ≤ C₁*(max 1 (-x))^(3/4:ℝ) :=
    semicircleConvolutionDensity_le_uniform_tail_envelope μ hμ hτ hBound hB₁ hτLowerB₁ hτUpperB₁ hEnvelope x
  refine ⟨(continuous_semicircleConvolutionDensity μ hμ hτ).integrable_of_hasCompactSupport
    (hasCompactSupport_semicircleConvolutionDensity μ hμ hτ hBound),?_,?_,?_,?_⟩
  · intro x
    exact ⟨semicircleConvolutionDensity_nonneg μ hμ hτ x,(hDensity x).trans
      (mul_le_mul_of_nonneg_right hC₁U (Real.rpow_nonneg (zero_le_one.trans (le_max_left ..)) _))⟩
  · intro x hx
    apply semicircleConvolutionDensity_eq_zero_of_not_mem_prop93_support μ hμ hτ hτUpper hL hMassL hSource
    intro hRaw
    apply hx
    have hLower : -U*L ≤ -S*L := by
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hSU (zero_le_one.trans hL))
    exact ⟨hLower.trans hRaw.1,
      hRaw.2.trans (mul_le_mul_of_nonneg_right hTU (Real.rpow_nonneg (zero_le_one.trans hL) _))⟩
  · intro x hx
    exact (hNegative x hx).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hB₁U) (Real.rpow_nonneg (abs_nonneg x) _))
  · exact (measureReal_mono (μ := ν) (Ici_subset_Ici.mpr hPU)).trans
      (top_tail_le_of_midrank_upper_bounds hn hk hνMass hνSupp hPPos m₀ hUpper)

end
end AggarwalHuang
