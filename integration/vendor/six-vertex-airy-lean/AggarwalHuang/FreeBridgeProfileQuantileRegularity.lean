import AggarwalHuang.ConvolutionQuantileCoarseSmoothness
import AggarwalHuang.RandomEmpiricalProfileProperties
import AggarwalHuang.StieltjesConvolutionDensityEnvelope

/-!
# Quantile regularity for an actual random-source profile

The negative-tail field of Proposition 11.2 supplies the global tail
envelope required by the actual convolution regularity theorem. Every
finite empirical source has compact support, so no additional source
geometry, density smoothness, or positivity hypotheses are needed.
Coarse quantile spacing and bounded quantile depth remain explicit.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Topology

noncomputable section

theorem exists_uniform_randomSource_quantile_regularity
    (n : ℕ) {β T D R W : ℝ} (hβ : 0 < β) (hT : 0 < T) (hD : 1 ≤ D)
    (hR : 0 ≤ R) (hW : 0 < W) :
    ∃ εmax > 0,∃ C > 0,∀ {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
      {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ),β ≤ τ → τ ≤ T → ∀ p : Ω,
      let ν := semicircleFreeConvolutionMeasure
        (M.toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A p) hM) hτ
      let γ := upperTailQuantile (fun x => ν.real (Ici x))
      (∀ q : ℝ,q ≤ -1 → ν.real (Ici q) ≤ R*|q|^(3/2:ℝ)) →
      ∀ {lo hi ε : ℝ},0 < lo → hi ≤ ν.real univ → 0 < ε → ε ≤ εmax →
      (∀ y ∈ Icc lo hi,γ y ∈ Ioo (-D) D) →
      (∀ u ∈ Icc lo hi,∀ v ∈ Icc lo hi,ε ≤ |v-u| → |γ v-γ u| ≤ W*|v-u|) →
      ContDiffOn ℝ ((n:WithTop ℕ∞)+1) γ (Ioo lo (hi-ε)) ∧
        ∀ j ≤ n,∀ y ∈ Ioo lo (hi-ε),|iteratedDeriv (j+1) γ y| ≤ C := by
  obtain ⟨εmax,hεmax,C,hC,hRegularity⟩ :=
    exists_uniform_convolution_quantile_smoothness_of_coarse_spacing n hβ hT hD hR hW
  refine ⟨εmax,hεmax,C,hC,?_⟩
  intro Ω m A M τ hM hτ hτLower hτUpper p ν γ hNegative lo hi ε hLo hHi hε hεUpper hDepth hCoarse
  let μ := M.toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ)
  have hμ : μ ≠ 0 := smul_dysonEmpiricalLaw_ne_zero (A p) hM
  have hSource : ∀ᵐ z ∂μ,|z| ≤ empiricalSourceRadius (A p) :=
    ae_smul_dysonEmpiricalLaw_mem_of_all (A p) M
      (measurableSet_le continuous_abs.measurable measurable_const) (abs_le_empiricalSourceRadius (A p))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hSource
  have hTail := tail_envelope_of_negative_Ici_tail ν hNegative
  exact hRegularity μ hμ hτ hτLower hτUpper hSource hTail hLo hHi hε hεUpper hDepth hCoarse

end
end AggarwalHuang
