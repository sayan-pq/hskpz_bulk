import AggarwalHuang.ClosedDysonParameterizedQuantileBand
import AggarwalHuang.FreeConvolutionClassicalLocations
import AggarwalHuang.RandomEmpiricalProfileProperties
import AggarwalHuang.StieltjesConvolutionSharpSupport

/-!
# Random empirical-profile rank bands from actual count moments

Every finite source has a finite compactly supported semicircle
convolution with continuous tails.  These facts discharge the profile
conditions in the count-to-quantile estimate.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem closedDyson_empirical_finiteClassicalLocation_band_tail_of_count_control_parameter
    {m k : ℕ} (hm : 1 ≤ m) (hk : 0 < k) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (x : closedChamber (m+1)) (padding : ℕ) {δ E V θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hδ : 0 ≤ δ)
    (hMean : ∀ s : ℝ,
      let M := ((m+1:ℕ):ℝ)/(k:ℝ)
      let hM : 0 < M := div_pos (by positivity) (Nat.cast_pos.mpr hk)
      let ν := semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x.val hM) hτ
      |closedDysonCountMean t x s-(k:ℝ)*ν.real (Ici s)| ≤ E)
    (hVar : ∀ s : ℝ,closedDysonCountVariance t x s ≤ V) :
    let M := ((m+1:ℕ):ℝ)/(k:ℝ)
    let hM : 0 < M := div_pos (by positivity) (Nat.cast_pos.mpr hk)
    let ν := semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero x.val hM) hτ
    dysonMotionMeasure t x {y | ¬∀ i : Fin (m+1),
      finiteClassicalLocation ν (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤ (y i.rev:EReal) ∧
      (y i.rev:EReal) ≤ finiteClassicalLocation ν (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)} ≤
      ENNReal.ofReal (2*((m+1:ℕ):ℝ)*Real.exp (θ^2*V-θ*((padding:ℝ)+1/2-E))) := by
  intro M hM ν
  let μ := M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ)
  have hμ : μ ≠ 0 := smul_dysonEmpiricalLaw_ne_zero x.val hM
  let R := empiricalSourceRadius x.val
  have hBound : ∀ᵐ z ∂μ,|z| ≤ R :=
    ae_smul_dysonEmpiricalLaw_mem_of_all x.val M
      (measurableSet_le continuous_abs.measurable measurable_const) (abs_le_empiricalSourceRadius x.val)
  have hInterval : ∀ᵐ z ∂μ,z ∈ Icc (-R) R := hBound.mono fun _ hz => abs_le.mp hz
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hBound
  letI : NullSingletonClass ν := noAtoms_semicircleFreeConvolutionMeasure μ hμ hτ
  have hSupport := semicircleFreeConvolutionMeasure_sharpSupport μ hμ hτ hInterval
  have hMass : ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) := by
    change (semicircleFreeConvolutionMeasure μ hμ hτ).real univ=M
    rw [measureReal_def,semicircleFreeConvolutionMeasure_univ μ hμ hτ hBound]
    exact real_mass_smul_dysonEmpiricalLaw x.val hM.le
  exact closedDyson_finiteClassicalLocation_band_tail_of_count_control_parameter (by omega) hk ht x ν
    hMass hSupport (continuous_measureReal_Ici_of_noAtoms ν) padding hθ hδ hMean hVar

end
end AggarwalHuang
