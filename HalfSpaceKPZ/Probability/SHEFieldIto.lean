module

public import HalfSpaceKPZ.Probability.OrderedFieldIto
public import HalfSpaceKPZ.Probability.SHEMildIntegrand
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # The random-field mild equation for delta-to-delta SHE kernels -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

variable {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}

private theorem ae_orderedLastSlice_kernelChainTest
    (H : ∀ T, GaussianKernelBound p T) (hab : a.2 < b.2) (n : ℕ) :
    ∀ᵐ w ∂(volume : Measure SpaceTime),
      orderedLastSlice (kernelChainTest (H (b.2-a.2)) hab (n+1)) w =
        if hw : w.2 ∈ Ioo a.2 b.2 then
          p (b.2-w.2) w.1 b.1 • kernelChainTest (H (w.2-a.2)) hw.1 n else 0 := by
  filter_upwards [ae_coeFn_orderedLastSlice (kernelChainTest (H (b.2-a.2)) hab (n+1))
    (coeFn_kernelChainTest (H (b.2-a.2)) hab (n+1))] with w hw
  by_cases hw' : w.2 ∈ Ioo a.2 b.2
  · rw [dite_eq_left hw']
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hw,coeFn_kernelChainTest (H (w.2-a.2)) hw'.1 n,
      Lp.coeFn_smul (p (b.2-w.2) w.1 b.1) (kernelChainTest (H (w.2-a.2)) hw'.1 n).val]
      with z h₁ h₂ h₃
    change (orderedLastSlice (kernelChainTest (H (b.2-a.2)) hab (n+1)) w).val z =
      (p (b.2-w.2) w.1 b.1 • (kernelChainTest (H (w.2-a.2)) hw'.1 n).val) z
    rw [h₁,h₃,Pi.smul_apply,smul_eq_mul,h₂,kernelChain_snoc,ite_eq_left hw',mul_comm]
  · rw [dite_eq_right hw']
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hw,Lp.coeFn_zero ℝ 2 (volume : Measure (Fin n → SpaceTime))] with z h₁ h₀
    change (orderedLastSlice (kernelChainTest (H (b.2-a.2)) hab (n+1)) w).val z = (0 : Lp ℝ 2 _) z
    rw [h₁,h₀,kernelChain_snoc,ite_eq_right hw',Pi.zero_apply]

private theorem summable_norm_sheConvolutionChaosTests
    (h : GaussianKernelBound p (b.2-a.2)) (hab : a.2 < b.2) :
    Summable (fun n ↦ ‖orderedFieldTerm n (sheConvolutionChaosTests h hab n)‖) := by
  simpa only [LinearIsometry.norm_map, sheChaosTerm, sheConvolutionChaosTests] using
    (summable_nat_add_iff 1).mpr (summable_norm_sheChaosTerm h hab)

/-- The abstract adapted coefficients of the stochastic convolution give
the actual random-field mild integrand on the product of Lebesgue and noise
spaces. The section equality is in the noise Hilbert space. -/
theorem ae_adaptedChaosField_sheConvolutionChaosTests
    (H : ∀ T, GaussianKernelBound p T) (hab : a.2 < b.2)
    {Z : DirectedEndpoints × (NoiseTests → ℝ) → ℝ} (hZ : Measurable Z)
    (hEq : ∀ e : DirectedEndpoints, (fun ω ↦ Z (e,ω)) =ᵐ[whiteNoiseLaw]
      ⇑(sheChaosKernel (H (e.val.2.2-e.val.1.2)) e.property)) :
    ⇑(adaptedChaosField (sheConvolutionChaosTests (H (b.2-a.2)) hab)) =ᵐ[volume]
      l2Section whiteNoiseLaw (sheMildIntegrand p Z a b) := by
  let F := sheConvolutionChaosTests (H (b.2-a.2)) hab
  let G (n : ℕ) := orderedFieldTerm n (F n)
  have hS := summable_norm_sheConvolutionChaosTests (H (b.2-a.2)) hab
  have hTS := Lp.coeFn_tsum ((tsum_eNorm_ne_top_iff_summable_norm).mpr hS)
  have hM := measurable_sheMildIntegrand (H (b.2-a.2)).measurable hZ a b
  have hI : MemLp (sheMildIntegrand p Z a b) 2 ((volume : Measure SpaceTime).prod whiteNoiseLaw) :=
    (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr (integrable_sq_sheMildIntegrand H hab hZ hEq)
  rw [adaptedChaosField_apply]
  filter_upwards [hTS, ae_all_iff.mpr (fun n ↦ coeFn_orderedFieldTerm (F n)),
    ae_all_iff.mpr (ae_orderedLastSlice_kernelChainTest H hab),ae_memLp_sections hM hI]
    with w hts hG hSlice hi
  change (∑' n, G n) w = _
  rw [hts]
  change (∑' n, G n w) = _
  by_cases hw : w.2 ∈ Ioo a.2 b.2
  · have he (n : ℕ) : G n w =
        p (b.2-w.2) w.1 b.1 • orderedWienerIntegral n (kernelChainTest (H (w.2-a.2)) hw.1 n) := by
      rw [hG n]
      change orderedWienerIntegral n (orderedLastSlice (kernelChainTest (H (b.2-a.2)) hab (n+1)) w) = _
      rw [hSlice n,dite_eq_left hw,map_smul]
    simp_rw [he]
    rw [tsum_const_smul'']
    change p (b.2-w.2) w.1 b.1 • (∑' n, sheChaosTerm (H (w.2-a.2)) hw.1 n) = _
    rw [← sheChaosKernel_eq_tsum]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (p (b.2-w.2) w.1 b.1) (sheChaosKernel (H (w.2-a.2)) hw.1),
      hEq ⟨(a,w),hw.1⟩,coeFn_l2Section hi] with ω hs hω hL
    rw [hs,Pi.smul_apply,smul_eq_mul,← hω,hL,sheMildIntegrand,dite_eq_left hw.1,ite_eq_left hw.2]
  · have he (n : ℕ) : G n w = 0 := by
      rw [hG n]
      change orderedWienerIntegral n (orderedLastSlice (kernelChainTest (H (b.2-a.2)) hab (n+1)) w) = _
      rw [hSlice n,dite_eq_right hw,map_zero]
    simp only [he,tsum_zero]
    apply Lp.ext
    filter_upwards [coeFn_l2Section hi,Lp.coeFn_zero ℝ 2 whiteNoiseLaw] with ω hL h₀
    rw [hL,h₀,Pi.zero_apply]
    by_cases htime : a.2 < w.2
    · rw [sheMildIntegrand,dite_eq_left htime,ite_eq_right (fun h ↦ hw ⟨htime,h⟩)]
    · rw [sheMildIntegrand,dite_eq_right htime]

/-- The delta-to-delta chaos kernel satisfies the mild random-field SHE.
The field integrated on the right agrees with the jointly measurable
pointwise integrand, as sections in the noise Hilbert space. -/
theorem sheChaosKernel_mild_fieldIto
    (H : ∀ T, GaussianKernelBound p T) (hab : a.2 < b.2)
    {Z : DirectedEndpoints × (NoiseTests → ℝ) → ℝ} (hZ : Measurable Z)
    (hEq : ∀ e : DirectedEndpoints, (fun ω ↦ Z (e,ω)) =ᵐ[whiteNoiseLaw]
      ⇑(sheChaosKernel (H (e.val.2.2-e.val.1.2)) e.property)) :
    ∃ F : AdaptedNoiseField,
      ⇑F.val =ᵐ[volume] l2Section whiteNoiseLaw (sheMildIntegrand p Z a b) ∧
      sheChaosKernel (H (b.2-a.2)) hab =
        whiteNoiseConst (p (b.2-a.2) a.1 b.1) + orderedFieldItoIntegral F := by
  let F := sheConvolutionChaosTests (H (b.2-a.2)) hab
  refine ⟨adaptedChaosField.equivRange F,ae_adaptedChaosField_sheConvolutionChaosTests H hab hZ hEq,?_⟩
  rw [orderedFieldItoIntegral_adaptedChaosField]
  exact sheChaosKernel_mild_orderedChaos (H _) hab

end HalfSpaceKPZ
