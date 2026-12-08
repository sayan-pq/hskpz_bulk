import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-! # A finite contour decomposition with vanishing noncore terms -/
namespace AggarwalHuang
open Filter
open scoped Topology
noncomputable section

theorem tendsto_finite_sum_sub_core_zero {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝓕 : Filter α} (A : ι → α → ℂ) (i₀ : ι)
    (h : ∀ i,i ≠ i₀ → Tendsto (A i) 𝓕 (𝓝 0)) :
    Tendsto (fun x => (∑ i,A i x)-A i₀ x) 𝓕 (𝓝 0) := by
  have hSum := tendsto_finsetSum (Finset.univ.erase i₀) (fun i hi => h i (Finset.mem_erase.mp hi).1)
  have hEq (x : α) : (∑ i ∈ Finset.univ.erase i₀,A i x)=(∑ i,A i x)-A i₀ x :=
    Finset.sum_erase_eq_sub (Finset.mem_univ i₀)
  simpa only [hEq,Finset.sum_const_zero] using hSum

theorem eventually_norm_finite_sum_le_core_add {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝓕 : Filter α} (A : ι → α → ℂ) (i₀ : ι) {B ε : ℝ} (hε : 0 < ε)
    (h : ∀ i,i ≠ i₀ → Tendsto (A i) 𝓕 (𝓝 0)) (hCore : ∀ x,‖A i₀ x‖ ≤ B) :
    ∀ᶠ x in 𝓕,‖∑ i,A i x‖ ≤ B+ε := by
  have hLimit := tendsto_finite_sum_sub_core_zero A i₀ h
  have hNorm := (tendsto_zero_iff_norm_tendsto_zero.mp hLimit).eventually (gt_mem_nhds hε)
  filter_upwards [hNorm] with x hx
  have hTriangle := norm_add_le ((∑ i,A i x)-A i₀ x) (A i₀ x)
  rw [sub_add_cancel] at hTriangle
  linarith only [hTriangle,hCore x,hx]

end
end AggarwalHuang
