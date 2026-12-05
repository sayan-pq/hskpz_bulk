module

public import HalfSpaceKPZ.Polymer.OConnellYorHigherChaosL2

/-! # Actual fixed-order O'Connell--Yor Wiener coefficients converge -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem oyRescaledOrderMeanIndicator_zero_of_outside_time {m : ℕ} (N : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) (z : Fin m → ℝ × ℝ)
    (j : Fin m) (hj : (z j).2 ∉ Ioc 0 t) : oyRescaledOrderMeanIndicator N m t x y z = 0 := by
  let β := oyDiffusiveTemperature N
  let b := (oyDiffusiveRank N y t).toNat
  let k := oyDiffusiveCount N 0 x t y
  apply integral_eq_zero_of_ae
  have hS : ∀ᵐ u ∂oyJumpLaw k 0 t, u ∈ oyJumpSimplex k 0 t :=
    Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k 0 t).measurableSet) _
  filter_upwards [hS] with u hu
  by_cases hO : z ∈ orderedSimplex m
  · rw [indicator_of_mem hO]
    apply prod_eq_zero (mem_univ j)
    rw [oyRescaledPathIndicator,oyWickPathIndicator_zero_of_outside_time β b k ht hu
      (oyDiffusivePoint N (z j)) hj,mul_zero]
  · rw [indicator_of_notMem hO,Pi.zero_apply]

theorem ae_oyRescaledOrderMeanIndicator_eq_interior (N m : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : ℝ) : oyRescaledOrderMeanIndicator N m t x y =ᵐ[(volume : Measure (Fin m → ℝ × ℝ))]
      oyRescaledInteriorOrderCoefficient N m t x y := by
  have hTime : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ≠ t := by
    rw [ae_iff]
    simp only [not_ne_iff]
    rw [show {a : ℝ × ℝ | a.2 = t} = (univ : Set ℝ) ×ˢ {t} by ext a; simp]
    change ((volume : Measure ℝ).prod volume) _ = 0
    rw [Measure.prod_prod,measure_singleton,mul_zero]
  have hTimeNe : ∀ᵐ z ∂(volume : Measure (Fin m → ℝ × ℝ)), ∀ j, (z j).2 ≠ t :=
    ae_all_iff.mpr fun j ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin m ↦
      (volume : Measure (ℝ × ℝ))) j).ae hTime
  filter_upwards [hTimeNe] with z hz
  unfold oyRescaledInteriorOrderCoefficient
  split
  next _ => rfl
  next h =>
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact oyRescaledOrderMeanIndicator_zero_of_outside_time N ht x y z j
      (fun hI ↦ hj ⟨hI.1,hI.2.lt_of_ne (hz j)⟩)

/-- The actual order-`m` coefficient converges in the common ordered Wiener
space to the full-space SHE coefficient divided by the endpoint heat kernel. -/
theorem tendsto_oyActualDiffusiveOrderTest {t : ℝ} (ht : 0 < t) (x y : ℝ) (m : ℕ) :
    Tendsto (fun N : ℕ ↦ orderedWienerCoefficient m
      (oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
        (oyDiffusiveCount N 0 x t y) 0 t)) atTop
      (𝓝 ((heatKernel t.toNNReal (y-x))⁻¹ •
        kernelChainTest (a := (x,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht m)) := by
  let F (N : ℕ) := orderedWienerCoefficient m
    (oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
      (oyDiffusiveCount N 0 x t y) 0 t)
  let C := (heatKernel t.toNNReal (y-x))⁻¹
  let K := kernelChainTest (a := (x,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht m
  let G := C • K
  have hG : ⇑G.val =ᵐ[(volume : Measure (Fin m → ℝ × ℝ))] oyNormalizedSHEOrderKernel m t x y := by
    filter_upwards [Lp.coeFn_smul C K.val,
      coeFn_kernelChainTest (a := (x,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht m] with z hz hk
    change (C • K.val) z = _
    rw [hz,Pi.smul_apply,smul_eq_mul,show K.val z = _ from hk,oyNormalizedSHEOrderKernel,div_eq_mul_inv]
    exact mul_comm _ _
  have hSq : Tendsto (fun N : ℕ ↦ ‖F N-G‖^2) atTop (𝓝 0) := by
    refine (tendsto_integral_sq_sub_oyRescaledInteriorOrderCoefficient ht x y m).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    change (∫ z, (oyRescaledInteriorOrderCoefficient N m t x y z-oyNormalizedSHEOrderKernel m t x y z)^2) =
      ‖(F N).val-G.val‖^2
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    have hF : ⇑(F N).val =ᵐ[(volume : Measure (Fin m → ℝ × ℝ))]
        oyRescaledInteriorOrderCoefficient N m t x y := by
      have h := ae_orderedWienerCoefficient_oyRescaledWickPartitionL2 hN (oyDiffusiveTemperature N)
        (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) m le_rfl ht
      exact h.trans (ae_oyRescaledOrderMeanIndicator_eq_interior N m ht x y)
    filter_upwards [Lp.coeFn_sub (F N).val G.val,hF,hG] with z hz hf hg
    rw [Real.inner_apply,hz,Pi.sub_apply,hf,hg,pow_two]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hS : Tendsto (fun N : ℕ ↦ √(‖F N-G‖^2)) atTop (𝓝 (√0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hS

end HalfSpaceKPZ.Polymer
