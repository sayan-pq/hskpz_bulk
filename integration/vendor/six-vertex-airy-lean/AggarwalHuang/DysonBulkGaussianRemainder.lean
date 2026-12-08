import AggarwalHuang.CircleBulkGaussianSeparated
import AggarwalHuang.DysonVerticalCircleGaussianRemainder

/-!
# Actual bulk Gaussian graph remainders
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem norm_smallSupport_dysonCircular_verticalGaussianRemainder_le_of_gaussianPole
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ r α : ℝ} (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ))
    (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α)
    (hJI : Integrable (circleVerticalGaussianPole (criticalCount m) v₁ u₁ r α)
      (((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)).prod volume)) :
    let hrP : 0<r := by linarith only [hr]
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    ‖(dysonCircularEnclosingContour hrP).integral
      (dysonVerticalGaussianKernelRemainder (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x)‖≤
        ∫ p : ℝ×ℝ, circleVerticalGaussianPole (criticalCount m) v₁ u₁ r α p ∂μ.prod volume := by
  intro hrP μ
  let F := dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x
  have hNonzero : ∀ᵐ p : ℝ×ℝ ∂μ.prod volume, p.2≠0 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (0:ℝ)).compl.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_iff.mpr (by simp))
  have hBound : ∀ᵐ p : ℝ×ℝ ∂μ.prod volume,
      ‖F p‖≤circleVerticalGaussianPole (criticalCount m) v₁ u₁ r α p :=
    hNonzero.mono fun p hp =>
      norm_dysonVerticalCirclePhaseIntegrand_le hx hv₁ hv₂ hMass₁ hMass₂
        hrP.le (by linarith only [hrHi]) hu₂ hv₂Eq p hp
  have hFI : Integrable F (μ.prod volume) := hJI.mono'
    (measurable_dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x).aestronglyMeasurable hBound
  have hX : ∀ i, |x i|<r := fun i => (hx i).trans_lt (by linarith only [hr])
  rw [dysonCircular_integral_verticalGaussianRemainder_eq_product x u₁ v₁ u₂ v₂ hrP hX hFI]
  exact norm_integral_le_of_norm_le hJI hBound

theorem norm_smallSupport_dysonCircular_verticalGaussianRemainder_bulk_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ r α h : ℝ} (hh : 0<h) (hv₁ : h≤v₁) (hv₂ : h≤v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hα : α∈Ioo 0 Real.pi)
    (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α) (hc : |u₁-u₂|≤h^2/32) :
    let hrP : 0<r := by linarith only [hr]
    ‖(dysonCircularEnclosingContour hrP).integral
      (dysonVerticalGaussianKernelRemainder (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x)‖≤
        bulkCircleGaussianConstant h*Real.sqrt (criticalCount m) := by
  intro hrP
  have hNOne : 1≤criticalCount m := by unfold criticalCount; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨hJI,hJB⟩ := integrable_circleVerticalGaussianPole_bulk_and_integral_le hNOne hh hv₁ hr hrHi hα
    (by simpa only [hv₂Eq] using hv₂) (by simpa only [hu₂] using hc)
  exact (norm_smallSupport_dysonCircular_verticalGaussianRemainder_le_of_gaussianPole hx
    (hh.trans_le hv₁) (hh.trans_le hv₂) hMass₁ hMass₂ hr hrHi hu₂ hv₂Eq hJI).trans hJB

theorem norm_smallSupport_dysonCircular_verticalGaussianRemainder_bulk_separated_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ r α h g : ℝ} (hN : 2≤criticalCount m) (hh : 0<h) (hv₁ : h≤v₁) (hv₂ : h≤v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hα : α∈Ioo 0 Real.pi)
    (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α) (hc : |u₁-u₂|≤h^2/32)
    (hg : 0<g) (hGap : g≤|u₁-u₂|) :
    let hrP : 0<r := by linarith only [hr]
    ‖(dysonCircularEnclosingContour hrP).integral
      (dysonVerticalGaussianKernelRemainder (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x)‖≤
        bulkCircleSeparatedConstant h/g := by
  intro hrP
  have hNOne : 1≤criticalCount m := by linarith only [hN]
  obtain ⟨hJI,_⟩ := integrable_circleVerticalGaussianPole_bulk_and_integral_le hNOne hh hv₁ hr hrHi hα
    (by simpa only [hv₂Eq] using hv₂) (by simpa only [hu₂] using hc)
  apply (norm_smallSupport_dysonCircular_verticalGaussianRemainder_le_of_gaussianPole hx
    (hh.trans_le hv₁) (hh.trans_le hv₂) hMass₁ hMass₂ hr hrHi hu₂ hv₂Eq hJI).trans
  exact integral_circleVerticalGaussianPole_bulk_separated_le hN hh hv₁ hr hrHi hα
    (by simpa only [hv₂Eq] using hv₂) (by simpa only [hu₂] using hc) hg (by simpa only [hu₂] using hGap)

end
end AggarwalHuang
