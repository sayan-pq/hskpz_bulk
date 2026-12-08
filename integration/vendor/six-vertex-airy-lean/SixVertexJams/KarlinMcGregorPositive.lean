import SixVertexJams.KarlinMcGregorBoundarySemigroup

/-!
# Strict positivity of the normalized heat kernel through collisions
-/

namespace SixVertexJams.Dyson

open Matrix Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

noncomputable section

attribute [local irreducible] normalizedHeatKernel perturbEndpoint

/-- The normalized kernel is strictly positive on the closed Weyl chamber,
including endpoints with any multiplicities. -/
theorem normalizedHeatKernel_pos_of_monotone {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) :
    0 < normalizedHeatKernel t x y := by
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hST : s + s = t := by unfold s; ring
  let J (z : Fin n → ℝ) := normalizedHeatKernel s x z * normalizedHeatKernel s z y *
    (Matrix.vandermonde z).det ^ 2
  let μ := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  have hA : Continuous (normalizedHeatKernel s x) :=
    (continuous_normalizedHeatKernel_endpoints hs).comp (continuous_const.prodMk continuous_id)
  have hB : Continuous (fun z : Fin n → ℝ => normalizedHeatKernel s z y) :=
    (continuous_normalizedHeatKernel_endpoints hs).comp (continuous_id.prodMk continuous_const)
  have hJ : Continuous J := (hA.mul hB).mul (continuous_vandermonde_det.pow _)
  have hA₀ : 0 < normalizedHeatKernel s x (fun _ => 0) := normalizedHeatKernel_zero_right_pos hs x
  have hB₀ : 0 < normalizedHeatKernel s (fun _ => 0) y := by
    rw [normalizedHeatKernel_swap]
    exact normalizedHeatKernel_zero_right_pos hs y
  let U := {z | 0 < J z} ∩ strictChamber n
  have hU : IsOpen U := (isOpen_lt continuous_const hJ).inter (isOpen_strictChamber n)
  have hUne : U.Nonempty := by
    let z := perturbEndpoint (fun _ : Fin n => (0 : ℝ))
    have hz := tendsto_perturbEndpoint (fun _ : Fin n => (0 : ℝ))
    have h1 : ∀ᶠ k in atTop, 0 < normalizedHeatKernel s x (z k) :=
      (tendsto_normalizedHeatKernel_endpoints hs (tendsto_const_nhds (x := x)) hz) (Ioi_mem_nhds hA₀)
    have h2 : ∀ᶠ k in atTop, 0 < normalizedHeatKernel s (z k) y :=
      (tendsto_normalizedHeatKernel_endpoints hs hz (tendsto_const_nhds (x := y))) (Ioi_mem_nhds hB₀)
    obtain ⟨k, h1', h2'⟩ := (h1.and h2).exists
    have hZ : StrictMono (z k) := strictMono_perturbEndpoint (fun _ _ _ => le_rfl) k
    have hDet := Matrix.det_vandermonde_ne_zero_iff.mpr hZ.injective
    exact ⟨z k, mul_pos (mul_pos h1' h2') (sq_pos_of_ne_zero hDet), hZ⟩
  have hPos : 0 < ∫⁻ z, ENNReal.ofReal (J z) ∂μ := by
    apply (lintegral_pos_iff_support hJ.measurable.ennreal_ofReal).mpr
    have hSub : U ⊆ Function.support (fun z => ENNReal.ofReal (J z)) := by
      intro z hz
      exact (ENNReal.ofReal_pos.mpr hz.1).ne'
    refine (hU.measure_pos volume hUne).trans_le ?_
    have hM : μ U = volume U := by
      rw [Measure.restrict_apply hU.measurableSet, Set.inter_eq_left.mpr Set.inter_subset_right]
    rw [← hM]
    exact measure_mono hSub
  let R := max ‖x‖ ‖y‖
  obtain ⟨D, hD, hBound⟩ := kernelProduct_integrable_bound (n := n) hs hs R
  have hD' : Integrable D μ := hD.restrict
  have hI : Integrable J μ := hD'.mono' hJ.measurable.aestronglyMeasurable
    (ae_of_all _ (hBound x y (le_max_left _ _) (le_max_right _ _)))
  have hG : ∀ᵐ z ∂μ, 0 ≤ J z := by
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet] with z hz
    have hZ : Monotone z := (show StrictMono z from hz).monotone
    exact mul_nonneg (mul_nonneg (normalizedHeatKernel_nonneg hs x z hx hZ)
      (normalizedHeatKernel_nonneg hs z y hZ hy)) (sq_nonneg _)
  have h : (∫ z, J z ∂μ) = normalizedHeatKernel (s + s) x y :=
    normalizedHeatKernel_semigroup hs hs hx hy
  rw [← ofReal_integral_eq_lintegral_ofReal hI hG, h, hST] at hPos
  exact ENNReal.ofReal_pos.mp hPos

end

end SixVertexJams.Dyson
