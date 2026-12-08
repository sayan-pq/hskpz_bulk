import SixVertexJams.ProbeLocalLimit
import SixVertexJams.ScalarBridge

/-!
# Gaussian limit of the scalar bridge likelihood ratio
-/

namespace SixVertexJams.Probe

open Set Filter
open scoped Topology BigOperators

noncomputable section

/-- The exact density of a bridge prefix as a sum over its intermediate displacement. -/
theorem scalarBridgeProbability_prefix_eq_density (W : Weights) (lam : ℝ) (l m d : ℕ)
    (A : Set (Fin l → ℕ)) :
    scalarBridgeProbability W lam (l + m) d {x | (fun i => x (Fin.castAdd m i)) ∈ A} =
      ∑ e : Fin (d + 1), endpointEventMass W lam l e.val A *
        (endpointMass W lam m (d - e.val) / endpointMass W lam (l + m) d) := by
  rw [scalarBridgeProbability, endpointEventMass_prefix_eq_convolution, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_div_assoc]

/-- The scalar-bridge likelihood ratio converges to the corresponding Gaussian ratio when
both the centered endpoint and the centered remaining displacement converge after scaling. -/
theorem tendsto_endpointMass_ratio (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n m d e : ℕ → ℕ) {a b r : ℝ} (hr : 0 < r)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hR : Tendsto (fun j => (m j : ℝ) / (n j : ℝ)) atTop (𝓝 r))
    (ha : Tendsto (fun j => standardizedEndpoint W (lam j) (n j) (d j)) atTop (𝓝 a))
    (hb : Tendsto (fun j => standardizedEndpoint W (lam j) (m j) (e j)) atTop (𝓝 b)) :
    Tendsto (fun j => endpointMass W (lam j) (m j) (e j) / endpointMass W (lam j) (n j) (d j)) atTop
      (𝓝 ((gaussianDensity 1 b / gaussianDensity 1 a) / Real.sqrt r)) := by
  have hGa : 0 < gaussianDensity 1 a := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hA := tendsto_standardizedEndpointMass W hK hPos lam n d hLam hn ha
  have hB := tendsto_standardizedEndpointMass W hK hPos lam m e hLam hm hb
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hR
  have h := (hB.div hA hGa.ne').div hS (Real.sqrt_pos.mpr hr).ne'
  refine h.congr' ?_
  filter_upwards [hLam, hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with j hj hjn hjm
  let ν := rowVariance ((W.c / W.b) ^ 2) (lam j)
  have hν : 0 < ν := rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) (hPos hj)
  have hNv : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hN : 0 < Real.sqrt (n j : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hjn)
  have hM : 0 < Real.sqrt (m j : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hjm)
  have hD : 0 < endpointMass W (lam j) (n j) (d j) := endpointMass_pos W (hPos hj) hjn _
  change (standardizedEndpointMass W (lam j) (m j) (e j) /
    standardizedEndpointMass W (lam j) (n j) (d j)) / Real.sqrt ((m j : ℝ) / (n j : ℝ)) = _
  rw [Real.sqrt_div (Nat.cast_nonneg (m j)), standardizedEndpointMass, standardizedEndpointMass]
  change (Real.sqrt ν * (Real.sqrt (m j : ℝ) * endpointMass W (lam j) (m j) (e j)) /
    (Real.sqrt ν * (Real.sqrt (n j : ℝ) * endpointMass W (lam j) (n j) (d j)))) /
      (Real.sqrt (m j : ℝ) / Real.sqrt (n j : ℝ)) = _
  field_simp [hNv.ne', hN.ne', hM.ne', hD.ne']

end

end SixVertexJams.Probe
