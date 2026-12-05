module

public import HalfSpaceKPZ.Polymer.BrownianKarlinMcGregor
public import HalfSpaceKPZ.Probability.BrownianCompactTube

/-! # Positive avoidance probability for strictly ordered endpoints -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Independent bridges with strictly ordered endpoints can all remain in
a common small tube about their ordered affine interpolations. -/
theorem brownianBridgeChamberSurvivalProbability_pos {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < brownianBridgeChamberSurvivalProbability T x y := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let A := brownianBridgeChamberSurvival T x y
  let δ (k : ℕ) : ℝ := 1/(k+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hUniform : ∀ᶠ k in atTop, ∀ a : {ij : Fin n × Fin n // ij.1 < ij.2},
      δ k < min (x a.val.2-x a.val.1) (y a.val.2-y a.val.1) := by
    apply eventually_all.mpr
    intro a
    exact hδ.eventually (Iio_mem_nhds (lt_min (sub_pos.mpr (hx a.property)) (sub_pos.mpr (hy a.property))))
  obtain ⟨k,hk⟩ := hUniform.exists
  let ε := δ k/2
  have hε : 0 < ε := by dsimp [ε,δ]; positivity
  let U : Set C(ℝ≥0,ℝ) := {p | ∀ t ≤ T, |brownianBridgePath T 0 0 p t| < ε}
  have hU : 0 < brownianPathLaw U := brownianBridge_compact_zero_tube_pos hT hε
  have hProd : 0 < μ (univ.pi fun _ : Fin n ↦ U) := by
    rw [show μ (univ.pi fun _ : Fin n ↦ U) = ∏ _ : Fin n,brownianPathLaw U from Measure.pi_pi (fun _ : Fin n ↦ brownianPathLaw) (fun _ ↦ U)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hU.ne')
  have hSub : (univ.pi fun _ : Fin n ↦ U) ⊆ A := by
    intro p hp t ht i j hij
    have hi := (mem_univ_pi.mp hp i) t ht
    have hj := (mem_univ_pi.mp hp j) t ht
    have hg := hk ⟨(i,j),hij⟩
    have hX : 2*ε < x j-x i := by
      dsimp only [ε]
      linarith only [hg.trans_le (min_le_left _ _)]
    have hY : 2*ε < y j-y i := by
      dsimp only [ε]
      linarith only [hg.trans_le (min_le_right _ _)]
    let r : ℝ := (t:ℝ)/(T:ℝ)
    have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
    have hr₀ : 0 ≤ r := div_nonneg (NNReal.coe_nonneg t) hT'.le
    have hr₁ : r ≤ 1 := (div_le_one hT').mpr (by exact_mod_cast ht)
    have hGap : 2*ε ≤ (1-r)*(x j-x i)+r*(y j-y i) := by
      have h := add_le_add (mul_le_mul_of_nonneg_left hX.le (sub_nonneg.mpr hr₁))
        (mul_le_mul_of_nonneg_left hY.le hr₀)
      nlinarith only [h]
    have hb (l : Fin n) : brownianBridgePath T (x l) (y l) (p l) t =
        brownianBridgePath T 0 0 (p l) t + (1-r)*x l+r*y l := by
      simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge,sub_self,mul_zero,add_zero,r]
      ring
    change brownianBridgePath T (x i) (y i) (p i) t < brownianBridgePath T (x j) (y j) (p j) t
    rw [hb i,hb j]
    linarith only [hGap,(abs_lt.mp hi).2,(abs_lt.mp hj).1]
  exact ENNReal.toReal_pos (ne_of_gt (hProd.trans_le (measure_mono hSub))) (measure_ne_top μ A)

/-- Positive killed heat transition between strictly ordered endpoints. -/
theorem brownianDeterminantTransition_pos {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < brownianDeterminantTransition T x y := by
  have hb := brownianBridgeChamberSurvivalProbability_pos hT x y hx hy
  rw [brownianBridgeChamberSurvivalProbability_eq_det_div x y hx hy hT] at hb
  have hp : 0 < independentHeatDensity T x y := Finset.prod_pos fun _ _ ↦ heatKernel_pos hT.ne' _
  exact (div_pos_iff_of_pos_right hp).mp hb

end HalfSpaceKPZ.Polymer
