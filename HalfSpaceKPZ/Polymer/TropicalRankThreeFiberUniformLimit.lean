module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeFiberScaling

/-! # Uniform lattice fibers converge to normalized Lebesgue fibers -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The scaled lattice cardinalities converge to the rank-three
Vandermonde volume divided by two. -/
theorem tendsto_rankThreeFiber_scaledCard
    {h s : ℕ → ℝ} {a b c : ℕ → ℤ} {A B C : ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (a n)) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (b n)) atTop (𝓝 B))
    (hC : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (c n)) atTop (𝓝 C))
    (hBA : B < A) (hCB : C < B) :
    Tendsto (fun n ↦ (h n)^3 * ((RankThreeIntegralArray.fiber (a n) (b n) (c n)).card:ℝ)) atTop
      (𝓝 ((A-B)*(B-C)*(A-C)/2)) := by
  let a' n := rankThreeAffineCoordinate (h n) (s n) (a n)
  let b' n := rankThreeAffineCoordinate (h n) (s n) (b n)
  let c' n := rankThreeAffineCoordinate (h n) (s n) (c n)
  have h₁ : Tendsto (fun n ↦ a' n-b' n+h n) atTop (𝓝 (A-B)) := by
    simpa only [add_zero] using (hA.sub hB).add hzero
  have h₂ : Tendsto (fun n ↦ b' n-c' n+h n) atTop (𝓝 (B-C)) := by
    simpa only [add_zero] using (hB.sub hC).add hzero
  have h₃ : Tendsto (fun n ↦ a' n-c' n+2*h n) atTop (𝓝 (A-C)) := by
    simpa only [mul_zero,add_zero] using (hA.sub hC).add (hzero.const_mul 2)
  apply ((h₁.mul h₂).mul h₃).div_const 2 |>.congr'
  filter_upwards [hB.eventually_lt hA hBA,hC.eventually_lt hB hCB] with n hba hcb
  have hOrd (p q : ℤ) (hpq : rankThreeAffineCoordinate (h n) (s n) p <
      rankThreeAffineCoordinate (h n) (s n) q) : p ≤ q := by
    unfold rankThreeAffineCoordinate at hpq
    have hpq' := (mul_lt_mul_iff_right₀ (hpos n)).mp ((add_lt_add_iff_left _).mp hpq)
    exact Int.cast_le.mp hpq'.le
  have hCard := RankThreeIntegralArray.twice_card_fiber (a n) (b n) (c n)
    (hOrd _ _ hba) (hOrd _ _ hcb)
  change (a' n-b' n+h n)*(b' n-c' n+h n)*(a' n-c' n+2*h n)/2 = _
  unfold a' b' c' rankThreeAffineCoordinate
  linear_combination (h n)^3/2*hCard.symm

/-- The uniform measure on the scaled discrete hidden arrays converges
against every bounded continuous test to Lebesgue measure normalized on
the continuum hidden interlacing fiber. -/
theorem tendsto_rankThreeFiber_uniformMean
    {h s : ℕ → ℝ} {a b c : ℕ → ℤ} {A B C : ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (a n)) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (b n)) atTop (𝓝 B))
    (hC : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (c n)) atTop (𝓝 C))
    (hBA : B < A) (hCB : C < B)
    {f : RankThreeHidden → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hfBound : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun n ↦
      (∑ q ∈ RankThreeIntegralArray.fiber (a n) (b n) (c n), f (rankThreeAffineHidden (h n) (s n) q)) /
        ((RankThreeIntegralArray.fiber (a n) (b n) (c n)).card:ℝ)) atTop
      (𝓝 ((∫ z in rankThreeHiddenFiber A B C, f z) / volume.real (rankThreeHiddenFiber A B C))) := by
  have hCard := tendsto_rankThreeFiber_scaledCard hpos hzero hA hB hC hBA hCB
  have hMass : Tendsto (fun n ↦ (h n)^3 * ((RankThreeIntegralArray.fiber (a n) (b n) (c n)).card:ℝ)) atTop
      (𝓝 (volume.real (rankThreeHiddenFiber A B C))) := by
    have hConst := tendsto_rankThreeFiber_sum_mul_mesh_cube hpos hzero hA hB hC
      (f := fun _ ↦ (1:ℝ)) continuous_const (M := 1) zero_le_one (fun _ ↦ by simp)
    simpa [setIntegral_const,smul_eq_mul] using hConst
  have hVolume := tendsto_nhds_unique hMass hCard
  have hVol : 0 < volume.real (rankThreeHiddenFiber A B C) := by
    rw [hVolume]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hBA) (sub_pos.mpr hCB))
      (sub_pos.mpr (hCB.trans hBA))) (by norm_num)
  have hSum := tendsto_rankThreeFiber_sum_mul_mesh_cube hpos hzero hA hB hC hf hM hfBound
  apply (hSum.div hMass hVol.ne').congr'
  apply Eventually.of_forall
  intro n
  exact mul_div_mul_left _ _ (pow_pos (hpos n) _).ne'

end HalfSpaceKPZ.Polymer
