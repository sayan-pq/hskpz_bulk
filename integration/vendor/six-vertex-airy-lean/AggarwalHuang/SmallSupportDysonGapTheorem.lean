import AggarwalHuang.SmallSupportDysonNormalizedBrackets
import AggarwalHuang.DeformedDysonCountVarianceScaling

/-!
# The fixed-time small-support Dyson gap input used downstream

The normalized count estimates are transported to the paper's time
n^(1/3) and spatial scale n^(2/3). The already proved rank-to-gap and
closed-source reductions give the fixed-time small-support gap input used downstream.

The simultaneous time interval `[1/B,B]`, translation-invariant starting-width
condition, explicit `25 * sqrt(t)` coefficient, and all-dimension form of the
paper's Lemma 4.24 remain separate from the fixed-time predicate proved here.

-/

namespace AggarwalHuang

open Set MeasureTheory Filter
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

set_option maxHeartbeats 2000000

theorem hasSmallSupportDysonGapBounds : HasSmallSupportDysonGapBounds := by
  obtain ⟨R,hR,hNormalized⟩ := exists_smallSupport_dysonNormalized_countBrackets
  obtain ⟨K,hK⟩ := eventually_atTop.mp hNormalized
  apply hasSmallSupportDysonGapBounds_of_count_brackets
  refine ⟨1/100,by norm_num,R,hR,1,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (max (K+1) 2)] with n hn
  cases n with
  | zero => omega
  | succ m =>
    have hmK : K ≤ m := by omega
    have hmTwo : 2 ≤ m+1 := by omega
    intro x hx
    let N := criticalCount m
    let S := onScaleTime (m+1)
    let c := S^2
    let τ := N⁻¹
    have hN : 0<N := criticalCount_pos m
    have hS : 0<S := onScaleTime_pos (by omega)
    have hc : 0<c := sq_pos_of_pos hS
    have ht : 0<τ := inv_pos.mpr hN
    let z : strictChamber (m+1) := ⟨fun i => x.val i/c,
      fun _ _ hi => (div_lt_div_iff_of_pos_right hc).2 (x.property hi)⟩
    have hz : ∀ i,|z.val i|≤(1/100:ℝ) := by
      intro i
      change |x.val i/c| ≤ 1/100
      rw [abs_div,abs_of_pos hc]
      apply (div_le_iff₀ hc).2
      exact hx i
    obtain ⟨γ,hGap,hBracket⟩ := hK m hmK z hz
    let Γ (i : Fin (m+1)) := c*γ i
    have hCube : S^3=N := by
      unfold S onScaleTime
      rw [←Real.rpow_mul_natCast (show 0≤((m+1:ℕ):ℝ) by positivity)]
      norm_num [N,criticalCount]
    have hTime : c^2*τ=S := by
      dsimp only [c,τ]
      field_simp [hN.ne']
      exact hCube
    have hStart : (fun i => c*z.val i)=x.val := by
      funext i
      change c*(x.val i/c)=x.val i
      field_simp
    have hMeanScale (q : ℝ) : deformedDysonCountMean S x.val (c*q)=deformedDysonCountMean τ z.val q := by
      have h := deformedDysonCountMean_scale (by omega : 1 ≤ m+1) hc ht z q
      rw [hTime,hStart] at h
      exact h
    have hVarScale (q : ℝ) : deformedDysonCountVariance S x.val (c*q)=deformedDysonCountVariance τ z.val q := by
      have h := deformedDysonCountVariance_scale hmTwo hc ht z q
      rw [hTime,hStart] at h
      exact h
    refine ⟨Γ,?_,?_⟩
    · intro i j hij hj
      change c*γ i-c*γ j ≤ R*(onScaleRankHeight j-onScaleRankHeight i)
      rw [←mul_sub]
      exact hGap i j hij hj
    · intro i hi
      let ℓ := Real.log N
      let εp := ℓ^17*onScaleInverseRank i
      let εn := εp/c
      have hPlus : c*(γ i+εn)=Γ i+εp := by unfold Γ εn; field_simp
      have hMinus : c*(γ i-εn)=Γ i-εp := by unfold Γ εn; field_simp
      have hMPlus : deformedDysonCountMean S x.val (Γ i+εp)=deformedDysonCountMean τ z.val (γ i+εn) := by
        rw [←hPlus]
        exact hMeanScale _
      have hMMinus : deformedDysonCountMean S x.val (Γ i-εp)=deformedDysonCountMean τ z.val (γ i-εn) := by
        rw [←hMinus]
        exact hMeanScale _
      have hVPlus : deformedDysonCountVariance S x.val (Γ i+εp)=deformedDysonCountVariance τ z.val (γ i+εn) := by
        rw [←hPlus]
        exact hVarScale _
      have hVMinus : deformedDysonCountVariance S x.val (Γ i-εp)=deformedDysonCountVariance τ z.val (γ i-εn) := by
        rw [←hMinus]
        exact hVarScale _
      have hB := hBracket i hi
      change (deformedDysonCountMean τ z.val (γ i+εn)+deformedDysonCountVariance τ z.val (γ i+εn)+ℓ^2≤
          (i.val:ℝ)+1 ∨ deformedDysonCountMean τ z.val (γ i+εn) ≤ Real.exp (-ℓ^2)) ∧
        (i.val:ℝ)+deformedDysonCountVariance τ z.val (γ i-εn)+ℓ^2 ≤ deformedDysonCountMean τ z.val (γ i-εn) at hB
      simp only [Nat.cast_add,Nat.cast_one,one_mul]
      change (deformedDysonCountMean S x.val (Γ i+εp)+deformedDysonCountVariance S x.val (Γ i+εp)+ℓ^2≤
          (i.val:ℝ)+1 ∨ deformedDysonCountMean S x.val (Γ i+εp) ≤ Real.exp (-ℓ^2)) ∧
        (i.val:ℝ)+deformedDysonCountVariance S x.val (Γ i-εp)+ℓ^2 ≤ deformedDysonCountMean S x.val (Γ i-εp)
      rw [hMPlus,hMMinus,hVPlus,hVMinus]
      exact hB

end
end AggarwalHuang
