import AggarwalHuang.DysonEdgeEmpirical
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform empirical interval counts at the Dyson edge
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

private theorem edgePower_lipschitz {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x^(3/2:ℝ)-y^(3/2:ℝ)| ≤ (3/2:ℝ)*|x-y| := by
  have hDer (z : ℝ) (_ : z ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun z : ℝ => z^(3/2:ℝ)) ((3/2:ℝ)*z^(1/2:ℝ)) z := by
    have h := Real.hasDerivAt_rpow_const (x := z) (p := (3/2:ℝ)) (Or.inr (by norm_num))
    simpa only [show (3/2:ℝ)-1 = 1/2 by norm_num] using h
  have hBound (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖(3/2:ℝ)*z^(1/2:ℝ)‖ ≤ 3/2 := by
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hz.1 _))]
    have h := Real.rpow_le_rpow hz.1 hz.2 (by norm_num : (0:ℝ) ≤ 1/2)
    rw [Real.one_rpow] at h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/2)
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hDer z hz).hasDerivWithinAt) hBound hy hx
  simpa only [Real.norm_eq_abs] using h

theorem squareRootEdgeSurvival_lipschitz (x y : ℝ) :
    |squareRootEdgeSurvival x-squareRootEdgeSurvival y| ≤
      (3/(2*dysonSquareRootCutoff))*|x-y| := by
  let C := dysonSquareRootCutoff
  let h (u : ℝ) := min 1 (max 0 u)
  have hC : 0 < C := dysonSquareRootCutoff_pos
  have hI (z : ℝ) : h z ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hClamp (a b : ℝ) : |h a-h b| ≤ |a-b| := by
    dsimp only [h]
    have hMin := abs_min_sub_min_le_max (1:ℝ) (max 0 a) 1 (max 0 b)
    have hMax := abs_max_sub_max_le_max (0:ℝ) a 0 b
    simp only [sub_self,abs_zero] at hMin hMax
    rw [max_eq_right (abs_nonneg (max 0 a-max 0 b))] at hMin
    rw [max_eq_right (abs_nonneg (a-b))] at hMax
    exact hMin.trans hMax
  change |(h (-x/C))^(3/2:ℝ)-(h (-y/C))^(3/2:ℝ)| ≤ _
  refine (edgePower_lipschitz (hI _) (hI _)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (hClamp (-x/C) (-y/C)) (by norm_num : (0:ℝ) ≤ 3/2)
  rw [← sub_div,show -x - -y = -(x-y) by ring,abs_div,abs_neg,abs_of_pos hC] at hh
  exact hh.trans_eq (by dsimp only [C]; ring)

theorem displacedProfileTail_uniform_error {m : ℕ} {v : Fin (m+1) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hv : ∀ j, |v j-squareRootEdgeQuantile m j| ≤ η) (x : ℝ) :
    |finiteProfileTailCount v x-squareRootEdgeSurvival x| ≤
      (3/(2*dysonSquareRootCutoff))*η+1/((m:ℝ)+1) := by
  have hq := displacedProfileTail_le v hv x
  have hl := abs_le.mp (squareRootEdgeSurvival_lipschitz (x+η) x)
  have hu := abs_le.mp (squareRootEdgeSurvival_lipschitz (x-η) x)
  rw [add_sub_cancel_left, abs_of_nonneg hη] at hl
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hη] at hu
  have hN : 0 ≤ 1/((m:ℝ)+1) := by positivity
  exact abs_le.mpr ⟨by linarith only [hq.1,hl.1],by linarith only [hq.2,hu.2,hN]⟩

/-- Passing from half-open to closed intervals requires a bound on
the empirical atom at the upper endpoint. It follows from the tail
approximation and continuity of the limiting survival function. -/
theorem displacedProfile_closed_interval_uniform_error {m : ℕ}
    {v : Fin (m+1) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hv : ∀ j, |v j-squareRootEdgeQuantile m j| ≤ η)
    {a b : ℝ} (hab : a ≤ b) :
    |((Finset.univ.filter fun j => v j ∈ Icc a b).card:ℝ)/((m:ℝ)+1) -
      (squareRootEdgeSurvival a-squareRootEdgeSurvival b)| ≤
      2*((3/(2*dysonSquareRootCutoff))*η+1/((m:ℝ)+1)) := by
  classical
  let N := (m:ℝ)+1
  let E := (3/(2*dysonSquareRootCutoff))*η+1/N
  let D : Finset (Fin (m+1)) := Finset.univ.filter fun j => b < v j
  let F : Finset (Fin (m+1)) := Finset.univ.filter fun j => a ≤ v j
  let I : Finset (Fin (m+1)) := Finset.univ.filter fun j => v j ∈ Icc a b
  have hEq : I = F \ D := by
    ext j
    simp only [I,F,D,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,mem_Icc,not_lt]
  have hSub : D ⊆ F := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab.trans ((Finset.mem_filter.mp hj).2).le⟩
  have hDecomp : (I.card:ℝ)/N = finiteProfileTailCount v a - (D.card:ℝ)/N := by
    rw [hEq,Finset.card_sdiff_of_subset hSub,Nat.cast_sub (Finset.card_le_card hSub),sub_div]
    rfl
  have hD : |(D.card:ℝ)/N-squareRootEdgeSurvival b| ≤ E := by
    have hEqTail : ∀ᶠ t in 𝓝[>] b, (D.card:ℝ)/N = finiteProfileTailCount v t := by
      have hEach : ∀ j : Fin (m+1), ∀ᶠ t in 𝓝[>] b, (v j ≥ t ↔ b < v j) := by
        intro j
        by_cases hj : b < v j
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj)] with t ht
          exact iff_of_true ht.le hj
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have hh : b < t := ht
          exact iff_of_false (not_le_of_gt ((le_of_not_gt hj).trans_lt hh)) hj
      filter_upwards [eventually_all.mpr hEach] with t ht
      have he : D = (Finset.univ.filter fun j : Fin (m+1) => t ≤ v j) := by
        ext j
        simp only [D, Finset.mem_filter,Finset.mem_univ,true_and]
        exact (ht j).symm
      exact congrArg (fun s : Finset (Fin (m+1)) => (s.card:ℝ)/N) he
    have hCont : Continuous squareRootEdgeSurvival := by
      unfold squareRootEdgeSurvival
      exact (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).comp
        (continuous_const.min (continuous_const.max (continuous_id.neg.div_const _)))
    have hLim : Tendsto (fun t => |(D.card:ℝ)/N-squareRootEdgeSurvival t|)
        (𝓝[>] b) (𝓝 |(D.card:ℝ)/N-squareRootEdgeSurvival b|) :=
      (continuous_const.sub hCont).abs.continuousAt.continuousWithinAt
    apply le_of_tendsto hLim
    filter_upwards [hEqTail] with t ht
    rw [ht]
    exact displacedProfileTail_uniform_error hη hv t
  have hA := displacedProfileTail_uniform_error hη hv a
  change |(I.card:ℝ)/N-(squareRootEdgeSurvival a-squareRootEdgeSurvival b)| ≤ 2*E
  rw [hDecomp,show finiteProfileTailCount v a-(D.card:ℝ)/N -
      (squareRootEdgeSurvival a-squareRootEdgeSurvival b) =
      (finiteProfileTailCount v a-squareRootEdgeSurvival a)-
      ((D.card:ℝ)/N-squareRootEdgeSurvival b) by ring]
  exact (abs_sub _ _).trans ((add_le_add hA hD).trans_eq (by dsimp only [E,N]; ring))

end

end AggarwalHuang
