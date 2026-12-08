import AggarwalHuang.DysonSquareRootEdgeAsymptotic
import AggarwalHuang.CriticalGapGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The empirical profile at the critical Dyson edge

The quantile profile has explicit distribution function. A uniform
height error transfers to a uniform empirical interval error, as in
(4.19) and the proof of Proposition 19.3.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Interval Topology

noncomputable section

def squareRootEdgeQuantile (m : ℕ) (j : Fin (m+1)) : ℝ :=
  -dysonSquareRootCutoff * (((j.val:ℝ)+1)/((m:ℝ)+1))^(2/3:ℝ)

def squareRootEdgeSurvival (x : ℝ) : ℝ :=
  (min 1 (max 0 (-x/dysonSquareRootCutoff)))^(3/2:ℝ)

theorem squareRootEdgeQuantile_mem (m : ℕ) (j : Fin (m+1)) :
    squareRootEdgeQuantile m j ∈ Icc (-dysonSquareRootCutoff) 0 := by
  have hC := dysonSquareRootCutoff_pos
  let q := ((j.val:ℝ)+1)/((m:ℝ)+1)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq₁ : q ≤ 1 := (div_le_one (by positivity)).mpr (by
    exact add_le_add_left (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) _)
  have hP := Real.rpow_nonneg hq (2/3:ℝ)
  have hP' : q^(2/3:ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hq hq₁ (by norm_num : (0:ℝ) ≤ 2/3)
  refine ⟨?_,?_⟩
  · change -dysonSquareRootCutoff ≤ -dysonSquareRootCutoff*q^(2/3:ℝ)
    have h := mul_le_mul_of_nonneg_left hP' hC.le
    linarith only [h]
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le) hP

private theorem quantile_ge_iff {m : ℕ} {x : ℝ} (j : Fin (m+1)) :
    x ≤ squareRootEdgeQuantile m j ↔ ((j.val:ℝ)+1)/((m:ℝ)+1) ≤ squareRootEdgeSurvival x := by
  let q := ((j.val:ℝ)+1)/((m:ℝ)+1)
  let c := min 1 (max 0 (-x/dysonSquareRootCutoff))
  have hC := dysonSquareRootCutoff_pos
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq₁ : q ≤ 1 := (div_le_one (by positivity)).mpr
    (add_le_add_left (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) _)
  have hc : 0 ≤ c := le_min zero_le_one (le_max_left _ _)
  have hQ : q^(2/3:ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hq.le hq₁ (by norm_num : (0:ℝ) ≤ 2/3)
  have hQ' : 0 < q^(2/3:ℝ) := Real.rpow_pos_of_pos hq _
  have he : q ≤ c^(3/2:ℝ) ↔ q^(2/3:ℝ) ≤ c := by
    rw [← Real.rpow_le_rpow_iff hq.le (Real.rpow_nonneg hc _) (by norm_num : (0:ℝ) < 2/3),
      ← Real.rpow_mul hc]
    norm_num
  change x ≤ -dysonSquareRootCutoff*q^(2/3:ℝ) ↔ q ≤ c^(3/2:ℝ)
  rw [he]
  change (x ≤ -dysonSquareRootCutoff*q^(2/3:ℝ)) ↔
    q^(2/3:ℝ) ≤ min 1 (max 0 (-x/dysonSquareRootCutoff))
  rw [le_min_iff,max_def]
  split
  · rename_i h
    constructor
    · intro hh
      have h' := (le_div_iff₀ hC).mpr (by linarith only [hh] :
        q^(2/3:ℝ)*dysonSquareRootCutoff ≤ -x)
      exact ⟨hQ,h'⟩
    · intro hh
      have h' := (le_div_iff₀ hC).mp hh.2
      linarith only [h']
  · rename_i h
    constructor
    · intro hh
      have h' := (le_div_iff₀ hC).mpr (by linarith only [hh] :
        q^(2/3:ℝ)*dysonSquareRootCutoff ≤ -x)
      exact (h (hQ'.le.trans h')).elim
    · intro hh
      exact (hQ'.not_ge hh.2).elim

/-- Empirical tail counts are taken with the same inclusive convention
as the right endpoint of an empirical interval. -/
def finiteProfileTailCount {m : ℕ} (v : Fin (m+1) → ℝ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun j => x ≤ v j).card:ℝ)/((m:ℝ)+1)

theorem squareRootEdgeQuantile_tailCount (m : ℕ) (x : ℝ) :
    0 ≤ squareRootEdgeSurvival x - finiteProfileTailCount (squareRootEdgeQuantile m) x ∧
      squareRootEdgeSurvival x - finiteProfileTailCount (squareRootEdgeQuantile m) x ≤
        1/((m:ℝ)+1) := by
  classical
  let z := squareRootEdgeSurvival x
  let N := (m:ℝ)+1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hz : 0 ≤ z := by unfold z squareRootEdgeSurvival; positivity
  have hz₁ : z ≤ 1 := by
    unfold z squareRootEdgeSurvival
    have hc : 0 ≤ min 1 (max 0 (-x/dysonSquareRootCutoff)) :=
      le_min zero_le_one (le_max_left _ _)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hc (min_le_left _ _)
      (by norm_num : (0:ℝ) ≤ 3/2)
  let M := ⌊z*N⌋₊
  have hM : M ≤ m+1 := by
    apply Nat.floor_le_of_le
    simp only [Nat.cast_add,Nat.cast_one]
    exact mul_le_of_le_one_left hN.le hz₁
  have hSet : (Finset.univ.filter fun j : Fin (m+1) => x ≤ squareRootEdgeQuantile m j) =
      Finset.univ.filter (fun j : Fin (m+1) => j.val < M) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [quantile_ge_iff,(div_le_iff₀ hN)]
    change ((j.val:ℝ)+1 ≤ z*N) ↔ j.val < M
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (mul_nonneg hz hN.le), Nat.cast_add,Nat.cast_one]
  have hCard : (Finset.univ.filter (fun j : Fin (m+1) => j.val < M)).card = M := by
    let e : Fin M ↪ Fin (m+1) := (Fin.castLEEmb hM)
    have hEq : (Finset.univ.filter (fun j : Fin (m+1) => j.val < M)) =
        (Finset.univ : Finset (Fin M)).map e := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_map]
      constructor
      · intro hj
        exact ⟨⟨j.val,hj⟩,Fin.ext rfl⟩
      · rintro ⟨q,rfl⟩
        exact q.isLt
    rw [hEq,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have hCount : finiteProfileTailCount (squareRootEdgeQuantile m) x = (M:ℝ)/N := by
    rw [finiteProfileTailCount, hSet,hCard]
  rw [hCount]
  have hL : (M:ℝ) ≤ z*N := Nat.floor_le (mul_nonneg hz hN.le)
  have hR : z*N < (M:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hN).mpr hL)
  · apply (le_div_iff₀ hN).mpr
    rw [sub_mul,div_mul_cancel₀ _ hN.ne']
    linarith only [hR]

private theorem edgeDensity_normalization :
    dysonSquareRootPrefactor*(dysonSquareRootCutoff^(3/2:ℝ)/(3/2:ℝ)) = 1 := by
  have hC : 0 < 3*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have h2 : (0:ℝ)<2 := by norm_num
  unfold dysonSquareRootPrefactor dysonSquareRootCutoff
  rw [Real.mul_rpow (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg hC.le _),
    ← Real.rpow_mul h2.le, ← Real.rpow_mul hC.le]
  rw [show (-(7/6:ℝ))*(3/2) = -(7/4) by norm_num,show (2/3:ℝ)*(3/2) = 1 by norm_num,
    Real.rpow_one]
  have h := Real.rpow_add h2 (3/4:ℝ) (-(7/4:ℝ))
  rw [show (3/4:ℝ)+ - (7/4:ℝ) = -1 by norm_num, Real.rpow_neg_one] at h
  calc
    _ = ((2:ℝ)^(3/4:ℝ)*(2:ℝ)^(-(7/4:ℝ)))*2 := by field_simp [Real.pi_pos.ne']
    _ = _ := by rw [← h]; norm_num

/-- The survival function of the square-root density is exactly the
clamped power-law quantile used for Airy reference heights. -/
theorem squareRootEdgeSurvival_integral (x : ℝ) :
    squareRootEdgeSurvival x = dysonSquareRootPrefactor *
      (∫ s : ℝ in 0..min dysonSquareRootCutoff (max 0 (-x)), Real.sqrt s) := by
  let C := dysonSquareRootCutoff
  let b := min C (max 0 (-x))
  have hC : 0 < C := dysonSquareRootCutoff_pos
  have hb : 0 ≤ b := le_min hC.le (le_max_left _ _)
  have hClamp : min 1 (max 0 (-x/C)) = b/C := by
    have hMax : max 0 (-x/C) = max 0 (-x)/C := by
      rcases le_total (0:ℝ) (-x) with h | h
      · rw [max_eq_right h, max_eq_right (div_nonneg h hC.le)]
      · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hC.le),zero_div]
    rw [hMax]
    by_cases hm : C ≤ max 0 (-x)
    · have h : (1:ℝ) ≤ max 0 (-x)/C := (le_div_iff₀ hC).mpr (by simpa only [one_mul] using hm)
      rw [min_eq_left h]
      change 1 = min C (max 0 (-x))/C
      rw [min_eq_left hm,div_self hC.ne']
    · have h := (div_le_one hC).mpr (le_of_not_ge hm)
      rw [min_eq_right h]
      change max 0 (-x)/C = min C (max 0 (-x))/C
      rw [min_eq_right (le_of_not_ge hm)]
  have hInt := integral_rpow (a := 0) (b := b) (r := (1/2:ℝ))
    (Or.inl (by norm_num))
  simp only [show (1/2:ℝ)+1 = 3/2 by norm_num,
    Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0),sub_zero] at hInt
  change (min 1 (max 0 (-x/C)))^(3/2:ℝ) = dysonSquareRootPrefactor*(∫ s : ℝ in 0..b, Real.sqrt s)
  simp only [Real.sqrt_eq_rpow,hClamp,hInt]
  rw [Real.div_rpow hb hC.le]
  have hDen : 0 < C^(3/2:ℝ) := Real.rpow_pos_of_pos hC _
  apply (div_eq_iff hDen.ne').mpr
  have h := edgeDensity_normalization
  change dysonSquareRootPrefactor*(C^(3/2:ℝ)/(3/2:ℝ)) = 1 at h
  calc
    _ = b^(3/2:ℝ)*1 := (mul_one _).symm
    _ = _ := by rw [← h]; ring

/-- A direct uniform approximation by a displaced quantile array. -/
theorem displacedProfileTail_le {m : ℕ} (v : Fin (m+1) → ℝ) {η : ℝ}
    (hv : ∀ j, |v j-squareRootEdgeQuantile m j| ≤ η) (x : ℝ) :
    squareRootEdgeSurvival (x+η)-1/((m:ℝ)+1) ≤ finiteProfileTailCount v x ∧
      finiteProfileTailCount v x ≤ squareRootEdgeSurvival (x-η) := by
  have hN : 0 ≤ (m:ℝ)+1 := by positivity
  have hL : (Finset.univ.filter fun j : Fin (m+1) => x+η ≤ squareRootEdgeQuantile m j) ⊆
      (Finset.univ.filter fun j => x ≤ v j) := by
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    have hm := (abs_le.mp (hv j)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [hh,hm]⟩
  have hR : (Finset.univ.filter fun j => x ≤ v j) ⊆
      (Finset.univ.filter fun j : Fin (m+1) => x-η ≤ squareRootEdgeQuantile m j) := by
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    have hm := (abs_le.mp (hv j)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [hh,hm]⟩
  have hL' := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hL) : (_:ℝ) ≤ _) hN
  have hR' := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hR) : (_:ℝ) ≤ _) hN
  have hUp := (squareRootEdgeQuantile_tailCount m (x+η)).2
  have hLo := (squareRootEdgeQuantile_tailCount m (x-η)).1
  change finiteProfileTailCount (squareRootEdgeQuantile m) (x+η) ≤ finiteProfileTailCount v x at hL'
  change finiteProfileTailCount v x ≤ finiteProfileTailCount (squareRootEdgeQuantile m) (x-η) at hR'
  exact ⟨(by linarith only [hUp,hL']), (by linarith only [hLo,hR'])⟩

/-- The Gibbs profile in (3.16), centered at the actual bottom, has
the required quantile geometry at the Dyson space scale. -/
theorem criticalProfile_to_dyson_quantiles {m : ℕ} {δ : ℝ}
    {v : Fin (m+1) → ℝ} {t c : ℝ}
    (hV : ∀ j, |v j-(c+airyReferenceHeight j.val t)| ≤ δ*criticalTimeScale m^2) :
    ∀ j, |(v j-v (Fin.last m))/criticalCount m^(2/3:ℝ) -
      (squareRootEdgeQuantile m j + dysonSquareRootCutoff)| ≤ 2*δ := by
  intro j
  let N := criticalCount m
  let D := N^(2/3:ℝ)
  have hN : 0 < N := criticalCount_pos m
  have hD : 0 < D := Real.rpow_pos_of_pos hN _
  have hT : criticalTimeScale m^2 = D := by
    change (N^(1/3:ℝ))^2 = D
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num [D]
  have hQ : squareRootEdgeQuantile m j =
      -(dysonSquareRootCutoff*((j.val:ℝ)+1)^(2/3:ℝ))/D := by
    change -dysonSquareRootCutoff*(((j.val:ℝ)+1)/N)^(2/3:ℝ) = _
    rw [Real.div_rpow (by positivity) hN.le]
    ring
  have he : (airyReferenceHeight j.val t - airyReferenceHeight m t)/D =
      squareRootEdgeQuantile m j + dysonSquareRootCutoff := by
    rw [hQ]
    unfold airyReferenceHeight
    change (-(t^2/Real.sqrt 2)-dysonSquareRootCutoff*((j.val:ℝ)+1)^(2/3:ℝ) -
      (-(t^2/Real.sqrt 2)-dysonSquareRootCutoff*D))/D = _
    field_simp [hD.ne']
    ring
  rw [← he,← sub_div,abs_div,abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  have h := abs_sub (v j-(c+airyReferenceHeight j.val t))
    (v (Fin.last m)-(c+airyReferenceHeight m t))
  have hh := add_le_add (hV j) (hV (Fin.last m))
  simp only [hT,Fin.val_last] at hh
  have hEq : v j-v (Fin.last m)-(airyReferenceHeight j.val t-airyReferenceHeight m t) =
      (v j-(c+airyReferenceHeight j.val t))-(v (Fin.last m)-(c+airyReferenceHeight m t)) := by ring
  rw [hEq]
  nlinarith only [h,hh]

end

end AggarwalHuang
