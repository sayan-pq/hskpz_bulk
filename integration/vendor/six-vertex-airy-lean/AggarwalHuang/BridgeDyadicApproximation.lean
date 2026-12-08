import AggarwalHuang.BridgePointTail
import SixVertexJams.BrownianBridgeGaussianTail

/-!
# Dyadic interpolation of a Brownian bridge

Dyadic vertices of the Brownian interpolation are preserved by all
subsequent midpoint refinements. The centered interpolation is a convex
combination of its neighboring vertices on each mesh interval.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Brownian
open scoped Topology ENNReal

noncomputable section

def dyadicBridgeNode (m : ℕ) (i : Fin (2^m + 1)) : UnitTime :=
  ⟨(i.val : ℝ)/(2 : ℝ)^m, by positivity, (div_le_one (by positivity)).mpr (by
    have hi : i.val ≤ 2^m := Nat.le_of_lt_succ i.isLt
    exact_mod_cast hi)⟩

def dyadicBridgeApprox (m : ℕ) (ω : NoiseSpace) : UnitPath :=
  bridgeFromBrownian (brownianApprox m ω)

private theorem dyadicTent_int (j : ℤ) : dyadicTent (j : ℝ) = 0 := by
  by_contra h
  have hJ := dyadicTent_nonzero_mem h
  have h₀ : (0 : ℤ) < j := by exact_mod_cast hJ.1
  have h₁ : j < (1 : ℤ) := by exact_mod_cast hJ.2
  omega

private theorem brownianApprox_dyadicBridgeNode_succ {m n : ℕ} (hmn : m ≤ n) (ω : NoiseSpace)
    (i : Fin (2^m + 1)) :
    brownianApprox (n+1) ω (dyadicBridgeNode m i) = brownianApprox n ω (dyadicBridgeNode m i) := by
  apply sub_eq_zero.mp
  rw [brownianApprox_succ_sub]
  apply Finset.sum_eq_zero
  intro j _
  have hpow : (2 : ℝ)^n = (2 : ℝ)^m * (2 : ℝ)^(n-m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have he : (2 : ℝ)^n * (dyadicBridgeNode m i : ℝ) - (j.val : ℝ) =
      (((i.val : ℤ) * (2 : ℤ)^(n-m) - (j.val : ℤ) : ℤ) : ℝ) := by
    rw [hpow]
    change (2:ℝ)^m * 2^(n-m) * ((i.val : ℝ)/(2:ℝ)^m) - (j.val : ℝ) = _
    push_cast
    field_simp
  rw [he, dyadicTent_int, mul_zero, zero_mul]

private theorem brownianApprox_dyadicBridgeNode_of_le {m n : ℕ} (hmn : m ≤ n) (ω : NoiseSpace)
    (i : Fin (2^m + 1)) :
    brownianApprox n ω (dyadicBridgeNode m i) = brownianApprox m ω (dyadicBridgeNode m i) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih => exact (brownianApprox_dyadicBridgeNode_succ hmn ω i).trans ih

theorem ae_dyadicBridgeApprox_nodes (m : ℕ) :
    ∀ᵐ ω ∂normalProduct, ∀ i : Fin (2^m + 1),
      dyadicBridgeApprox m ω (dyadicBridgeNode m i) =
      bridgeFromBrownian (brownianUnitSample ω) (dyadicBridgeNode m i) := by
  filter_upwards [ae_tendsto_brownianUnitSample] with ω hω i
  have he (i : Fin (2^m + 1)) :
      brownianApprox m ω (dyadicBridgeNode m i) = brownianUnitSample ω (dyadicBridgeNode m i) := by
    have hL := ((continuous_eval_const (dyadicBridgeNode m i)).tendsto _).comp hω
    have hC : Tendsto (fun n => brownianApprox n ω (dyadicBridgeNode m i)) atTop
        (𝓝 (brownianApprox m ω (dyadicBridgeNode m i))) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn =>
        (brownianApprox_dyadicBridgeNode_of_le hn ω i).symm)
    exact tendsto_nhds_unique hC hL
  have hOne : dyadicBridgeNode m (Fin.last (2^m)) = unitTimeOne := by
    apply Subtype.ext
    change (((2^m : ℕ) : ℝ)/(2 : ℝ)^m) = 1
    push_cast
    exact div_self (by positivity)
  have h := he (Fin.last (2^m))
  rw [hOne] at h
  rw [dyadicBridgeApprox, bridgeFromBrownian_apply, bridgeFromBrownian_apply, he, h]

private theorem exists_dyadic_cell (m : ℕ) (t : UnitTime) :
    ∃ j : Fin (2^m), (j.val : ℝ) ≤ (2 : ℝ)^m * (t : ℝ) ∧
      (2 : ℝ)^m * (t : ℝ) ≤ (j.val : ℝ) + 1 := by
  let x := (2 : ℝ)^m * (t : ℝ)
  have hx : 0 ≤ x := mul_nonneg (by positivity) t.property.1
  have hxN : x ≤ ((2^m : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_right (by positivity) t.property.2
  have hN : 0 < 2^m := by positivity
  by_cases hj : ⌊x⌋₊ < 2^m
  · exact ⟨⟨⌊x⌋₊, hj⟩, Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
  · let j : ℕ := 2^m - 1
    have hcast : (j : ℝ) + 1 = ((2^m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN.ne'))
    refine ⟨⟨j, by dsimp only [j]; omega⟩, ?_, hcast ▸ hxN⟩
    have h := (show ((2^m : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) from by exact_mod_cast le_of_not_gt hj).trans
      (Nat.floor_le hx)
    linarith only [hcast, h]

private theorem clipUnit_cell {s : ℝ} {j k : ℕ} (h₀ : (j : ℝ) ≤ s) (h₁ : s ≤ (j : ℝ)+1) :
    clipUnit (s-k) = (1-(s-j))*clipUnit ((j : ℝ)-k) + (s-j)*clipUnit ((j : ℝ)+1-k) := by
  rcases lt_trichotomy j k with h | h | h
  · have hk : (j : ℝ)+1 ≤ k := by exact_mod_cast h
    rw [clipUnit_of_nonpos (by linarith only [h₁, hk]),
      clipUnit_of_nonpos (by linarith only [hk]), clipUnit_of_nonpos (by linarith only [hk])]
    ring
  · subst k
    have he : (j : ℝ)+1-j = 1 := by ring
    rw [sub_self, clipUnit_of_nonpos le_rfl, he, clipUnit_of_one_le (x := 1) le_rfl,
      clipUnit_of_unit (sub_nonneg.mpr h₀) (by linarith only [h₁])]
    ring
  · have hk : (k : ℝ)+1 ≤ j := by exact_mod_cast h
    rw [clipUnit_of_one_le (by linarith only [h₀, hk]),
      clipUnit_of_one_le (by linarith only [hk]), clipUnit_of_one_le (by linarith only [hk])]
    ring

/-- On one cell, the centered path is the chord through the two
dyadic evaluations. -/
theorem dyadicBridgeApprox_on_cell (m : ℕ) (ω : NoiseSpace) (t : UnitTime) (j : Fin (2^m))
    (h₀ : (j.val : ℝ) ≤ (2 : ℝ)^m * (t : ℝ))
    (h₁ : (2 : ℝ)^m * (t : ℝ) ≤ (j.val : ℝ) + 1) :
    let s :=  (2 : ℝ)^m * (t : ℝ) - j.val
    dyadicBridgeApprox m ω t = (1-s)*dyadicBridgeApprox m ω (dyadicBridgeNode m j.castSucc) +
      s*dyadicBridgeApprox m ω (dyadicBridgeNode m j.succ) := by
  intro s
  have hx (i : Fin (2^m + 1)) : (2 : ℝ)^m*(dyadicBridgeNode m i : ℝ) = i.val := by
    change (2:ℝ)^m*((i.val : ℝ)/(2:ℝ)^m) = i.val
    field_simp
  have hW (i : Fin (2^m)) : interpolationWeight m i t =
      (1-s)*interpolationWeight m i (dyadicBridgeNode m j.castSucc) +
      s*interpolationWeight m i (dyadicBridgeNode m j.succ) := by
    simp only [interpolationWeight, hx, Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact clipUnit_cell h₀ h₁
  have hB : brownianApprox m ω t = (1-s)*brownianApprox m ω (dyadicBridgeNode m j.castSucc) +
      s*brownianApprox m ω (dyadicBridgeNode m j.succ) := by
    simp only [brownianApprox_apply, incrementCombination, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hW]
    ring
  have hT : (t : ℝ) = (1-s)*(dyadicBridgeNode m j.castSucc : ℝ) +
      s*(dyadicBridgeNode m j.succ : ℝ) := by
    change (t : ℝ) = (1-s)*(j.val/(2:ℝ)^m) + s*(((j.val+1 : ℕ):ℝ)/(2:ℝ)^m)
    dsimp only [s]
    push_cast
    field_simp
    ring
  simp only [dyadicBridgeApprox, bridgeFromBrownian_apply]
  rw [hB]
  linear_combination -brownianApprox m ω unitTimeOne * hT

theorem norm_dyadicBridgeApprox_le_of_nodes (m : ℕ) (ω : NoiseSpace) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i : Fin (2^m+1), |dyadicBridgeApprox m ω (dyadicBridgeNode m i)| ≤ R) :
    ‖dyadicBridgeApprox m ω‖ ≤ R := by
  apply (ContinuousMap.norm_le _ hR).mpr
  intro t
  obtain ⟨j, hj₀, hj₁⟩ := exists_dyadic_cell m t
  let s := (2:ℝ)^m * (t : ℝ) - j.val
  have hS : 0 ≤ s := sub_nonneg.mpr hj₀
  have hS' : s ≤ 1 := by dsimp only [s]; linarith only [hj₁]
  rw [Real.norm_eq_abs, dyadicBridgeApprox_on_cell m ω t j hj₀ hj₁]
  change |(1-s)*dyadicBridgeApprox m ω (dyadicBridgeNode m j.castSucc) +
    s*dyadicBridgeApprox m ω (dyadicBridgeNode m j.succ)| ≤ R
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hS, abs_of_nonneg (sub_nonneg.mpr hS')]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h j.castSucc) (sub_nonneg.mpr hS'))
    (mul_le_mul_of_nonneg_left (h j.succ) hS)).trans_eq (by ring)

end

end AggarwalHuang
