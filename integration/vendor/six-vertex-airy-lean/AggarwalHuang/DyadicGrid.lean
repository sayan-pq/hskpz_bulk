import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# A dyadic chaining bound on unit intervals
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

def dyadicMeshSize (M k : ℕ) : ℕ := M*2^k

theorem dyadicMeshSize_pos {M : ℕ} (hM : 0 < M) (k : ℕ) :
    0 < dyadicMeshSize M k := Nat.mul_pos hM (by positivity)

@[simp]
theorem dyadicMeshSize_zero (M : ℕ) : dyadicMeshSize M 0 = M := by
  simp [dyadicMeshSize]

theorem dyadicMeshSize_succ (M k : ℕ) :
    dyadicMeshSize M (k+1) = 2*dyadicMeshSize M k := by
  rw [dyadicMeshSize,dyadicMeshSize,pow_succ]
  ring

def dyadicMeshPoint (a : ℝ) (M k j : ℕ) : ℝ := a+(j:ℝ)/(dyadicMeshSize M k:ℝ)

theorem dyadicMeshPoint_gap (a : ℝ) (M k j : ℕ) :
    dyadicMeshPoint a M k (j+1) - dyadicMeshPoint a M k j = 1/(dyadicMeshSize M k:ℝ) := by
  dsimp only [dyadicMeshPoint]
  rw [Nat.cast_add,Nat.cast_one,add_div]
  ring

private theorem dyadicMeshPoint_parent (a : ℝ) (M k j : ℕ) :
    dyadicMeshPoint a M (k+1) (2*j) = dyadicMeshPoint a M k j := by
  by_cases hM : M = 0
  · simp [dyadicMeshPoint,dyadicMeshSize,hM]
  have hN : (dyadicMeshSize M k:ℝ) ≠ 0 := by
    exact_mod_cast (dyadicMeshSize_pos (Nat.pos_of_ne_zero hM) k).ne'
  simp only [dyadicMeshPoint,dyadicMeshSize_succ,Nat.cast_mul,Nat.cast_ofNat]
  field_simp [hN]

private theorem tendsto_dyadicMeshSize (M : ℕ) (hM : 0 < M) :
    Tendsto (fun k => (dyadicMeshSize M k : ℝ)) atTop atTop := by
  simp only [dyadicMeshSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  exact (tendsto_const_nhds (x := (M:ℝ))).pos_mul_atTop h
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- Bounds on the initial grid and successive adjacent pairs control the
continuous function throughout the interval. -/
theorem abs_le_of_dyadicMesh {f : ℝ → ℝ} (hf : Continuous f) {a q : ℝ} {M : ℕ}
    (hM : 0 < M) (hq : 0 ≤ q)
    (hBase : ∀ j ≤ M, |f (dyadicMeshPoint a M 0 j)| ≤ q)
    (hStep : ∀ k j, j < dyadicMeshSize M (k+1) →
      |f (dyadicMeshPoint a M (k+1) j) - f (dyadicMeshPoint a M (k+1) (j+1))| ≤
        q*(3/4:ℝ)^k)
    {t : ℝ} (ht : t ∈ Icc a (a+1)) : |f t| ≤ 5*q := by
  have hGrid (k : ℕ) : ∀ j ≤ dyadicMeshSize M k,
      |f (dyadicMeshPoint a M k j)| ≤ q*(5-4*(3/4 : ℝ)^k) := by
    induction k with
    | zero =>
      intro j hj
      simpa only [pow_zero,mul_one,show (5:ℝ)-4=1 by norm_num] using
        hBase j (by simpa using hj)
    | succ k ih =>
      intro j hj
      have hj' : j ≤ 2*dyadicMeshSize M k := by rwa [dyadicMeshSize_succ] at hj
      let z := j/2
      have hz : z ≤ dyadicMeshSize M k := by
        dsimp only [z]
        omega
      have hp := ih z hz
      have hZ : j = 2*z ∨ j = 2*z+1 := by
        dsimp only [z]
        omega
      rcases hZ with he | he
      · rw [he,dyadicMeshPoint_parent]
        refine hp.trans ?_
        rw [pow_succ]
        have h := mul_nonneg hq (pow_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) k)
        linarith only [h]
      · have hL : 2*z < dyadicMeshSize M (k+1) := by omega
        have hv := hStep k (2*z) hL
        rw [he]
        have hTri := abs_add_le
          (f (dyadicMeshPoint a M (k+1) (2*z)))
          (f (dyadicMeshPoint a M (k+1) (2*z+1)) -
            f (dyadicMeshPoint a M (k+1) (2*z)))
        rw [add_sub_cancel,abs_sub_comm,dyadicMeshPoint_parent] at hTri
        have hv' := hv
        rw [dyadicMeshPoint_parent] at hv'
        rw [pow_succ]
        linarith only [hTri,hv',hp]
  let j (k : ℕ) := ⌊(t-a)*(dyadicMeshSize M k:ℝ)⌋₊
  have hta : 0 ≤ t-a := sub_nonneg.mpr ht.1
  have htb : t-a ≤ 1 := by linarith only [ht.2]
  have hN (k) : 0 < (dyadicMeshSize M k : ℝ) := by
    exact_mod_cast dyadicMeshSize_pos hM k
  have hj (k) : j k ≤ dyadicMeshSize M k := by
    apply Nat.floor_le_of_le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htb (hN k).le
  have hBracket (k) : t-1/(dyadicMeshSize M k:ℝ) ≤ dyadicMeshPoint a M k (j k) ∧
      dyadicMeshPoint a M k (j k) ≤ t := by
    have hLow := Nat.lt_floor_add_one ((t-a)*(dyadicMeshSize M k:ℝ))
    have hHigh := Nat.floor_le (mul_nonneg hta (hN k).le)
    change (t-a)*(dyadicMeshSize M k:ℝ) < (j k:ℝ)+1 at hLow
    change (j k:ℝ) ≤ (t-a)*(dyadicMeshSize M k:ℝ) at hHigh
    have hU := (div_le_iff₀ (hN k)).mpr hHigh
    have hL : (t-a) - 1/(dyadicMeshSize M k:ℝ) ≤ (j k:ℝ)/(dyadicMeshSize M k:ℝ) := by
      apply (le_div_iff₀ (hN k)).mpr
      rw [sub_mul,div_mul_cancel₀ _ (hN k).ne']
      linarith only [hLow]
    exact ⟨by dsimp only [dyadicMeshPoint]; linarith only [hL],
      by dsimp only [dyadicMeshPoint]; linarith only [hU]⟩
  have hInv : Tendsto (fun k => 1/(dyadicMeshSize M k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_dyadicMeshSize M hM)
  have hApproach : Tendsto (fun k => dyadicMeshPoint a M k (j k)) atTop (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
      (Eventually.of_forall fun k => (hBracket k).1)
      (Eventually.of_forall fun k => (hBracket k).2)
    simpa only [sub_zero] using tendsto_const_nhds.sub hInv
  have ht' := (continuous_abs.comp hf).continuousAt.tendsto.comp hApproach
  exact le_of_tendsto ht' (Eventually.of_forall fun k => by
    refine (hGrid k (j k) (hj k)).trans ?_
    rw [mul_comm (5:ℝ) q]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hq)

end

end AggarwalHuang
