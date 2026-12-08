import AggarwalHuang.DyadicGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder continuity from dyadic increments
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem dyadic_unit_grid_approx {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let j (k : ℕ) := ⌊t*(2:ℝ)^k⌋₊
    (∀ k, j k ≤ 2^k) ∧ Tendsto (fun k => (j k:ℝ)/(2:ℝ)^k) atTop (𝓝 t) := by
  intro j
  have hCount (k : ℕ) : j k ≤ 2^k := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_left (by positivity) ht.2
  refine ⟨hCount,?_⟩
  have hBase (k : ℕ) : 0 < (2:ℝ)^k := by positivity
  have hB (k : ℕ) : t-1/(2:ℝ)^k ≤ (j k:ℝ)/(2:ℝ)^k ∧ (j k:ℝ)/(2:ℝ)^k ≤ t := by
    constructor
    · apply (le_div_iff₀ (hBase k)).mpr
      rw [sub_mul,div_mul_cancel₀ _ (hBase k).ne']
      have h := Nat.lt_floor_add_one (t*(2:ℝ)^k)
      change t*(2:ℝ)^k < (j k:ℝ)+1 at h
      linarith only [h]
    · exact (div_le_iff₀ (hBase k)).mpr (Nat.floor_le (mul_nonneg ht.1 (hBase k).le))
  have hPow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hInv : Tendsto (fun k : ℕ => 1/(2:ℝ)^k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hPow
  have hMinus : Tendsto (fun k : ℕ => t-1/(2:ℝ)^k) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hInv
  have hMinus : Tendsto (fun k : ℕ => t-1/(2:ℝ)^k) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hInv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hMinus tendsto_const_nhds
    (Eventually.of_forall fun k => (hB k).1) (Eventually.of_forall fun k => (hB k).2)

private theorem dyadic_floor_parent (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    let j (k : ℕ) := ⌊t*(2:ℝ)^k⌋₊
    j (k+1) = 2*j k ∨ j (k+1) = 2*j k+1 := by
  intro j
  have h := Nat.floor_le (show 0 ≤ t*(2:ℝ)^k by positivity)
  have h' := Nat.lt_floor_add_one (t*(2:ℝ)^k)
  change (j k:ℝ) ≤ t*(2:ℝ)^k at h
  change t*(2:ℝ)^k < (j k:ℝ)+1 at h'
  have hL : 2*j k ≤ j (k+1) := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    rw [pow_succ]
    linarith only [h]
  have hU : j (k+1) < 2*j k+2 := by
    apply Nat.floor_lt (by positivity) |>.mpr
    push_cast
    rw [pow_succ]
    linarith only [h']
  omega

private theorem dyadic_close_floor_le {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (k : ℕ)
    (h : t-s ≤ ((2:ℝ)^k)⁻¹) :
    ⌊s*(2:ℝ)^k⌋₊ ≤ ⌊t*(2:ℝ)^k⌋₊ ∧ ⌊t*(2:ℝ)^k⌋₊ ≤ ⌊s*(2:ℝ)^k⌋₊+1 := by
  have hp : 0 < (2:ℝ)^k := by positivity
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right ht hp.le),?_⟩
  apply Nat.lt_succ_iff.mp
  apply Nat.floor_lt (mul_nonneg (hs.trans ht) hp.le) |>.mpr
  push_cast
  have h' := mul_le_mul_of_nonneg_right h hp.le
  rw [inv_mul_cancel₀ hp.ne'] at h'
  have hFloor := Nat.lt_floor_add_one (s*(2:ℝ)^k)
  linarith only [h',hFloor]

theorem realPowerDyadic (α : ℝ) (k : ℕ) :
    (((2:ℝ)^k)⁻¹)^α = ((2:ℝ)^(-α))^k := by
  rw [Real.inv_rpow (by positivity : 0 ≤ (2:ℝ)^k),
    ← Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^k),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (k:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

theorem oneThirdPowerDyadic (k : ℕ) :
    (((2:ℝ)^k)⁻¹)^(1/3 : ℝ) = ((2:ℝ)^(-(1/3:ℝ)))^k :=
  realPowerDyadic (1/3:ℝ) k

private theorem dyadic_holder_ratio : (2:ℝ)^(-(1/3:ℝ)) ≤ 4/5 := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by decide : 3 ≠ 0),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem dyadic_grid_displacement {f : ℝ → ℝ} (hf : Continuous f)
    {α : ℝ} (hα : (1/3:ℝ) ≤ α)
    {C t : ℝ} (hC : 0 ≤ C) (ht : t ∈ Icc (0:ℝ) 1)
    (hGrid : ∀ k j : ℕ, j < 2^k →
      |f ((j:ℝ)/(2:ℝ)^k) - f (((j:ℝ)+1)/(2:ℝ)^k)| ≤ C*(((2:ℝ)^k)⁻¹)^α)
    (k : ℕ) :
    |f t-f ((⌊t*(2:ℝ)^k⌋₊:ℝ)/(2:ℝ)^k)| ≤
      4*C*(((2:ℝ)^k)⁻¹)^α := by
  let q := (2:ℝ)^(-α)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q ≤ 4/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg hα)).trans
      dyadic_holder_ratio
  let j (r : ℕ) := ⌊t*(2:ℝ)^r⌋₊
  let g (r : ℕ) := (j r:ℝ)/(2:ℝ)^r
  obtain ⟨hj,hLimit⟩ := dyadic_unit_grid_approx ht
  have hStep (r : ℕ) : |f (g (r+1))-f (g r)| ≤ C*q^(r+1) := by
    have hP : ((2*j r:ℕ):ℝ)/(2:ℝ)^(r+1) = g r := by
      dsimp only [g]
      push_cast
      rw [pow_succ]
      ring
    rcases dyadic_floor_parent t ht.1 r with he | he
    · change j (r+1) = 2*j r at he
      have he' : g (r+1) = g r := by dsimp only [g]; rw [he,hP]
      rw [he',sub_self,abs_zero]
      positivity
    · change j (r+1) = 2*j r+1 at he
      have hB : 2*j r < 2^(r+1) := by
        have h := hj (r+1)
        change j (r+1) ≤ 2^(r+1) at h
        omega
      have h := hGrid (r+1) (2*j r) hB
      rw [realPowerDyadic α,hP,abs_sub_comm] at h
      have he' : g (r+1) = (((2*j r:ℕ):ℝ)+1)/(2:ℝ)^(r+1) := by
        dsimp only [g]
        rw [he,Nat.cast_add,Nat.cast_one]
      rw [he']
      exact h
  have hIter (r : ℕ) : |f (g (k+r))-f (g k)| ≤ 4*C*(q^k-q^(k+r)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc]
      have h₁ := hStep (k+r)
      have h₂ := abs_sub_le (f (g (k+r+1))) (f (g (k+r))) (f (g k))
      have hCoeff : C*q^(k+r+1) ≤ 4*C*(q^(k+r)-q^(k+r+1)) := by
        rw [pow_succ]
        have hQ : q ≤ 4*(1-q) := by linarith only [hq₁]
        have hP := mul_le_mul_of_nonneg_right hQ (mul_nonneg hC (pow_nonneg hq (k+r)))
        linarith only [hP]
      linarith only [h₂,h₁,ih,hCoeff]
  have hBound (r : ℕ) : |f (g (k+r))-f (g k)| ≤ 4*C*q^k := by
    apply (hIter r).trans
    have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC) (pow_nonneg hq (k+r))
    linarith only [h]
  have hG : Tendsto (fun r => g (k+r)) atTop (𝓝 t) :=
    by simpa only [Nat.add_comm k, Function.comp_def] using hLimit.comp (tendsto_add_atTop_nat k)
  have hLim : Tendsto (fun r => |f (g (k+r))-f (g k)|) atTop (𝓝 |f t-f (g k)|) :=
    continuous_abs.continuousAt.tendsto.comp
      ((hf.continuousAt.tendsto.comp hG).sub (tendsto_const_nhds (x := f (g k))))
  rw [realPowerDyadic α]
  exact le_of_tendsto hLim (Eventually.of_forall hBound)

/-- Adjacent dyadic increments control all increments at the same
Hölder exponent on the unit interval. -/
theorem holder_of_dyadic {f : ℝ → ℝ} (hf : Continuous f)
    {α : ℝ} (hα : (1/3:ℝ) ≤ α) (hα₁ : α ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hGrid : ∀ k j : ℕ, j < 2^k →
      |f ((j:ℝ)/(2:ℝ)^k) - f (((j:ℝ)+1)/(2:ℝ)^k)| ≤ C*(((2:ℝ)^k)⁻¹)^α)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |f t-f s| ≤ 18*C*|t-s|^α := by
  suffices hOrd : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b →
      |f b-f a| ≤ 18*C*|b-a|^α by
    rcases le_total s t with h | h
    · exact hOrd s hs t ht h
    · simpa only [abs_sub_comm (f s),abs_sub_comm s] using hOrd t ht s hs h
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hLt
  · simp [Real.zero_rpow (by linarith only [hα] : α ≠ 0)]
  let d := b-a
  have hd : 0 < d := sub_pos.mpr hLt
  have hd₁ : d ≤ 1 := by dsimp only [d]; linarith only [ha.1,hb.2]
  have hInv : Tendsto (fun k : ℕ => ((2:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨N,hN⟩ := (hInv.eventually (gt_mem_nhds hd)).exists
  have hExists : ∃ j : ℕ, ((2:ℝ)^j)⁻¹ < d := ⟨N,hN⟩
  let k₀ := Nat.find hExists
  have h₀ : ((2:ℝ)^k₀)⁻¹ < d := Nat.find_spec hExists
  have hPos : 0 < k₀ := by
    by_contra! hz
    have hZ : k₀ = 0 := by omega
    simp only [hZ,pow_zero,inv_one] at h₀
    exact h₀.not_ge hd₁
  let k := k₀-1
  have hk : k+1 = k₀ := Nat.sub_add_cancel hPos
  have hSmall : d ≤ ((2:ℝ)^k)⁻¹ :=
    le_of_not_gt (Nat.find_min (H := hExists)
      (by omega : k < k₀))
  have hLarge : ((2:ℝ)^k)⁻¹ ≤ 2*d := by
    rw [← hk,pow_succ,mul_inv] at h₀
    linarith only [h₀]
  let i := ⌊a*(2:ℝ)^k⌋₊
  let j := ⌊b*(2:ℝ)^k⌋₊
  let u := (i:ℝ)/(2:ℝ)^k
  let v := (j:ℝ)/(2:ℝ)^k
  obtain ⟨hij,hji⟩ := dyadic_close_floor_le ha.1 hab k hSmall
  have hEdge : |f v-f u| ≤ C*(((2:ℝ)^k)⁻¹)^α := by
    have he : j = i ∨ j = i+1 := by dsimp only [i,j] at *; omega
    rcases he with he | he
    · simp only [u,v,he,sub_self,abs_zero]
      positivity
    · have hCount := (dyadic_unit_grid_approx hb).1 k
      change j ≤ 2^k at hCount
      have hi : i < 2^k := by omega
      simp only [u,v,he,Nat.cast_add,Nat.cast_one]
      rw [abs_sub_comm]
      exact hGrid k i hi
  have hA := dyadic_grid_displacement hf hα hC ha hGrid k
  have hB := dyadic_grid_displacement hf hα hC hb hGrid k
  have h₁ := abs_sub_le (f b) (f v) (f a)
  have h₂ := abs_sub_le (f v) (f u) (f a)
  rw [abs_sub_comm (f u)] at h₂
  change |f a-f u| ≤ _ at hA
  change |f b-f v| ≤ _ at hB
  have hTotal : |f b-f a| ≤ 9*C*(((2:ℝ)^k)⁻¹)^α := by
    linarith only [hA,hB,h₁,h₂,hEdge]
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  refine hTotal.trans ?_
  have hFactor : (((2:ℝ)^k)⁻¹)^α ≤ 2*d^α := by
    apply (Real.rpow_le_rpow (by positivity) hLarge (by linarith only [hα])).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
    have he : (2:ℝ)^α ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hα₁
    exact mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hd.le _)
  have hP := mul_le_mul_of_nonneg_left hFactor (show 0 ≤ 9*C by positivity)
  linarith only [hP]

theorem holder_oneThird_of_dyadic {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hGrid : ∀ k j : ℕ, j < 2^k →
      |f ((j:ℝ)/(2:ℝ)^k) - f (((j:ℝ)+1)/(2:ℝ)^k)| ≤ C*(((2:ℝ)^k)⁻¹)^(1/3:ℝ))
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |f t-f s| ≤ 18*C*|t-s|^(1/3:ℝ) :=
  holder_of_dyadic hf (by norm_num) (by norm_num) hC hGrid hs ht

end

end AggarwalHuang
