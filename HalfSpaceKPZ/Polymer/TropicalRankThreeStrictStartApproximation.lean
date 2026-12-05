module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeParticlePathLimit

/-! # Strict nonnegative microscopic approximations of real starts -/

noncomputable section
public section

open Filter Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Round each nonnegative coordinate and add the lattice staircase. The
staircase preserves strict order even when several coordinates round to the
same microscopic rank. -/
@[expose] def rankThreeStrictStartApproximation (N : ℕ) (y : Fin 3 → ℝ) (hy : Monotone y) :
    OYParticleConfiguration 3 where
  level i := (⌈√(N:ℝ) * y i⌉ : ℤ).toNat + i.val
  strictMono := by
    intro i j hij
    refine Nat.add_lt_add_of_le_of_lt ?_ (Fin.lt_def.mp hij)
    exact Int.toNat_le_toNat (Int.ceil_mono (mul_le_mul_of_nonneg_left (hy hij.le) (sqrt_nonneg _)))

/-- The exact lattice construction approximates each real coordinate with
error at most its staircase offset plus one, in lattice units. -/
theorem abs_poissonDysonCenter_rankThreeStrictStartApproximation_le {N : ℕ} (hN : 0 < N)
    (y : Fin 3 → ℝ) (hy : Monotone y) (h₀ : ∀ i, 0 ≤ y i) (i : Fin 3) :
    |poissonDysonCenter N 0 (rankThreeStrictStartApproximation N y hy) i-y i| ≤
      ((i.val:ℝ)+1)/√(N:ℝ) := by
  let z := √(N:ℝ) * y i
  have hn : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hZ : 0 ≤ z := mul_nonneg hn.le (h₀ i)
  have he : ((⌈z⌉ : ℤ).toNat:ℝ) = (⌈z⌉:ℤ) := by
    have hCeil : 0 ≤ (⌈z⌉:ℤ) := by simpa only [Int.ceil_zero] using Int.ceil_mono hZ
    exact_mod_cast Int.toNat_of_nonneg hCeil
  change |((((⌈z⌉ : ℤ).toNat+i.val:ℕ):ℝ)-(N:ℝ)*0)/√(N:ℝ)-y i| ≤ _
  rw [mul_zero,sub_zero,Nat.cast_add,he,← mul_div_cancel_right₀ (y i) hn.ne',← sub_div]
  have hBound : 0 ≤ (↑(⌈z⌉ : ℤ):ℝ)+(i.val:ℝ)-y i*√(N:ℝ) := by
    rw [mul_comm (y i)]
    exact sub_nonneg.mpr ((Int.le_ceil z).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [abs_div,abs_of_nonneg hn.le,abs_of_nonneg hBound]
  apply div_le_div_of_nonneg_right _ hn.le
  have hTop := Int.ceil_lt_add_one z
  unfold z at hTop
  linarith

/-- The particle approximation is valid along every moving nonnegative
ordered start, including sequences approaching the zero row. -/
theorem tendsto_poissonDysonCenter_rankThreeStrictStartApproximation
    (y : ℕ → Fin 3 → ℝ) (hy : ∀ N, Monotone (y N)) (h₀ : ∀ N i, 0 ≤ y N i)
    {y₀ : Fin 3 → ℝ} (hY : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun N ↦ poissonDysonCenter N 0 (rankThreeStrictStartApproximation N (y N) (hy N)))
      atTop (𝓝 y₀) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hB : Tendsto (fun N : ℕ ↦ ((i.val:ℝ)+1)/√(N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using hInv.const_mul ((i.val:ℝ)+1)
  have hE : Tendsto (fun N ↦ poissonDysonCenter N 0 (rankThreeStrictStartApproximation N (y N) (hy N)) i - y N i)
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) _ hB
    exact (eventually_gt_atTop (0:ℕ)).mono fun N hN ↦
      abs_poissonDysonCenter_rankThreeStrictStartApproximation_le hN (y N) (hy N) (h₀ N) i
  simpa only [sub_add_cancel,zero_add] using hE.add (tendsto_pi_nhds.mp hY i)

end HalfSpaceKPZ.Polymer
