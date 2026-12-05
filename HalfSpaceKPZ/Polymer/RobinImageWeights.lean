module

public import HalfSpaceKPZ.Polymer.BoundaryMomentLimits
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Asymptotics of the image coefficients for a mean Robin wall weight -/

public section

open Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- With `A = α - 1/2`, this is `2m_N - 1` in the discrete image formula. -/
@[expose] noncomputable def robinImageCoefficient (A N : ℝ) : ℝ :=
  (Real.sqrt N - A) / (Real.sqrt N + A)

theorem robinImageCoefficient_nonneg {A N : ℝ} (h : |A| ≤ Real.sqrt N) :
    0 ≤ robinImageCoefficient A N := by
  unfold robinImageCoefficient
  apply div_nonneg <;> linarith [le_abs_self A, neg_abs_le A]

theorem robinImageCoefficient_eq_two_mul_sub_one {A N : ℝ} (h : Real.sqrt N + A ≠ 0) :
    robinImageCoefficient A N = 2 * (Real.sqrt N / (Real.sqrt N + A)) - 1 := by
  unfold robinImageCoefficient
  field_simp [h]
  ring

/-- The geometric image weights tend to the exponential weight in the Robin kernel. -/
theorem tendsto_robinImageCoefficient_pow (A : ℝ) {k : ℕ → ℕ} {u : ℝ}
    (hk : Tendsto (fun N : ℕ ↦ 2 * (k N : ℝ) / Real.sqrt N) atTop (𝓝 u)) :
    Tendsto (fun N : ℕ ↦ robinImageCoefficient A N ^ k N) atTop (𝓝 (Real.exp (-A * u))) := by
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hsA : Tendsto (fun N : ℕ ↦ Real.sqrt N + A) atTop atTop :=
    tendsto_atTop_add_const_right atTop A hs
  have hbase : Tendsto (fun N : ℕ ↦ (1 + (-2 * A) / (Real.sqrt N + A)) ^ (Real.sqrt N + A))
      atTop (𝓝 (Real.exp (-2 * A))) :=
    (Real.tendsto_one_add_div_rpow_exp (-2 * A)).comp hsA
  have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  have hden : Tendsto (fun N : ℕ ↦ 1 + A * (Real.sqrt N)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hratio : Tendsto (fun N : ℕ ↦ (k N : ℝ) / (Real.sqrt N + A)) atTop (𝓝 (u / 2)) := by
    have h := (hk.div_const 2).div hden one_ne_zero
    change Tendsto (fun N : ℕ ↦ ((2 * (k N : ℝ) / Real.sqrt N) / 2) /
      (1 + A * (Real.sqrt N)⁻¹)) atTop (𝓝 ((u / 2) / 1)) at h
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hs.eventually_gt_atTop (|A| + 1)] with N hN
    have hpos : 0 < Real.sqrt N := by linarith [abs_nonneg A]
    have hA : 0 < Real.sqrt N + A := by linarith [neg_abs_le A]
    have hre : 1 + A * (Real.sqrt N)⁻¹ = (Real.sqrt N + A) / Real.sqrt N := by
      field_simp [hpos.ne']
    rw [hre]
    field_simp [hpos.ne', hA.ne']
  have hpow := hbase.rpow hratio (Or.inl (Real.exp_pos _).ne')
  have hlimit : Real.exp (-2 * A) ^ (u / 2) = Real.exp (-A * u) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hlimit] at hpow
  apply hpow.congr'
  filter_upwards [hs.eventually_gt_atTop (|A| + 1)] with N hN
  have hsA0 : 0 < Real.sqrt N + A := by linarith [neg_abs_le A]
  have hsAm : 0 ≤ Real.sqrt N - A := by linarith [le_abs_self A]
  have hiden : 1 + (-2 * A) / (Real.sqrt N + A) = robinImageCoefficient A N := by
    unfold robinImageCoefficient
    field_simp [hsA0.ne']
    ring
  have hnonneg : 0 ≤ robinImageCoefficient A N := div_nonneg hsAm hsA0.le
  rw [hiden, ← Real.rpow_mul hnonneg,
    mul_div_cancel₀ _ hsA0.ne', Real.rpow_natCast]

/-- An image grid point of spacing `2/√N` converges to the point it samples. -/
theorem tendsto_robinImageGrid {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ 2 * (⌊u * Real.sqrt N / 2⌋₊ : ℝ) / Real.sqrt N) atTop (𝓝 u) := by
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hstep : Tendsto (fun N : ℕ ↦ 2 / Real.sqrt N) atTop (𝓝 0) := hs.const_div_atTop 2
  have hlower : Tendsto (fun N : ℕ ↦ u - 2 / Real.sqrt N) atTop (𝓝 u) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hstep
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hs.eventually_gt_atTop 0] with N hN
    apply (le_div_iff₀ hN).2
    have h := Nat.lt_floor_add_one (u * Real.sqrt N / 2)
    have he : (u - 2 / Real.sqrt N) * Real.sqrt N = u * Real.sqrt N - 2 := by
      field_simp [hN.ne']
    rw [he]
    linarith
  · filter_upwards [hs.eventually_gt_atTop 0] with N hN
    apply (div_le_iff₀ hN).2
    have h := Nat.floor_le (show 0 ≤ u * Real.sqrt N / 2 by positivity)
    linarith

theorem robinImageCoefficient_pow_le_exp {A N : ℝ} (hN : 0 < N)
    (hlarge : 2 * |A| ≤ Real.sqrt N) (k : ℕ) :
    robinImageCoefficient A N ^ k ≤ Real.exp (4 * |A| * k / Real.sqrt N) := by
  let s := Real.sqrt N
  have hs : 0 < s := Real.sqrt_pos.2 hN
  have hden : s / 2 ≤ s + A := by linarith [neg_abs_le A]
  have hpos : 0 < s + A := by linarith
  have hnum : 0 ≤ s - A := by linarith [le_abs_self A, abs_nonneg A]
  have hnonneg : 0 ≤ robinImageCoefficient A N := div_nonneg hnum hpos.le
  have hr : robinImageCoefficient A N = 1 + (-2 * A) / (s + A) := by
    change (s - A) / (s + A) = _
    field_simp [hpos.ne']
    ring
  have hcost : (-2 * A) / (s + A) ≤ 4 * |A| / s := calc
    _ ≤ 2 * |A| / (s + A) := div_le_div_of_nonneg_right (by linarith [neg_abs_le A]) hpos.le
    _ ≤ 2 * |A| / (s / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring
  have hle : robinImageCoefficient A N ≤ Real.exp (4 * |A| / s) := by
    rw [hr]
    exact (by simpa only [add_comm] using Real.add_one_le_exp ((-2 * A) / (s + A)) :
      1 + (-2 * A) / (s + A) ≤ Real.exp ((-2 * A) / (s + A))).trans (Real.exp_le_exp.mpr hcost)
  calc
    _ ≤ Real.exp (4 * |A| / s) ^ k := pow_le_pow_left₀ hnonneg hle k
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

theorem tendsto_meanWallWeight_one (A : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.sqrt N / (Real.sqrt N + A)) atTop (𝓝 1) := by
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hd : Tendsto (fun N : ℕ ↦ 1 + A * (Real.sqrt N)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul A)
  have hd' : Tendsto (fun N : ℕ ↦ (1 + A * (Real.sqrt N)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hd.inv₀ one_ne_zero
  refine hd'.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0] with N hN
  have h : 1 + A * (Real.sqrt N)⁻¹ = (Real.sqrt N + A) / Real.sqrt N := by
    field_simp [hN.ne']
  rw [h, inv_div]

theorem tendsto_robinImageCoefficient_one (A : ℝ) :
    Tendsto (fun N : ℕ ↦ robinImageCoefficient A N) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ ↦ 2 * (Real.sqrt N / (Real.sqrt N + A)) - 1) atTop (𝓝 1) := by
    simpa only [show (2 : ℝ) * 1 - 1 = 1 by norm_num] using
      ((tendsto_meanWallWeight_one A).const_mul 2).sub_const 1
  refine h.congr' ?_
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_gt_atTop (-A)] with N hN
  exact (robinImageCoefficient_eq_two_mul_sub_one (by linarith : 0 < Real.sqrt N + A).ne').symm

/-- The coefficient of the integrated images tends to `-2A` in the Robin heat kernel. -/
theorem tendsto_robinImageTail_coefficient (A : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.sqrt N / 2 * (robinImageCoefficient A N ^ 2 - 1)) atTop (𝓝 (-2 * A)) := by
  have hc := tendsto_latticeBoundaryWeight_mean_correction (A + 1 / 2)
  have h := (hc.const_mul (-2)).mul (((tendsto_robinImageCoefficient_one A).add_const 1).div_const 2)
  have hvalue : -2 * (A + 1 / 2 - 1 / 2) * ((1 + 1) / 2) = -2 * A := by ring
  rw [hvalue] at h
  refine h.congr' ?_
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_gt_atTop (-A)] with N hN
  have hshape : 1 < latticeTheta N + (A + 1 / 2) := by unfold latticeTheta; linarith
  have hne : Real.sqrt N + A ≠ 0 := (by linarith : 0 < Real.sqrt N + A).ne'
  change -2 * (Real.sqrt N * (1 - ∫ w,
      latticeBoundaryWeight N w ∂(inverseGammaMeasure (latticeTheta N + (A + 1 / 2))))) *
      ((robinImageCoefficient A N + 1) / 2) = _
  rw [integral_latticeBoundaryWeight hshape, add_sub_cancel_right,
    robinImageCoefficient_eq_two_mul_sub_one hne]
  ring

end HalfSpaceKPZ.Polymer
