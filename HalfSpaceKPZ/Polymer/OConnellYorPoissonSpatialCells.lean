module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonMultiCutSpatialEnvelope
import Mathlib.MeasureTheory.Function.Floor

/-! # Step densities for rescaled Poisson bridge cylinders -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- Grid index of a diffusive spatial coordinate at a given time cut. -/
@[expose] def oyPoissonSpatialGridRank (N : ℕ) (s z : ℝ) : ℤ :=
  ⌈(N:ℝ)*s + √(N:ℝ)*z⌉

theorem abs_sub_oyPoissonSpatialGridRank_center_le {N : ℕ} (hN : 0 < N) (s z : ℝ) :
    |z-((oyPoissonSpatialGridRank N s z:ℝ)-(N:ℝ)*s)/√(N:ℝ)| ≤ (√(N:ℝ))⁻¹ := by
  have hs : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [abs_le]
  constructor
  · rw [sub_div' hs.ne', le_div_iff₀ hs, neg_mul, inv_mul_cancel₀ hs.ne']
    have hf := Int.ceil_lt_add_one ((N:ℝ)*s+√(N:ℝ)*z)
    unfold oyPoissonSpatialGridRank
    linarith only [hf]
  · have hf := Int.le_ceil ((N:ℝ)*s+√(N:ℝ)*z)
    have h : z ≤ ((oyPoissonSpatialGridRank N s z:ℝ)-(N:ℝ)*s)/√(N:ℝ) := by
      rw [le_div_iff₀ hs]
      unfold oyPoissonSpatialGridRank
      linarith only [hf]
    exact (sub_nonpos.mpr h).trans (inv_nonneg.mpr hs.le)

@[expose] def oyPoissonGridMass {m r : ℕ} (N k : ℕ) (u : Fin (r+1) → ℝ) (t : ℝ)
    (L : Fin (r+1) → Fin m → ℤ) : ℝ :=
  if h : (∀ j i, 0 ≤ L j i) ∧ (∀ j, StrictMono (fun i ↦ (L j i).toNat)) then
    let c (j : Fin (r+1)) : OYParticleConfiguration m := ⟨fun i ↦ (L j i).toNat,h.2 j⟩
    (√(N:ℝ))^(m*(r+1)) *
      oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t
        (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) c
  else 0

/-- Diffusive cylinder density constant on every lattice cell. -/
@[expose] def oyPoissonCylinderStepDensity {m r : ℕ} (N k : ℕ) (u : Fin (r+1) → ℝ) (t : ℝ)
    (z : Fin (r+1) → Fin m → ℝ) : ℝ :=
  oyPoissonGridMass N k u t (fun j i ↦ oyPoissonSpatialGridRank N (u j) (z j i))

theorem measurable_oyPoissonCylinderStepDensity (m : ℕ) {r : ℕ}
    (N k : ℕ) (u : Fin (r+1) → ℝ) (t : ℝ) :
    Measurable (oyPoissonCylinderStepDensity (m := m) N k u t) := by
  apply (measurable_of_countable (oyPoissonGridMass N k u t)).comp
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro i
  exact Int.measurable_ceil.comp (measurable_const.add
    (measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply j))))

/-- Changing each cut coordinate by at most one only enlarges the common
envelope by a constant depending on its rate and the number of coordinates. -/
theorem oyPoissonMultiCutSpatialEnvelope_le_of_coordinate_dist {m r : ℕ}
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) {z w : Fin (r+1) → Fin m → ℝ}
    (h : ∀ j i, |z j i-w j i| ≤ 1) :
    oyPoissonMultiCutSpatialEnvelope C β w ≤
      oyPoissonMultiCutSpatialEnvelope (C*exp (β*((m*(r+1):ℕ):ℝ))) β z := by
  have hS : ∑ j, oyParticleAbsoluteSum (z j) ≤
      (∑ j, oyParticleAbsoluteSum (w j)) + ((m*(r+1):ℕ):ℝ) := by
    unfold oyParticleAbsoluteSum
    have h' : ∀ j i, |z j i| ≤ |w j i|+1 := by
      intro j i
      calc
        |z j i| = |z j i - w j i + w j i| := by rw [sub_add_cancel]
        _ ≤ |z j i-w j i| + |w j i| := abs_add_le _ _
        _ ≤ |w j i|+1 := by linarith only [h j i]
    calc
      _ ≤ ∑ j, ∑ i, (|w j i|+1) := sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ h' j i
      _ = _ := by simp only [sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_one,Nat.cast_mul]; ring
  have hM := mul_le_mul_of_nonneg_left hS hβ
  unfold oyPoissonMultiCutSpatialEnvelope
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply exp_le_exp.mpr
  rw [mul_add] at hM
  linarith only [hM]

/-- The rescaled cylinder step densities share one integrable spatial
envelope at any fixed strictly increasing cuts. -/
theorem exists_oyPoissonCylinderStepDensity_le_spatialEnvelope {m r : ℕ}
    {t x : ℝ} {k : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ᶠ N : ℕ in atTop, ∀ z : Fin (r+1) → Fin m → ℝ,
      ‖oyPoissonCylinderStepDensity N (k N) u t z‖ ≤ oyPoissonMultiCutSpatialEnvelope C β z := by
  obtain ⟨C,β,hC,hβ,h⟩ := exists_scaled_oyPoissonCylinderMass_le_spatialEnvelope (m := m) u hu h₀ hT hk hx
  let D := C * exp (β*((m*(r+1):ℕ):ℝ))
  have hD : 0 < D := mul_pos hC (exp_pos _)
  refine ⟨D,β,hD,hβ,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N hN hN₀ z
  unfold oyPoissonCylinderStepDensity oyPoissonGridMass
  split
  · rename_i hL
    let c (j : Fin (r+1)) : OYParticleConfiguration m :=
      ⟨fun i ↦ (oyPoissonSpatialGridRank N (u j) (z j i)).toNat,hL.2 j⟩
    refine (hN c).trans (oyPoissonMultiCutSpatialEnvelope_le_of_coordinate_dist hC.le hβ.le ?_)
    intro j i
    have hcast : ((c j).level i:ℝ) = (oyPoissonSpatialGridRank N (u j) (z j i):ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hL.1 j i)
    change |z j i-(((c j).level i:ℝ)-(N:ℝ)*u j)/√(N:ℝ)| ≤ 1
    rw [hcast]
    refine (abs_sub_oyPoissonSpatialGridRank_center_le hN₀ _ _).trans ?_
    have hge : 1 ≤ √(N:ℝ) := by
      rw [← sqrt_one]
      exact sqrt_le_sqrt (by exact_mod_cast hN₀)
    exact inv_le_one_of_one_le₀ hge
  · rw [norm_zero]
    exact mul_nonneg hD.le (exp_pos _).le

end HalfSpaceKPZ.Polymer
