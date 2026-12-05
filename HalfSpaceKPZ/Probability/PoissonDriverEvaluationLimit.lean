module

public import HalfSpaceKPZ.Probability.PoissonScalarCLT
public import HalfSpaceKPZ.Probability.PoissonPolygonalMoment
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! # Gaussian limits on finite grids of Poisson driver evaluations -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- Reading the last complete microscopic bin tends to the queried
nonnegative physical time. -/
theorem tendsto_poissonGrid_floor_div (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ ((⌊(N:ℝ)*t⌋ : ℤ).toNat:ℝ)/(N:ℝ)) atTop (𝓝 t) := by
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hLower : Tendsto (fun N : ℕ ↦ t-(N:ℝ)⁻¹) atTop (𝓝 t) := by
    simpa only [sub_zero] using hInv.const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have hCast : ((⌊(N:ℝ)*t⌋ : ℤ).toNat:ℝ) = (⌊(N:ℝ)*t⌋:ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hN'.le ht))
    rw [hCast,le_div_iff₀ hN',sub_mul,inv_mul_cancel₀ hN'.ne']
    linarith [Int.lt_floor_add_one ((N:ℝ)*t)]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have hCast : ((⌊(N:ℝ)*t⌋ : ℤ).toNat:ℝ) = (⌊(N:ℝ)*t⌋:ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hN'.le ht))
    rw [hCast,div_le_iff₀ hN',mul_comm t]
    exact Int.floor_le _

/-- The microscopic bin count between two ordered queries divided by the
clock rate converges to the duration between the queries. -/
theorem tendsto_poissonGrid_floor_difference_div {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun N : ℕ ↦
      (((⌊(N:ℝ)*t⌋ : ℤ).toNat-(⌊(N:ℝ)*s⌋ : ℤ).toNat:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 (t-s)) := by
  have h := (tendsto_poissonGrid_floor_div t (hs.trans hst)).sub (tendsto_poissonGrid_floor_div s hs)
  apply h.congr
  intro N
  have hOrd : (⌊(N:ℝ)*s⌋ : ℤ).toNat ≤ (⌊(N:ℝ)*t⌋ : ℤ).toNat :=
    Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)))
  rw [Nat.cast_sub hOrd,sub_div]

/-- Joint weak convergence of independent centered Poisson increments
on any finite family of strictly positive macroscopic lengths. -/
theorem tendsto_pi_poissonCenteredLaw_diffusive {J : Type*} [Fintype J]
    {k : J → ℕ → ℕ} {v : J → ℝ} (hv : ∀ j, 0 < v j)
    (hk : ∀ j, Tendsto (fun N ↦ (k j N:ℝ)/(N:ℝ)) atTop (𝓝 (v j))) :
    Tendsto (fun N ↦ ProbabilityMeasure.pi
      (fun j ↦ poissonCenteredLaw (k j N:ℝ≥0) (√(N:ℝ))⁻¹)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun j ↦
        (⟨gaussianReal 0 (v j).toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ)))) :=
  ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun j ↦ tendsto_poissonCenteredLaw_diffusive (hv j) (hk j))

/-- One polygonal evaluation differs from its left grid vertex by an
increment of order `N⁻¹ᐟ²` in the eighth moment norm. -/
theorem hasLpIncrement_poissonCenteredPolygonal_floor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (Z : ℕ → Ω → ℕ) (mZ : ∀ i, Measurable (Z i))
    (hMono : ∀ᵐ ω ∂μ, Monotone (fun i ↦ Z i ω))
    (hInc : ∀ i j : ℕ, i ≤ j →
      HasLaw (fun ω ↦ Z j ω-Z i ω) (poissonMeasure ((j-i:ℕ):ℝ≥0)) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLpIncrement μ 8 (poissonCenteredPolygonal N Z t)
      (poissonCenteredGrid N Z ⌊(N:ℝ)*t⌋) (715*((N:ℝ)⁻¹)^(1/2:ℝ)) := by
  let _ : Fact (1 ≤ (8:ℝ≥0∞)) := ⟨by norm_num⟩
  let u := (N:ℝ)*t
  let j : ℤ := ⌊u⌋
  let θ : ℝ := u-(j:ℝ)
  have hJ : 0 ≤ j := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) ht)
  have hJ' : 0 ≤ j+1 := by omega
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le u)
  have hθ₁ : θ ≤ 1 := by unfold θ j; linarith [Int.lt_floor_add_one u]
  have h := hasLpIncrement_poissonCenteredGrid hN Z mZ hMono hInc hJ' hJ
  have he : |((j+1:ℤ):ℝ)-(j:ℝ)| = 1 := by
    rw [Int.cast_add,Int.cast_one,add_sub_cancel_left,abs_one]
  rw [he,mul_one] at h
  obtain ⟨F,hF,hBound⟩ := h
  refine ⟨θ • F,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul θ F,hF] with ω h₁ h₂
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂]
    unfold poissonCenteredPolygonal linearInterpolate
    change θ*(poissonCenteredGrid N Z (j+1) ω-poissonCenteredGrid N Z j ω) =
      poissonCenteredGrid N Z j ω+θ*(poissonCenteredGrid N Z (j+1) ω-poissonCenteredGrid N Z j ω)-
        poissonCenteredGrid N Z j ω
    ring
  · rw [norm_smul,Real.norm_of_nonneg hθ]
    exact (mul_le_mul_of_nonneg_left hBound hθ).trans (mul_le_of_le_one_left (by positivity) hθ₁)

end HalfSpaceKPZ
