module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEntranceLink
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenEntrance
public import HalfSpaceKPZ.Polymer.BrownianTodaRankTwoFactorization

/-! # Exact small-time centering of the actual width-three and lower rows -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The width-three actual entrance deviation from its deterministic
clock scales. -/
@[expose] def oyRankThreeActualEntranceDeviation (f : ℕ → C(ℝ,ℝ)) (t : ℝ) (i : Fin 3) : ℝ :=
  oyRankedLogPartition 2 1 f i t-oyRankThreeEntranceTop t 0 i

theorem oyRankThreeActualEntrance_eq (f : ℕ → C(ℝ,ℝ)) (t : ℝ) :
    (fun i : Fin 3 ↦ oyRankedLogPartition 2 1 f i t) =
      oyRankThreeEntranceTop t (oyRankThreeActualEntranceDeviation f t) := by
  funext i
  fin_cases i <;> norm_num [oyRankThreeActualEntranceDeviation,oyRankThreeEntranceTop]

/-- The actual upper profile has a centered perturbation tending to
zero at the narrow-wedge entrance. -/
theorem tendsto_oyRankThreeActualEntranceDeviation (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0) :
    Tendsto (oyRankThreeActualEntranceDeviation f) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_oyRankedLogPartition_sub_log_entrance 2 i f h₀
  have h' := h.sub (show Tendsto (fun _ : ℝ ↦ oyRankedLogPartition 2 1 oyEntranceZeroDrivers i 1)
      (𝓝[>] 0) (𝓝 (oyRankedLogPartition 2 1 oyEntranceZeroDrivers i 1)) from tendsto_const_nhds)
  rw [sub_self] at h'
  change Tendsto (fun t ↦ oyRankThreeActualEntranceDeviation f t i) (𝓝[>] 0) (𝓝 (0:ℝ))
  convert h' using 1
  funext t
  rw [oyEntranceOffset_rankThree]
  fin_cases i <;> simp only [oyRankThreeActualEntranceDeviation,oyRankThreeEntranceTop,Pi.zero_apply] <;> norm_num <;> ring

/-- The lower row's two coordinates also have vanishing centered
entrance deviations. -/
theorem tendsto_oyRankTwoActualEntranceDeviation (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0) :
    Tendsto (fun t ↦ fun i : Fin 2 ↦ oyRankedLogPartition 1 1 f i t-(![log t,-log t] : Fin 2 → ℝ) i)
      (𝓝[>] 0) (𝓝 (0 : Fin 2 → ℝ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_oyRankedLogPartition_sub_log_entrance 1 i f h₀
  rw [oyEntranceOffset_rankTwo] at h
  change Tendsto (fun t ↦ oyRankedLogPartition 1 1 f i t-(![log t,-log t] : Fin 2 → ℝ) i)
    (𝓝[>] 0) (𝓝 (0:ℝ))
  convert h using 1
  funext t
  fin_cases i <;> norm_num

/-- The lower finite-start carrier's relative coordinate tends to
negative infinity, while its center tends to zero. -/
theorem tendsto_oyRankTwoActualEntranceCenter_relative (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0) :
    Tendsto (fun t ↦ brownianTodaRankTwoCenter (fun i ↦ oyRankedLogPartition 1 1 f i t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t ↦ brownianTodaRankTwoRelative (fun i ↦ oyRankedLogPartition 1 1 f i t)) (𝓝[>] 0) atBot := by
  let D (i : Fin 2) (t : ℝ) := oyRankedLogPartition 1 1 f i t-(![log t,-log t] : Fin 2 → ℝ) i
  have h (i : Fin 2) : Tendsto (D i) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_oyRankTwoActualEntranceDeviation f h₀) i
  constructor
  · have hZ := ((h 0).add (h 1)).div_const 2
    simp only [zero_add,zero_div] at hZ
    convert hZ using 1
    funext t
    change (oyRankedLogPartition 1 1 f 0 t+oyRankedLogPartition 1 1 f 1 t)/2 = (D 0 t+D 1 t)/2
    norm_num [D]
  · have hZ := ((h 0).sub (h 1)).div_const 2
    simp only [sub_self,zero_div] at hZ
    have hLog := tendsto_log_nhdsGT_zero
    have hAdd := hLog.atBot_add hZ
    convert hAdd using 1
    funext t
    change (oyRankedLogPartition 1 1 f 0 t-oyRankedLogPartition 1 1 f 1 t)/2 = log t+(D 0 t-D 1 t)/2
    norm_num [D]
    ring

/-- Given an actual width-three upper row, the branching sample's
centered hidden offsets converge in probability to zero. -/
theorem tendsto_oyRankThreeActualHiddenTriangle_tail (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun t ↦ ((oyRankThreeHiddenTriangle (fun i ↦ oyRankedLogPartition 2 1 f i t)).map
      (oyRankThreeTriangleOffsets t)).real {p : OYRankThreeHiddenOffsets | ε ≤ ‖p‖}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨η,C,κ,hη,_,hκ,hBound⟩ := exists_oyRankThreeHiddenTriangle_tail_bound ε hε
  have hExp : Tendsto (fun t : ℝ ↦ C*exp (-κ/t)) (𝓝[>] 0) (𝓝 0) := by
    have hInv := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ)
    have h := (tendsto_exp_atBot.comp hInv).const_mul C
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  have hNear : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖oyRankThreeActualEntranceDeviation f t‖ < η := by
    have h := (tendsto_oyRankThreeActualEntranceDeviation f h₀).norm
    rw [norm_zero] at h
    exact h (Iio_mem_nhds hη)
  filter_upwards [hNear,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t hdev ht ht'
  rw [oyRankThreeActualEntrance_eq f t]
  exact hBound t ⟨ht,ht'⟩ _ hdev.le

/-- Given the actual two-line row, its sampled one-line hidden value
also converges in probability to zero. -/
theorem tendsto_oyRankTwoActualHidden_tail (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun t ↦ (oyGiventalRankHiddenKernel 0 (fun i ↦ oyRankedLogPartition 1 1 f i t)).real
      {p : Fin 1 → ℝ | ε ≤ |p 0|}) (𝓝[>] 0) (𝓝 0) := by
  let y (t : ℝ) (i : Fin 2) := oyRankedLogPartition 1 1 f i t
  let c (t : ℝ) := brownianTodaRankTwoCenter (y t)
  let x (t : ℝ) := brownianTodaRankTwoRelative (y t)
  have hcx := tendsto_oyRankTwoActualEntranceCenter_relative f h₀
  have hUpper := (tendsto_oyRankTwoHiddenKernel_entrance_tail (ε/2) (half_pos hε)).comp hcx.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  have hNear : ∀ᶠ t in 𝓝[>] (0:ℝ), |c t| < ε/2 := by
    have h := hcx.1.norm
    rw [norm_zero] at h
    exact h (Iio_mem_nhds (half_pos hε))
  filter_upwards [hNear] with t ht
  have hY : oyGiventalTwoLineRow (c t) (x t) = y t := by
    funext i
    fin_cases i
    · change (y t 0+y t 1)/2+(y t 0-y t 1)/2 = y t 0
      ring
    · change (y t 0+y t 1)/2-(y t 0-y t 1)/2 = y t 1
      ring
  have hK := map_oyRankTwoHiddenKernel_eq_givental (c t) (x t)
  rw [hY] at hK
  let s (v : ℝ) (_ : Fin 1) := c t+v
  let A : Set (Fin 1 → ℝ) := {p | ε ≤ |p 0|}
  let B : Set ℝ := {v | ε/2 ≤ |v|}
  have ms : Measurable s := Measurable.of_eval fun _ ↦ measurable_id.const_add _
  have mA : MeasurableSet A := measurableSet_le measurable_const
    ((continuous_abs : Continuous (fun x : ℝ ↦ |x|)).measurable.comp (measurable_pi_apply (0 : Fin 1)))
  have hSub : s ⁻¹' A ⊆ B := by
    intro v hv
    change ε ≤ |c t+v| at hv
    change ε/2 ≤ |v|
    linarith [abs_add_le (c t) v]
  change (oyGiventalRankHiddenKernel 0 (y t)).real A ≤ (oyRankTwoHiddenKernel (x t)).real B
  rw [← hK]
  change ((oyRankTwoHiddenKernel (x t)).map s).real A ≤ _
  rw [Measure.real,Measure.map_apply ms mA]
  let _ := isMarkovKernel_oyRankTwoHiddenKernel
  exact measureReal_mono hSub

end HalfSpaceKPZ.Polymer
