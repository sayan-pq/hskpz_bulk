module

public import HalfSpaceKPZ.Polymer.StationarySourceMoments
public import HalfSpaceKPZ.Polymer.PolymerWindowLimit

/-! # Intermediate disorder after omitting the starting weight -/

public section

open Filter MeasureTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Omitting the independent starting weight and inserting the bulk
normalization preserves the joint limit at all strictly interior sources. -/
theorem tendstoInDistribution_robinAfterStart_joint {J : Type*} [Fintype J]
    (α : ℝ) {s t : ℝ} (hst : s < t) (x y : J → ℝ≥0) (hx : ∀ j, 0 < x j) :
    TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun j ↦
      normalizedRobinPartitionAfterStart N α (approximateEvenSite N ((x j : ℝ),s))
        (approximateEvenSite N ((y j : ℝ),t)) ω)) atTop
      (fun ω ↦ WithLp.toLp 2 (fun j ↦ robinSHEKernel α s t (x j) (y j) hst ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let p (j : J) (N : ℕ) := approximateEvenSite N ((x j : ℝ),s)
  let q (j : J) (N : ℕ) := approximateEvenSite N ((y j : ℝ),t)
  have hp (j : J) (N : ℕ) : 0 ≤ position (p j N) := position_approximateEvenSite_nonneg N (x j).property
  have hq (j : J) (N : ℕ) : 0 ≤ position (q j N) := position_approximateEvenSite_nonneg N (y j).property
  let d (j : J) : WalkLimitInput :=
    ⟨.reflected,α,p j,q j,((x j : ℝ),s),((y j : ℝ),t),hst,
      tendsto_scaled_approximateEvenSite _,tendsto_scaled_approximateEvenSite _,Or.inr (x j).property,
      Or.inr (y j).property,Eventually.of_forall fun N ↦ ⟨Or.inr (hp j N),Or.inr (hq j N)⟩⟩
  let A (N : ℕ) (ω : Environment) := WithLp.toLp 2 (fun j ↦
    normalizedLogGammaPartition N .reflected α (p j N) (q j N) ω)
  let B (N : ℕ) (ω : Environment) := WithLp.toLp 2 (fun j ↦
    normalizedRobinPartitionAfterStart N α (p j N) (q j N) ω)
  have hA : TendstoInDistribution A atTop
      (fun ω ↦ WithLp.toLp 2 (fun j ↦ robinSHEKernel α s t (x j) (y j) hst ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
    refine (tendstoInDistribution_jointLogGammaPolymer d).congr
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun ω ↦ ?_)
    apply congrArg (WithLp.toLp 2)
    funext j
    rw [(d j).she_reflected rfl (x j).property (y j).property]
    rfl
  have hB (N : ℕ) : AEMeasurable (B N) (environmentLaw (latticeTheta N)) :=
    ((MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp <|
      Measurable.of_eval fun j ↦ measurable_normalizedRobinPartitionAfterStart N α (p j N) (q j N)).aemeasurable
  have hpos (j : J) : ∀ᶠ N in atTop, 0 < position (p j N) := by
    have hh := (continuous_fst.tendsto ((x j : ℝ),s)).comp
      (tendsto_scaled_approximateEvenSite ((x j : ℝ),s))
    have hx' : 0 < (x j : ℝ) := hx j
    filter_upwards [hh.eventually_const_lt hx'] with N hN
    change 0 < (position (p j N) : ℝ) / sqrt (N : ℝ) at hN
    rw [div_eq_mul_inv] at hN
    exact_mod_cast (pos_of_mul_pos_left hN (inv_nonneg.mpr (sqrt_nonneg _)))
  obtain ⟨C,hC,hK⟩ := eventually_robinPartition_afterStart_moments α
    (show 0 < (t-s)/2 by linarith) (show 0 < t-s+1 by linarith)
  obtain ⟨_,_,hP⟩ := normalizedLogGammaPartition_moments_uniform α
    (show 0 < (t-s)/2 by linarith) (show 0 < t-s+1 by linarith)
  have hdata : ∀ᶠ N : ℕ in atTop, ∀ j, let μ := environmentLaw (latticeTheta N)
      let Z := normalizedLogGammaPartition N .reflected α (p j N) (q j N)
      let U := normalizedRobinPartitionAfterStart N α (p j N) (q j N)
      Integrable (fun ω ↦ (U ω-Z ω)^2) μ ∧
      (∫ ω, (U ω-Z ω)^2 ∂μ) ≤ C/(2*sqrt (N : ℝ)-1) := by
    filter_upwards [hK,hP,eventually_rounded_duration_window hst,eventually_all.mpr hpos] with N hk hpn hd hp'
    intro j μ Z U
    obtain ⟨h₁,h₂,h₃⟩ := hd (x j).val (y j).val
    obtain ⟨hu,_,he⟩ := hk (p j N) (q j N) h₁ h₂ h₃ (hp j N) (hq j N)
    have hz := (hpn .reflected (p j N) (q j N) h₁ h₂ h₃ (fun _ ↦ ⟨hp j N,hq j N⟩)).1
    have hUp : MemLp U 2 μ := (memLp_two_iff_integrable_sq
      (measurable_normalizedRobinPartitionAfterStart N α (p j N) (q j N)).aestronglyMeasurable).mpr hu
    have hZp : MemLp Z 2 μ := (memLp_two_iff_integrable_sq_norm
      (measurable_normalizedLogGammaPartition N .reflected α (p j N) (q j N)).aestronglyMeasurable).mpr hz
    have hswap (ω : Environment) : (U ω-Z ω)^2 = (Z ω-U ω)^2 := by ring
    exact ⟨(hUp.sub hZp).integrable_sq, by simpa only [hswap] using he (hp' j)⟩
  have hsq (N : ℕ) (ω : Environment) : ‖B N ω-A N ω‖^2 =
      ∑ j, (normalizedRobinPartitionAfterStart N α (p j N) (q j N) ω -
        normalizedLogGammaPartition N .reflected α (p j N) (q j N) ω)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs,sq_abs]
    rfl
  refine tendstoInDistribution_of_integral_sq_norm_sub (Y := B) hA hB ?_ ?_
  · filter_upwards [hdata] with N hN
    simp_rw [hsq]
    exact integrable_finsetSum _ fun j _ ↦ (hN j).1
  · have hs := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hu : Tendsto (fun N : ℕ ↦ 2*sqrt (N : ℝ)-1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [hs.eventually_ge_atTop ((b+1)/2)] with N hN
      change (b+1)/2 ≤ sqrt (N : ℝ) at hN
      linarith
    have hz := hu.const_div_atTop ((Fintype.card J : ℝ) * C)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) ?_ hz
    filter_upwards [hdata] with N hN
    simp_rw [hsq]
    rw [integral_finsetSum _ (fun j _ ↦ (hN j).1)]
    calc
      _ ≤ ∑ _ : J, C/(2*sqrt (N : ℝ)-1) := Finset.sum_le_sum fun j _ ↦ (hN j).2
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_assoc]

end HalfSpaceKPZ.Polymer
