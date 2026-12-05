module

public import HalfSpaceKPZ.Polymer.OConnellYorEntranceBounds
public import HalfSpaceKPZ.Polymer.OConnellYorWickChaos
public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import HalfSpaceKPZ.Probability.PositivityUpgrade

/-! # The exact annealed Beta clock at a fixed O'Connell–Yor line entrance -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem inner_oyWickPathTest_disjointLines (β : ℝ) (base k l : ℕ)
    (u : Fin (l+2) → ℝ) (v : Fin (k+2) → ℝ) :
    ⟪oyWickPathTest β (base+k+1) l u,oyWickPathTest β base k v⟫_ℝ = 0 := by
  unfold oyWickPathTest
  simp only [real_inner_smul_left,real_inner_smul_right,sum_inner,inner_sum,
    inner_sub_left,inner_sub_right]
  have hCross (i : Fin (l+1)) (j : Fin (k+1)) (a b : ℝ) :
      ⟪oyStripIncrementTest (base+k+1+(l-i.val)) 0 a,
        oyStripIncrementTest (base+(k-j.val)) 0 b⟫_ℝ = 0 :=
    inner_oyStripIncrementTest_of_ne (by omega) _ _ _ _
  simp only [hCross,sub_zero,sum_const_zero,mul_zero]

/-- The normalized Wick partitions of two disjoint contiguous line blocks
have product expectation one on the common white noise. -/
theorem inner_oyWickPartitionL2_disjointLines (β : ℝ) (base k l : ℕ) {s u t : ℝ}
    (hs : 0 ≤ s) (hsu : s < u) (hut : u < t) :
    ⟪oyWickPartitionL2 β (base+k+1) l s u,oyWickPartitionL2 β base k u t⟫_ℝ = 1 := by
  have := isProbabilityMeasure_oyJumpLaw l hsu
  have := isProbabilityMeasure_oyJumpLaw k hut
  unfold oyWickPartitionL2
  rw [inner_integral_whiteNoiseWickExpL2 (integrable_oyWickMixture β (base+k+1) l hs hsu)
    (integrable_oyWickMixture β base k (hs.trans hsu.le) hut)]
  simp only [inner_oyWickPathTest_disjointLines,exp_zero,integral_const,
    probReal_univ,smul_eq_mul,one_mul]

private theorem oyLineEntranceBlock_annealed (β : ℝ) (base k l : ℕ) {s u t : ℝ}
    (hs : 0 ≤ s) (hsu : s < u) (hut : u < t) :
    let H (ω : NoiseTests → ℝ) :=
      oyPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) (base+k+1) l s u *
      oyPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) base k u t
    Integrable H whiteNoiseLaw ∧ (∫ ω,H ω ∂whiteNoiseLaw) =
      exp ((t-s)*β^2/2)*(((u-s)^l/(l.factorial:ℝ))*((t-u)^k/(k.factorial:ℝ))) := by
  dsimp only
  let A := exp ((u-s)*β^2/2)*((u-s)^l/(l.factorial:ℝ))
  let B := exp ((t-u)*β^2/2)*((t-u)^k/(k.factorial:ℝ))
  let X := oyWickPartitionL2 β (base+k+1) l s u
  let Y := oyWickPartitionL2 β base k u t
  have hA : 0 < A := by unfold A; positivity [sub_pos.mpr hsu]
  have hB : 0 < B := by unfold B; positivity [sub_pos.mpr hut]
  have hXY : Integrable (fun ω ↦ X ω*Y ω) whiteNoiseLaw := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) X Y
  have hAE :
      (fun ω ↦ A*B*(X ω*Y ω)) =ᵐ[whiteNoiseLaw]
      fun ω ↦ oyPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) (base+k+1) l s u *
        oyPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) base k u t := by
    filter_upwards [ae_oyWickPartitionL2_eq_normalized β (base+k+1) l hs hsu,
      ae_oyWickPartitionL2_eq_normalized β base k (hs.trans hsu.le) hut] with ω hX hY
    change X ω = _ / A at hX
    change Y ω = _ / B at hY
    rw [hX,hY]
    field_simp [hA.ne',hB.ne']
  refine ⟨(hXY.const_mul _).congr hAE,?_⟩
  rw [← integral_congr_ae hAE,integral_const_mul]
  have hInner : (∫ ω, X ω*Y ω ∂whiteNoiseLaw) = 1 := by
    simpa only [L2.inner_def,Real.inner_apply,mul_comm] using inner_oyWickPartitionL2_disjointLines β base k l hs hsu hut
  rw [hInner,mul_one]
  unfold A B
  rw [mul_mul_mul_comm,← exp_add]
  congr 2
  ring

/-- The annealed deterministic normalization of a single Brownian path
partition with the stated number of jumps. -/
@[expose] def oyLineEntranceAnnealedNormalizer (β : ℝ) (k l : ℕ) (s t : ℝ) : ℝ :=
  exp ((t-s)*β^2/2)*((t-s)^(k+1+l)/((k+1+l).factorial:ℝ))

/-- Brownian entrance mass numerator divided by the deterministic
annealed partition normalization. -/
@[expose] def oyNormalizedLineEntranceWeight
    (β : ℝ) (base k l : ℕ) (s t : ℝ) (U : Set ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  (∫ u in Ioo s t ∩ U, oyPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) (base+k+1) l s u *
    oyPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) base k u t) /
    oyLineEntranceAnnealedNormalizer β k l s t

/-- Density of the deterministic ordered jump clock at the crossing from
the upper block to the lower block. -/
@[expose] def oyLineEntranceClockDensity (k l : ℕ) (s t u : ℝ) : ℝ :=
  (((u-s)^l/(l.factorial:ℝ))*((t-u)^k/(k.factorial:ℝ))) /
    ((t-s)^(k+1+l)/((k+1+l).factorial:ℝ))

/-- The annealed normalized entrance mass is exactly the reference jump
clock probability of the same measurable time set. -/
theorem integral_oyNormalizedLineEntranceWeight (β : ℝ) (base k l : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (U : Set ℝ) (hU : MeasurableSet U) :
    Integrable (oyNormalizedLineEntranceWeight β base k l s t U) whiteNoiseLaw ∧
      (∫ ω, oyNormalizedLineEntranceWeight β base k l s t U ω ∂whiteNoiseLaw) =
      ∫ u in Ioo s t ∩ U, oyLineEntranceClockDensity k l s t u := by
  let V := Ioo s t ∩ U
  let ν : Measure ℝ := volume.restrict V
  let f (ω : NoiseTests → ℝ) := oyBrownianLines (oyWhiteNoiseSample ω)
  let H (p : ℝ × (NoiseTests → ℝ)) :=
    oyPartition β (f p.2) (base+k+1) l s p.1 * oyPartition β (f p.2) base k p.1 t
  let G (u : ℝ) := exp ((t-s)*β^2/2)*(((u-s)^l/(l.factorial:ℝ))*((t-u)^k/(k.factorial:ℝ)))
  have hFm : Measurable f := measurable_oyBrownianLines.comp measurable_oyWhiteNoiseSample
  have hMeas : Measurable H := by
    unfold H
    apply Measurable.mul
    · exact (continuous_oyPartition (base+k+1) l).measurable.comp
        (measurable_const.prodMk ((hFm.comp measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst)))
    · exact (continuous_oyPartition base k).measurable.comp
        (measurable_const.prodMk ((hFm.comp measurable_snd).prodMk
          (measurable_fst.prodMk measurable_const)))
  have hG : Integrable G ν := by
    have hc : Continuous G := by unfold G; fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := s) (b := t))).mono_set
      (inter_subset_left.trans Ioo_subset_Icc_self)
  have hSections : ∀ᵐ u ∂ν, Integrable (fun ω ↦ H (u,ω)) whiteNoiseLaw ∧
      (∫ ω, H (u,ω) ∂whiteNoiseLaw) = G u := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo.inter hU)] with u hu
    exact oyLineEntranceBlock_annealed β base k l hs hu.1.1 hu.1.2
  have hInt : Integrable H (ν.prod whiteNoiseLaw) := by
    apply (integrable_prod_iff hMeas.aestronglyMeasurable).mpr
    refine ⟨hSections.mono (fun _ h ↦ h.1),hG.congr ?_⟩
    filter_upwards [hSections] with u hu
    exact hu.2.symm.trans (integral_congr_ae (ae_of_all _ fun ω ↦
      (Real.norm_of_nonneg (mul_nonneg (oyPartition_nonneg β (f ω) (base+k+1) l s u)
        (oyPartition_nonneg β (f ω) base k u t))).symm))
  let A := oyLineEntranceAnnealedNormalizer β k l s t
  have hA : 0 < A := by unfold A oyLineEntranceAnnealedNormalizer; positivity [sub_pos.mpr hst]
  change Integrable (fun ω ↦ (∫ u,H (u,ω) ∂ν)/A) whiteNoiseLaw ∧ _
  refine ⟨hInt.integral_prod_right.div_const A,?_⟩
  change (∫ ω,(∫ u,H (u,ω) ∂ν)/A ∂whiteNoiseLaw) = _
  rw [integral_div,← integral_prod_symm H hInt,integral_prod H hInt,integral_congr_ae (hSections.mono (fun _ h ↦ h.2)),
    ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ ?_
  unfold G A oyLineEntranceAnnealedNormalizer oyLineEntranceClockDensity
  dsimp only
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

/-- A tail of the reference clock and an inverse moment of the normalized
path partition bound the probability of a large quenched entrance mass. -/
theorem measure_oyLineEntranceMass_ge_le (β : ℝ) (base k l : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (U : Set ℝ) (hU : MeasurableSet U)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    whiteNoiseLaw {ω | δ ≤ oyLineEntranceMass β (oyBrownianLines (oyWhiteNoiseSample ω))
        base k l s t U} ≤
      inversePowerMoment whiteNoiseLaw 1 (oyWickPartitionL2 β base (k+1+l) s t) * ENNReal.ofReal ρ +
      ENNReal.ofReal (∫ u in Ioo s t ∩ U, oyLineEntranceClockDensity k l s t u) /
        ENNReal.ofReal (δ*ρ) := by
  let Z := oyWickPartitionL2 β base (k+1+l) s t
  let Y := oyNormalizedLineEntranceWeight β base k l s t U
  let Q (ω : NoiseTests → ℝ) := oyLineEntranceMass β (oyBrownianLines (oyWhiteNoiseSample ω))
    base k l s t U
  have hI := integral_oyNormalizedLineEntranceWeight β base k l hs hst U hU
  have hYnonneg : 0 ≤ᵐ[whiteNoiseLaw] Y := by
    refine ae_of_all _ fun ω ↦ div_nonneg (integral_nonneg ?_) ?_
    · exact fun u ↦ mul_nonneg (oyPartition_nonneg ..) (oyPartition_nonneg ..)
    · unfold oyLineEntranceAnnealedNormalizer
      positivity [sub_pos.mpr hst]
  have hSmall : whiteNoiseLaw {ω | Z ω ≤ ρ} ≤
      inversePowerMoment whiteNoiseLaw 1 Z * ENNReal.ofReal ρ := by
    simpa only [Nat.cast_one,pow_one] using
      measure_le_of_inversePowerMoment (Lp.aestronglyMeasurable Z).aemeasurable 1 hρ
  have hLarge : whiteNoiseLaw {ω | δ*ρ ≤ Y ω} ≤
      ENNReal.ofReal (∫ u in Ioo s t ∩ U, oyLineEntranceClockDensity k l s t u) / ENNReal.ofReal (δ*ρ) := by
    refine (measure_mono (t := {ω | ENNReal.ofReal (δ*ρ) ≤ ENNReal.ofReal (Y ω)})
      (fun _ hw ↦ ENNReal.ofReal_le_ofReal hw)).trans ?_
    refine (meas_ge_le_lintegral_div hI.1.aemeasurable.ennreal_ofReal
      (by positivity [mul_pos hδ hρ]) ENNReal.ofReal_ne_top).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hI.1 hYnonneg,hI.2]
  have hRatio : Q =ᵐ[whiteNoiseLaw] fun ω ↦ Y ω / Z ω := by
    filter_upwards [ae_oyWickPartitionL2_eq_normalized β base (k+1+l) hs hst] with ω hw
    have hA : 0 < oyLineEntranceAnnealedNormalizer β k l s t := by
      unfold oyLineEntranceAnnealedNormalizer
      positivity [sub_pos.mpr hst]
    change Z ω = _ / oyLineEntranceAnnealedNormalizer β k l s t at hw
    rw [hw]
    unfold Q Y oyLineEntranceMass oyNormalizedLineEntranceWeight
    field_simp [hA.ne']
  have hContain : whiteNoiseLaw {ω | δ ≤ Q ω} ≤
      whiteNoiseLaw ({ω | Z ω ≤ ρ} ∪ {ω | δ*ρ ≤ Y ω}) := by
    apply measure_mono_ae
    filter_upwards [hRatio] with ω hw hQ
    by_cases hZ : Z ω ≤ ρ
    · exact Or.inl hZ
    · have hZ' := lt_of_not_ge hZ
      change δ ≤ Q ω at hQ
      rw [hw] at hQ
      exact Or.inr ((mul_le_mul_of_nonneg_left hZ'.le hδ.le).trans
        ((le_div_iff₀ (hρ.trans hZ')).mp hQ))
  exact hContain.trans ((measure_union_le _ _).trans (add_le_add hSmall hLarge))

/-- A small complementary reference clock probability gives a retained
quenched entrance mass of at least `1-δ` with the stated probability. -/
theorem measure_oyLineEntranceMass_le_one_sub_le (β : ℝ) (base k l : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (U : Set ℝ) (hU : MeasurableSet U)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    whiteNoiseLaw {ω | oyLineEntranceMass β (oyBrownianLines (oyWhiteNoiseSample ω))
        base k l s t U ≤ 1-δ} ≤
      inversePowerMoment whiteNoiseLaw 1 (oyWickPartitionL2 β base (k+1+l) s t) * ENNReal.ofReal ρ +
      ENNReal.ofReal (∫ u in Ioo s t ∩ Uᶜ, oyLineEntranceClockDensity k l s t u) /
        ENNReal.ofReal (δ*ρ) := by
  refine (measure_mono ?_).trans (measure_oyLineEntranceMass_ge_le β base k l hs hst Uᶜ hU.compl hδ hρ)
  intro ω hw
  have h := oyLineEntranceMass_add_compl β (oyBrownianLines (oyWhiteNoiseSample ω)) base k l hst U hU
  change oyLineEntranceMass β (oyBrownianLines (oyWhiteNoiseSample ω)) base k l s t U ≤ 1-δ at hw
  change δ ≤ oyLineEntranceMass β (oyBrownianLines (oyWhiteNoiseSample ω)) base k l s t Uᶜ
  linarith

end HalfSpaceKPZ.Polymer
