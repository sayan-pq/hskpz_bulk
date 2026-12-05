module

public import HalfSpaceKPZ.Polymer.OConnellYorJumpHistoryWeight
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryOverlap
public import HalfSpaceKPZ.Polymer.OConnellYorJumpHistoryRate

/-! # Exact common-noise chaos of annealed-normalized multipath partitions -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} (a b : OYParticleConfiguration m)

/-- The original line strip occupied by a particle during a holding interval. -/
@[expose] def oyJumpHistoryStrips (L : ℕ) (p : OYJumpHistory a b) : Fin (p.length+1) → Fin m → ℕ :=
  fun j i ↦ L-(p.states j).level i

theorem injective_oyJumpHistoryStrips (L : ℕ) (hL : ∀ i, b.level i ≤ L)
    (p : OYJumpHistory a b) (j : Fin (p.length+1)) : Function.Injective (oyJumpHistoryStrips a b L p j) := by
  intro i i' h
  have hi := (p.states_level_le j i).trans (hL i)
  have hi' := (p.states_level_le j i').trans (hL i')
  apply (p.states j).strictMono.injective
  unfold oyJumpHistoryStrips at h
  omega

private theorem isFiniteMeasure_oyJumpSimplex_restrict (k : ℕ) (s t : ℝ) :
    IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (oyJumpSimplex k s t)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  have hSub : oyJumpSimplex k s t ⊆ Set.pi univ (fun _ ↦ Icc s t) :=
    fun u hu i _ ↦ Ioo_subset_Icc_self (hu.2 i)
  exact (measure_mono hSub).trans_lt (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc).measure_lt_top

/-- The Bochner Wick mixture over the exact finite nonintersecting histories. -/
@[expose] def oyNonintersectingWickPartitionL2 (β : ℝ) (L : ℕ) (s t : ℝ) : Lp ℝ 2 whiteNoiseLaw :=
  (oyNonintersectingClockVolume a b L s t)⁻¹ • ∑ p : OYJumpHistory a b,
    ∫ u in oyJumpSimplex p.length s t,
      whiteNoiseWickExpL2 (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u))

/-- The normalized actual multipath O’Connell–Yor partition is the common
white-noise Wick mixture with its exact Gaussian annealing factor. -/
theorem ae_oyNonintersectingWickPartitionL2_eq_normalized (β : ℝ) (L : ℕ)
    (hL : ∀ i, b.level i ≤ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ⇑(oyNonintersectingWickPartitionL2 a b β L s t) =ᵐ[whiteNoiseLaw] fun ω ↦
      oyNonintersectingLinePartition β (oyBrownianLines (oyWhiteNoiseSample ω)) L a b s t /
        (exp (β^2*((m:ℝ)*(t-s))/2)*oyNonintersectingClockVolume a b L s t) := by
  let W (p : OYJumpHistory a b) : Lp ℝ 2 whiteNoiseLaw :=
    ∫ u in oyJumpSimplex p.length s t,
      whiteNoiseWickExpL2 (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u))
  let C := β^2*((m:ℝ)*(t-s))/2
  let N := oyNonintersectingClockVolume a b L s t
  have hW (p : OYJumpHistory a b) : ⇑(W p) =ᵐ[whiteNoiseLaw] fun ω ↦
      oyJumpHistoryPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) L p s t / exp C := by
    let ν := (volume : Measure (Fin p.length → ℝ)).restrict (oyJumpSimplex p.length s t)
    let : IsFiniteMeasure ν := isFiniteMeasure_oyJumpSimplex_restrict p.length s t
    have hν : ∀ᵐ u ∂ν, u ∈ oyJumpSimplex p.length s t :=
      ae_restrict_mem (isOpen_oyJumpSimplex p.length s t).measurableSet
    have h := ae_integral_oyHistoryWickWeight_eq_brownian β (oyJumpHistoryStrips a b L p)
      (injective_oyJumpHistoryStrips a b L hL p) hs hst ν hν
    refine h.trans (ae_of_all _ fun ω ↦ ?_)
    unfold oyJumpHistoryPartition oyJumpHistoryWeight
    apply congrArg (fun z : ℝ ↦ z / exp C)
    apply integral_congr_ae
    apply ae_of_all
    intro u
    dsimp only [oyHistoryPathWeight,oyJumpHistoryEnergy]
    rw [Fintype.sum_prod_type]
    rfl
  change ⇑(N⁻¹ • ∑ p, W p) =ᵐ[whiteNoiseLaw] _
  filter_upwards [Lp.coeFn_smul N⁻¹ (∑ p, W p),
    Lp.coeFn_fun_finsetSum Finset.univ W,ae_all_iff.mpr hW] with ω hScale hSum hEach
  rw [hScale,Pi.smul_apply,smul_eq_mul,hSum,
    oyNonintersectingLinePartition_eq_sum_history _ _ _ _ _ hst.le]
  change N⁻¹ * (∑ p, (W p) ω) =
    (∑ p : OYJumpHistory a b, oyJumpHistoryPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) L p s t) /
      (exp C*N)
  simp_rw [hEach,div_eq_mul_inv,← Finset.sum_mul,mul_inv]
  ring

/-- Every chaos coefficient is the exact average of its ordered tensor
test over the admissible multipath histories. -/
theorem orderedWienerCoefficient_oyNonintersectingWickPartitionL2 (β : ℝ) (L n : ℕ)
    (hL : ∀ i, b.level i ≤ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    orderedWienerCoefficient n (oyNonintersectingWickPartitionL2 a b β L s t) =
      (oyNonintersectingClockVolume a b L s t)⁻¹ • ∑ p : OYJumpHistory a b,
        ∫ u in oyJumpSimplex p.length s t,
          orderedWickTest (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u)) n := by
  unfold oyNonintersectingWickPartitionL2
  rw [map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  let ν := (volume : Measure (Fin p.length → ℝ)).restrict (oyJumpSimplex p.length s t)
  let : IsFiniteMeasure ν := isFiniteMeasure_oyJumpSimplex_restrict p.length s t
  have hν : ∀ᵐ u ∂ν, u ∈ oyJumpSimplex p.length s t :=
    ae_restrict_mem (isOpen_oyJumpSimplex p.length s t).measurableSet
  exact orderedWienerCoefficient_integral_whiteNoiseWickExpL2
    (integrable_oyHistoryWickWeight β (oyJumpHistoryStrips a b L p)
      (injective_oyJumpHistoryStrips a b L hL p) hs hst ν hν) n

end HalfSpaceKPZ.Polymer
