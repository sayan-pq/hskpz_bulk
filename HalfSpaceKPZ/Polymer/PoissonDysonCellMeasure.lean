module

public import HalfSpaceKPZ.Polymer.PoissonDysonCellLimit
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialMarginalSum
public import HalfSpaceKPZ.Polymer.PoissonDysonNormalization
import Mathlib.MeasureTheory.Function.Floor

/-! # Exact ceiling-cell volumes and the transformed Poisson endpoint measure -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Classical ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The rectangular spatial cell of an ordered endpoint. -/
@[expose] def poissonDysonEndpointCell {m : ℕ} (N : ℕ) (t : ℝ) (b : OYParticleConfiguration m) : Set (Fin m → ℝ) :=
  univ.pi (fun i ↦ oyPoissonSpatialCell N t (b.level i:ℤ))

private theorem measurableSet_poissonDysonEndpointCell {m : ℕ} (N : ℕ) (t : ℝ)
    (b : OYParticleConfiguration m) : MeasurableSet (poissonDysonEndpointCell N t b) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)

private theorem mem_poissonDysonEndpointCell {m : ℕ} {N : ℕ} (hN : 0<N) (t : ℝ)
    (b : OYParticleConfiguration m) (y : Fin m → ℝ) :
    y ∈ poissonDysonEndpointCell N t b ↔ ∀ i, oyPoissonSpatialGridRank N t (y i)=(b.level i:ℤ) := by
  simp only [poissonDysonEndpointCell,mem_univ_pi,mem_oyPoissonSpatialCell_iff hN]

/-- The volume of a full rank-`m` ceiling cell is the `m`th power of
the scalar mesh width. -/
theorem volume_poissonDysonEndpointCell {m : ℕ} (N : ℕ) (t : ℝ) (b : OYParticleConfiguration m) :
    volume (poissonDysonEndpointCell N t b) = (ENNReal.ofReal (√(N:ℝ))⁻¹)^m := by
  rw [poissonDysonEndpointCell,volume_pi,Measure.pi_pi]
  simp_rw [volume_oyPoissonSpatialCell]
  simp

private theorem poissonDysonCellDensity_eq_tsum_atRate {m : ℕ} {N : ℕ} (hN : 0<N) (rate : ℝ≥0) (s t : ℝ)
    (a : OYParticleConfiguration m) (y : Fin m → ℝ) :
    poissonDysonCellDensityAtRate N rate s t a y = ∑' b : OYParticleConfiguration m,
      (poissonDysonEndpointCell N t b).indicator
        (fun _ ↦ ENNReal.ofReal ((√(N:ℝ))^m*oyPoissonDysonTransition rate (t-s) a b)) y := by
  let l (i : Fin m) := oyPoissonSpatialGridRank N t (y i)
  by_cases h : (∀ i, 0≤l i) ∧ StrictMono (fun i ↦ (l i).toNat)
  · let b : OYParticleConfiguration m := ⟨fun i ↦ (l i).toNat,h.2⟩
    have hMem : y ∈ poissonDysonEndpointCell N t b := (mem_poissonDysonEndpointCell hN t b y).mpr
      (fun i ↦ (Int.toNat_of_nonneg (h.1 i)).symm)
    rw [tsum_eq_single b,indicator_of_mem hMem]
    · unfold poissonDysonCellDensityAtRate
      rw [dite_eq_left h]
    · intro c hc
      apply indicator_of_notMem
      intro hC
      apply hc
      have hL := (mem_poissonDysonEndpointCell hN t c y).mp hC
      exact OYParticleConfiguration.ext (funext fun i ↦ by
        change c.level i = (l i).toNat
        have hi : l i=(c.level i:ℤ) := hL i
        rw [hi,Int.toNat_natCast])
  · unfold poissonDysonCellDensityAtRate
    rw [dite_eq_right h]
    symm
    have he (b : OYParticleConfiguration m) : y ∉ poissonDysonEndpointCell N t b := by
      intro hB
      have hL (i) : l i=(b.level i:ℤ) := (mem_poissonDysonEndpointCell hN t b y).mp hB i
      apply h
      refine ⟨fun i ↦ (hL i).symm ▸ Int.natCast_nonneg _,?_⟩
      intro i j hij
      change (l i).toNat < (l j).toNat
      rw [hL i,hL j,Int.toNat_natCast,Int.toNat_natCast]
      exact b.strictMono hij
    simp only [indicator_of_notMem (he _),tsum_zero]

private theorem countable_oyParticleConfiguration (m : ℕ) : Countable (OYParticleConfiguration m) :=
  Function.Injective.countable (f := OYParticleConfiguration.level) (fun _ _ h ↦ OYParticleConfiguration.ext h)

theorem measurable_poissonDysonCellDensity_atRate {m : ℕ} {N : ℕ} (hN : 0<N) (rate : ℝ≥0) (s t : ℝ)
    (a : OYParticleConfiguration m) : Measurable (poissonDysonCellDensityAtRate N rate s t a) := by
  have := countable_oyParticleConfiguration m
  rw [funext (poissonDysonCellDensity_eq_tsum_atRate hN rate s t a)]
  exact Measurable.tsum (fun b ↦ measurable_const.indicator (measurableSet_poissonDysonEndpointCell N t b))

/-- Send a point to the centered representative of its ceiling cell. -/
@[expose] def poissonDysonRound {m : ℕ} (N : ℕ) (t : ℝ) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ ((oyPoissonSpatialGridRank N t (y i):ℝ)-(N:ℝ)*t)/√(N:ℝ)

theorem measurable_poissonDysonRound {m : ℕ} (N : ℕ) (t : ℝ) :
    Measurable (poissonDysonRound (m:=m) N t) := by
  apply Measurable.of_eval
  intro i
  have hEval : Measurable (fun y : Fin m → ℝ ↦ y i) := measurable_pi_apply i
  have hRank : Measurable (fun y : Fin m → ℝ ↦ oyPoissonSpatialGridRank N t (y i)) := by
    unfold oyPoissonSpatialGridRank
    exact ((hEval.const_mul (√(N:ℝ))).const_add ((N:ℝ)*t)).ceil
  exact (((measurable_of_countable (fun k : ℤ ↦ (k:ℝ))).comp hRank).sub_const _).div_const _

/-- The ceiling representative differs from its point by at most the
scalar mesh width, coordinate by coordinate. -/
theorem abs_poissonDysonRound_sub_le {m : ℕ} {N : ℕ} (hN : 0<N) (t : ℝ) (y : Fin m → ℝ) (i : Fin m) :
    |poissonDysonRound N t y i-y i|≤(√(N:ℝ))⁻¹ := by
  rw [abs_sub_comm]
  exact abs_sub_oyPoissonSpatialGridRank_center_le hN t (y i)

/-- The actual discrete Dyson endpoint masses at their diffusive
spatial locations. -/
@[expose] def poissonDysonEndpointMeasure_atRate {m : ℕ} (N : ℕ) (rate : ℝ≥0) (s t : ℝ) (a : OYParticleConfiguration m) :
    Measure (Fin m → ℝ) :=
  Measure.sum (fun b : OYParticleConfiguration m ↦
    ENNReal.ofReal (oyPoissonDysonTransition rate (t-s) a b) • Measure.dirac (poissonDysonCenter N t b))

private theorem poissonDyson_volume_mul_atom {m : ℕ} {N : ℕ} (hN : 0<N) (rate : ℝ≥0) {s t : ℝ} (h : s≤t)
    (a b : OYParticleConfiguration m) :
    ENNReal.ofReal ((√(N:ℝ))^m*oyPoissonDysonTransition rate (t-s) a b) *
      volume (poissonDysonEndpointCell N t b) = ENNReal.ofReal (oyPoissonDysonTransition rate (t-s) a b) := by
  rw [volume_poissonDysonEndpointCell,← ENNReal.ofReal_pow (inv_nonneg.mpr (sqrt_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (oyPoissonDysonTransition_nonneg _ (sub_nonneg.mpr h) a b))]
  congr 1
  rw [mul_right_comm,← mul_pow,mul_inv_cancel₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne',one_pow,one_mul]

/-- Rounding the full-volume density back to its cell representative
recovers the exact transformed endpoint measure. -/
theorem map_poissonDysonCellDensity_round_atRate {m : ℕ} {N : ℕ} (hN : 0<N) (rate : ℝ≥0) {s t : ℝ} (hst : s≤t)
    (a : OYParticleConfiguration m) :
    (volume.withDensity (poissonDysonCellDensityAtRate N rate s t a)).map (poissonDysonRound N t) =
      poissonDysonEndpointMeasure_atRate N rate s t a := by
  have := countable_oyParticleConfiguration m
  ext A mA
  rw [Measure.map_apply (measurable_poissonDysonRound N t) mA,
    withDensity_apply _ (mA.preimage (measurable_poissonDysonRound N t)),
    poissonDysonEndpointMeasure_atRate,Measure.sum_apply _ mA]
  simp_rw [poissonDysonCellDensity_eq_tsum_atRate hN]
  rw [lintegral_tsum (fun b ↦ (measurable_const.indicator (measurableSet_poissonDysonEndpointCell N t b)).aemeasurable)]
  apply tsum_congr
  intro b
  let B := poissonDysonEndpointCell N t b
  let w := ENNReal.ofReal ((√(N:ℝ))^m*oyPoissonDysonTransition rate (t-s) a b)
  have hInside {y : Fin m → ℝ} (hy : y ∈ B) : poissonDysonRound N t y = poissonDysonCenter N t b := by
    funext i
    dsimp [poissonDysonRound,poissonDysonCenter]
    rw [(mem_poissonDysonEndpointCell hN t b y).mp hy i,Int.cast_natCast]
  change (∫⁻ y in poissonDysonRound N t ⁻¹' A, B.indicator (fun _ ↦ w) y) =
      (ENNReal.ofReal (oyPoissonDysonTransition rate (t-s) a b) • Measure.dirac (poissonDysonCenter N t b)) A
  rw [lintegral_indicator (measurableSet_poissonDysonEndpointCell N t b),lintegral_const,
    Measure.restrict_apply_univ,Measure.restrict_apply (measurableSet_poissonDysonEndpointCell N t b),
    smul_apply,smul_eq_mul]
  by_cases hb : poissonDysonCenter N t b ∈ A
  · have he : B ∩ poissonDysonRound N t ⁻¹' A = B := inter_eq_left.mpr (fun y hy ↦ by
      change poissonDysonRound N t y ∈ A
      simpa only [hInside hy] using hb)
    rw [he,Measure.dirac_apply_of_mem hb,mul_one]
    exact poissonDyson_volume_mul_atom hN rate hst a b
  · have he : B ∩ poissonDysonRound N t ⁻¹' A = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy ↦ hb (by
      have hY : poissonDysonRound N t y ∈ A := hy.2
      rwa [hInside hy.1] at hY))
    have hDir : Measure.dirac (poissonDysonCenter N t b) A = 0 := by
      rw [Measure.dirac_apply' _ mA,indicator_of_notMem hb]
    rw [show poissonDysonEndpointCell N t b ∩ poissonDysonRound N t ⁻¹' A = ∅ from he,
      measure_empty,hDir,mul_zero,mul_zero]

/-- The exact transformed discrete endpoint is a probability law. -/
theorem isProbabilityMeasure_poissonDysonEndpointMeasure_atRate {m : ℕ} (hm : 0<m) (N : ℕ) (rate : ℝ≥0)
    {s t : ℝ} (hst : s≤t) (a : OYParticleConfiguration m) :
    IsProbabilityMeasure (poissonDysonEndpointMeasure_atRate N rate s t a) := by
  constructor
  rw [poissonDysonEndpointMeasure_atRate,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
  exact tsum_ofReal_oyPoissonDysonTransition hm _ (sub_nonneg.mpr hst) a

/-- The transformed Poisson endpoint law in diffusive coordinates. -/
def poissonDysonEndpointLaw_atRate {m : ℕ} (hm : 0<m) (N : ℕ) (rate : ℝ≥0) {s t : ℝ} (hst : s≤t)
    (a : OYParticleConfiguration m) : ProbabilityMeasure (Fin m → ℝ) :=
  ⟨poissonDysonEndpointMeasure_atRate N rate s t a,isProbabilityMeasure_poissonDysonEndpointMeasure_atRate hm N rate hst a⟩

@[simp] theorem coe_poissonDysonEndpointLaw_atRate {m : ℕ} (hm : 0<m) (N : ℕ) (rate : ℝ≥0) {s t : ℝ}
    (hst : s≤t) (a : OYParticleConfiguration m) :
    (poissonDysonEndpointLaw_atRate hm N rate hst a : Measure (Fin m → ℝ)) = poissonDysonEndpointMeasure_atRate N rate s t a := by
  unfold poissonDysonEndpointLaw_atRate
  rfl

/-- Spreading the normalized endpoint law over cells preserves total mass. -/
theorem lintegral_poissonDysonCellDensity_atRate {m : ℕ} (hm : 0<m) {N : ℕ} (hN : 0<N) (rate : ℝ≥0)
    {s t : ℝ} (hst : s≤t) (a : OYParticleConfiguration m) :
    (∫⁻ y, poissonDysonCellDensityAtRate N rate s t a y)=1 := by
  have := isProbabilityMeasure_poissonDysonEndpointMeasure_atRate hm N rate hst a
  have h := congrArg (fun μ : Measure (Fin m → ℝ) ↦ μ univ) (map_poissonDysonCellDensity_round_atRate hN rate hst a)
  rw [Measure.map_apply (measurable_poissonDysonRound N t) MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,measure_univ] at h
  exact h

/-- The spread density has mass at most one. -/
theorem lintegral_poissonDysonCellDensity_le_one_atRate {m : ℕ} (hm : 0<m) {N : ℕ} (hN : 0<N) (rate : ℝ≥0)
    {s t : ℝ} (hst : s≤t) (a : OYParticleConfiguration m) :
    (∫⁻ y, poissonDysonCellDensityAtRate N rate s t a y)≤1 :=
  (lintegral_poissonDysonCellDensity_atRate hm hN rate hst a).le

/-- Discrete endpoint measure with the prescribed diffusive clock rate. -/
@[expose] def poissonDysonEndpointMeasure {m : ℕ} (N : ℕ) (s t : ℝ) (a : OYParticleConfiguration m) :
    Measure (Fin m → ℝ) := poissonDysonEndpointMeasure_atRate N (N:ℝ≥0) s t a

@[expose] def poissonDysonEndpointLaw {m : ℕ} (hm : 0<m) (N : ℕ) {s t : ℝ} (hst : s≤t)
    (a : OYParticleConfiguration m) : ProbabilityMeasure (Fin m → ℝ) :=
  poissonDysonEndpointLaw_atRate hm N (N:ℝ≥0) hst a

@[simp] theorem coe_poissonDysonEndpointLaw {m : ℕ} (hm : 0<m) (N : ℕ) {s t : ℝ}
    (hst : s≤t) (a : OYParticleConfiguration m) :
    (poissonDysonEndpointLaw hm N hst a : Measure (Fin m → ℝ)) = poissonDysonEndpointMeasure N s t a := by
  unfold poissonDysonEndpointLaw poissonDysonEndpointMeasure
  exact coe_poissonDysonEndpointLaw_atRate hm N (N:ℝ≥0) hst a

end HalfSpaceKPZ.Polymer
