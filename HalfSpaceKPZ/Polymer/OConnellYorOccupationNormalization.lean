module

public import HalfSpaceKPZ.Polymer.OConnellYorPinnedOccupationBound
public import HalfSpaceKPZ.Polymer.OConnellYorRescaledNonintersectingWick
public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFirstChaosL2
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exact normalization of coalescing bridge occupation tensors -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped NNReal ENNReal Classical

namespace HalfSpaceKPZ.Polymer

/-- Changing the finite configuration box leaves cut expectations
unchanged as long as the terminal configuration fits in both boxes. -/
theorem sum_poissonBridge_observables_box_independent {m r L M : ℕ} {rate : ℝ≥0} (hR : 0 < rate)
    (a b : OYParticleConfiguration m) (hL : ∀ i, b.level i ≤ L) (hM : ∀ i, b.level i ≤ M)
    (q : Fin (r+1) → ℝ) (hq : Monotone q) {t : ℝ} (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t)
    (w : Fin (r+1) → OYParticleConfiguration m → ℝ) :
    (∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
      (∏ j, w j (c j).val)*oyPoissonNonintersectingBridgeCylinderMass rate q t a b (fun j ↦ (c j).val)) =
    ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m M),
      (∏ j, w j (c j).val)*oyPoissonNonintersectingBridgeCylinderMass rate q t a b (fun j ↦ (c j).val) := by
  rw [← oyHistoryClock_observables_eq_poissonBridge hR a b hL q hq h₀ hT w,
    ← oyHistoryClock_observables_eq_poissonBridge hR a b hM q hq h₀ hT w,
    oyNonintersectingClockVolume_eq_unitJumpKernel, oyNonintersectingClockVolume_eq_unitJumpKernel]

/-- The actual affine Wick coefficient can be read in a finite
configuration box whose cutoff is independent of the physical strip origin. -/
theorem ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_eq_stripOccupation
    {m r N L : ℕ} (hN : 0 < N) (β : ℝ)
    (a b : ↥(oyBoundedConfigurations m L)) (ℓ : ℕ) (hℓ : L ≤ ℓ)
    {t : ℝ} (ht : 0 < t) {rate : ℝ≥0} (hR : 0 < rate) :
    ∀ᵐ z ∂(volume : Measure (Fin (r+1) → ℝ × ℝ)),
      z ∈ orderedSimplex (r+1) → (∀ j, (z j).2 ∈ Ioo 0 t) →
        (orderedWienerCoefficient (r+1)
          (oyRescaledNonintersectingWickPartitionL2 a.val b.val N β ℓ 0 t)).val z =
          (oyDiffusiveTemperature N*β)^(r+1) *
          oyPoissonBridgeStripOccupation rate t (fun j ↦ (z j).2) a b ℓ
            (fun j ↦ (oyDiffusivePoint N (z j)).1) := by
  have hL := mem_oyBoundedConfigurations.mp b.property
  have hb (i : Fin m) := (hL i).trans hℓ
  filter_upwards [ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_eq_poissonBridge
    a.val b.val hN (r := r) β ℓ hb ht hR] with z hz hzOrder hzInt
  let q (j : Fin (r+1)) := (z j).2
  let w (j : Fin (r+1)) (c : OYParticleConfiguration m) :=
    (oyDiffusiveTemperature N*β)*oyConfigurationStripOccupation ℓ c (oyDiffusivePoint N (z j)).1
  have hq : Monotone q := (show StrictMono q from hzOrder).monotone
  rw [hz hzOrder hzInt]
  change (∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m ℓ),
    (∏ j, w j (c j).val)*oyPoissonNonintersectingBridgeCylinderMass rate q t a.val b.val
      (fun j ↦ (c j).val)) = _
  rw [sum_poissonBridge_observables_box_independent hR a.val b.val hb hL q hq
    (hzInt 0).1.le (hzInt (Fin.last r)).2.le w]
  unfold oyPoissonBridgeStripOccupation
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [w,prod_mul_distrib,Fin.prod_const]
  ring

set_option maxHeartbeats 500000 in
/-- Every finite-cut pinned cylinder is normalized when its endpoints are
reachable and the enumeration contains the terminal configuration. -/
theorem sum_oyPoissonNonintersectingBridgeCylinderMass {m r L : ℕ} {rate : ℝ≥0} (hR : 0 < rate)
    (a b : ↥(oyBoundedConfigurations m L)) (hab : ∀ i, a.val.level i ≤ b.val.level i)
    (q : Fin (r+1) → ℝ) (hq : Monotone q) {t : ℝ} (ht : 0 < t)
    (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t) :
    (∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
      oyPoissonNonintersectingBridgeCylinderMass rate q t a.val b.val (fun j ↦ (c j).val)) = 1 := by
  have hV : 0 < oyNonintersectingClockVolume a.val b.val L 0 t := by
    rw [oyNonintersectingClockVolume_eq_poisson a.val b.val L ht.le,sub_zero]
    have hP : 0 < oyPoissonNonintersectingTransition 1 t a.val b.val := by
      simpa only [sub_zero] using ((oyPoissonNonintersectingTransition_pos_iff
        (by norm_num : (0:ℝ≥0) < 1) ht a.val b.val).mpr hab)
    exact mul_pos (exp_pos _) hP
  have h := oyHistoryClock_observables_eq_poissonBridge hR a.val b.val
    (mem_oyBoundedConfigurations.mp b.property) q hq h₀ hT
      (fun (_ : Fin (r+1)) (_ : OYParticleConfiguration m) ↦ (1:ℝ))
  simp only [Finset.prod_const_one,one_mul] at h
  rw [← h]
  have hV' : oyNonintersectingClockVolume a.val b.val L 0 t =
      ∑ p : OYJumpHistory a.val b.val, ∫ _u in oyJumpSimplex p.length 0 t, (1:ℝ) := by
    rw [oyNonintersectingClockVolume,oyNonintersectingLinePartition_eq_sum_history _ _ _ _ _ ht.le]
    simp only [oyJumpHistoryPartition,oyJumpHistoryWeight,zero_mul,Real.exp_zero]
  rw [← hV',div_self hV.ne']

theorem stripOccupation_diffusive_eq_sum_cells (N ℓ : ℕ) {m : ℕ}
    (c : OYParticleConfiguration m) (q z : ℝ) :
    oyConfigurationStripOccupation ℓ c (oyDiffusivePoint N (z,q)).1 =
      ∑ i : Fin m, (oyDiffusiveSpatialCell N (ℓ-c.level i) q).indicator 1 z := by
  unfold oyConfigurationStripOccupation
  apply sum_congr rfl
  intro i _
  rw [indicator_apply]
  have h : z ∈ oyDiffusiveSpatialCell N (ℓ-c.level i) q ↔
      (oyDiffusivePoint N (z,q)).1 ∈ oySpatialStrip (ℓ-c.level i) := by
    change ⌊(oyDiffusivePoint N (z,q)).1⌋ = ((ℓ-c.level i:ℕ):ℤ) ↔ _
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast,oySpatialStrip,Set.mem_Ico]
  exact if_congr h.symm rfl rfl

theorem integral_diffusiveSpatialCell_one (N j : ℕ) (hN : 0 < N) (q : ℝ) :
    (∫ z : ℝ, (oyDiffusiveSpatialCell N j q).indicator 1 z) = (√(N:ℝ))⁻¹ := by
  rw [integral_indicator (measurableSet_oyDiffusiveSpatialCell N j q hN)]
  simp only [integral_const,Pi.one_apply,smul_eq_mul,mul_one,measureReal_def,
    Measure.restrict_apply_univ,volume_oyDiffusiveSpatialCell N j q hN,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (√(N:ℝ))⁻¹)]

theorem integrable_diffusiveSpatialCell_one (N j : ℕ) (hN : 0 < N) (q : ℝ) :
    Integrable (fun z : ℝ ↦ (oyDiffusiveSpatialCell N j q).indicator (1 : ℝ → ℝ) z) := by
  rw [integrable_indicator_iff (measurableSet_oyDiffusiveSpatialCell N j q hN)]
  exact integrableOn_const (by rw [volume_oyDiffusiveSpatialCell N j q hN]; exact ENNReal.ofReal_ne_top)
    (by finiteness)

theorem integrable_oyConfigurationStripOccupation_diffusive (N ℓ : ℕ) (hN : 0 < N)
    {m : ℕ} (c : OYParticleConfiguration m) (q : ℝ) :
    Integrable (fun z : ℝ ↦ oyConfigurationStripOccupation ℓ c (oyDiffusivePoint N (z,q)).1) := by
  simp_rw [stripOccupation_diffusive_eq_sum_cells]
  exact integrable_finsetSum _ (fun i _ ↦ integrable_diffusiveSpatialCell_one N (ℓ-c.level i) hN q)

/-- Each rank contributes exactly one cell of length `1/√N`. -/
theorem integral_oyConfigurationStripOccupation_diffusive (N ℓ : ℕ) (hN : 0 < N)
    {m : ℕ} (c : OYParticleConfiguration m) (q : ℝ) :
    (∫ z : ℝ, oyConfigurationStripOccupation ℓ c (oyDiffusivePoint N (z,q)).1) =
      (m:ℝ)*(√(N:ℝ))⁻¹ := by
  simp_rw [stripOccupation_diffusive_eq_sum_cells]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_diffusiveSpatialCell_one N (ℓ-c.level i) hN q)]
  simp only [integral_diffusiveSpatialCell_one N _ hN, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Diffusive occupation density at a fixed tuple of time cuts. -/
@[expose] def oyDiffusivePinnedOccupation {m r L : ℕ} (N : ℕ) (t : ℝ) (q : Fin (r+1) → ℝ)
    (a b : ↥(oyBoundedConfigurations m L)) (ℓ : ℕ) (z : Fin (r+1) → ℝ) : ℝ :=
  (√(N:ℝ))^(r+1)*oyPoissonBridgeStripOccupation (N:ℝ≥0) t q a b ℓ
    (fun j ↦ (oyDiffusivePoint N (z j,q j)).1)

/-- At diffusive temperature the actual coefficient equals the pinned
spatial occupation density on every interior ordered tuple, almost everywhere. -/
theorem ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_eq_diffusivePinnedOccupation
    {m r N L : ℕ} (hN : 0 < N)
    (a b : ↥(oyBoundedConfigurations m L)) (ℓ : ℕ) (hℓ : L ≤ ℓ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂(volume : Measure (Fin (r+1) → ℝ × ℝ)),
      z ∈ orderedSimplex (r+1) → (∀ j, (z j).2 ∈ Ioo 0 t) →
        (orderedWienerCoefficient (r+1)
          (oyRescaledNonintersectingWickPartitionL2 a.val b.val N (oyDiffusiveTemperature N) ℓ 0 t)).val z =
          oyDiffusivePinnedOccupation N t (fun j ↦ (z j).2) a b ℓ (fun j ↦ (z j).1) := by
  filter_upwards [ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_eq_stripOccupation
    (r := r) hN (oyDiffusiveTemperature N) a b ℓ hℓ ht (Nat.cast_pos.mpr hN : 0 < (N:ℝ≥0))]
    with z hz hzOrder hzInt
  rw [hz hzOrder hzInt,show oyDiffusiveTemperature N*oyDiffusiveTemperature N = √(N:ℝ) by
    rw [← sq, sq_oyDiffusiveTemperature]]
  rfl

theorem integrable_oyDiffusivePinnedOccupation {m r L : ℕ} {N : ℕ} (hN : 0 < N)
    (t : ℝ) (q : Fin (r+1) → ℝ) (a b : ↥(oyBoundedConfigurations m L)) (ℓ : ℕ) :
    Integrable (oyDiffusivePinnedOccupation N t q a b ℓ) := by
  unfold oyDiffusivePinnedOccupation oyPoissonBridgeStripOccupation
  apply Integrable.const_mul
  refine integrable_finsetSum _ (fun c _ ↦ Integrable.const_mul ?_ _)
  exact Integrable.fintype_prod (fun j ↦ integrable_oyConfigurationStripOccupation_diffusive
    N ℓ hN (c j).val (q j))

/-- The exact spatial mass of the diffusive occupation density is the
number of independent choices of one particle per cut. -/
theorem integral_oyDiffusivePinnedOccupation {m r L : ℕ} {N : ℕ} (hN : 0 < N)
    (a b : ↥(oyBoundedConfigurations m L)) (hab : ∀ i, a.val.level i ≤ b.val.level i)
    (q : Fin (r+1) → ℝ) (hq : Monotone q) {t : ℝ} (ht : 0 < t)
    (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t) (ℓ : ℕ) :
    (∫ z, oyDiffusivePinnedOccupation N t q a b ℓ z) = (m:ℝ)^(r+1) := by
  let G (c : Fin (r+1) → ↥(oyBoundedConfigurations m L)) (z : Fin (r+1) → ℝ) :=
    ∏ j, oyConfigurationStripOccupation ℓ (c j).val (oyDiffusivePoint N (z j,q j)).1
  let P (c : Fin (r+1) → ↥(oyBoundedConfigurations m L)) :=
    oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t a.val b.val (fun j ↦ (c j).val)
  have hG (c : Fin (r+1) → ↥(oyBoundedConfigurations m L)) : Integrable (G c) :=
    Integrable.fintype_prod (fun j ↦ integrable_oyConfigurationStripOccupation_diffusive
      N ℓ hN (c j).val (q j))
  have hGInt (c : Fin (r+1) → ↥(oyBoundedConfigurations m L)) :
      (∫ z, G c z) = ((m:ℝ)*(√(N:ℝ))⁻¹)^(r+1) := by
    unfold G
    rw [integral_fintype_prod_volume_eq_prod
      (fun (j : Fin (r+1)) (z : ℝ) ↦ oyConfigurationStripOccupation ℓ (c j).val (oyDiffusivePoint N (z,q j)).1)]
    simp only [integral_oyConfigurationStripOccupation_diffusive N ℓ hN,Fin.prod_const]
  change (∫ z, (√(N:ℝ))^(r+1)*∑ c, P c*G c z) = _
  rw [integral_const_mul,integral_finsetSum _ (fun c _ ↦ (hG c).const_mul (P c))]
  simp only [integral_const_mul,hGInt,← sum_mul]
  have hP : (∑ c, P c) = 1 := sum_oyPoissonNonintersectingBridgeCylinderMass
    (Nat.cast_pos.mpr hN) a b hab q hq ht h₀ hT
  rw [hP,one_mul,← mul_pow]
  congr 1
  field_simp [(sqrt_pos.mpr (Nat.cast_pos.mpr hN : 0 < (N:ℝ))).ne']

end HalfSpaceKPZ.Polymer
