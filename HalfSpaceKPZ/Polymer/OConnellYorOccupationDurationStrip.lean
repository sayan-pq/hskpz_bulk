module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationCompactUpperStrip
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryClockDilation
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonOccupationMeasurable

/-! # Uniform geometric terminal-strip envelopes at moving durations -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyHistoryClockConfiguration_dilation {m : ℕ} {a b : OYParticleConfiguration m}
    (u : OYHistoryClock a b) {α : ℝ} (hα : 0 < α) (q : ℝ) :
    oyHistoryClockConfiguration (oyHistoryClockDilation α u) (α*q) =
      oyHistoryClockConfiguration u q := by
  unfold oyHistoryClockConfiguration oyHistoryClockDilation OYJumpHistory.configurationAt
  congr 1
  apply Fin.ext
  simp only [oyLeftJumpCount,mul_lt_mul_iff_of_pos_left hα]

private theorem oyHistoryClockSharedOccupation_dilation
    {m : ℕ} {a b : OYParticleConfiguration m} (u v : OYHistoryClock a b)
    {α : ℝ} (hα : 0 < α) (q : ℝ) :
    oyHistoryClockSharedOccupation ((oyHistoryClockDilation α u,oyHistoryClockDilation α v),α*q) =
      oyHistoryClockSharedOccupation ((u,v),q) := by
  simp only [oyHistoryClockSharedOccupation,oyHistoryClockConfiguration_dilation _ hα]

/-- The squared spatial occupation integral at simultaneous dilated cuts
has exactly the same value as at the original cuts. -/
theorem integral_sq_oyDiffusivePinnedOccupation_duration_dilation
    {m r L N ℓ : ℕ} (hN : 0 < N) (hℓ : L ≤ ℓ) {t α : ℝ} (ht : 0 < t) (hα : 0 < α)
    (q : Fin (r+1) → ℝ) (hq : Monotone q) (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t)
    (a b : ↥(oyBoundedConfigurations m L)) (hab : ∀ i, a.val.level i ≤ b.val.level i) :
    (∫ z, (oyDiffusivePinnedOccupation N (α*t) (fun j ↦ α*q j) a b ℓ z)^2) =
      ∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2 := by
  let μ := oyHistoryClockLaw a.val b.val 0 t
  let ν := oyHistoryClockLaw a.val b.val 0 (α*t)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw _ _ ht hab
  let C := oyHistoryClockDilation (a := a.val) (b := b.val) α
  have hC : MeasurePreserving C μ ν := measurePreserving_oyHistoryClockLaw_dilation _ _ hα t
  have hP : (μ.prod μ).map (Prod.map C C) = ν.prod ν := by
    rw [← Measure.map_prod_map _ _ hC.measurable hC.measurable,hC.map_eq]
  have hq' : Monotone (fun j ↦ α*q j) := fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hq hij) hα.le
  rw [integral_sq_oyDiffusivePinnedOccupation_eq_clockShared hN hℓ (mul_pos hα ht) _ hq'
    (mul_nonneg hα.le h₀) (mul_le_mul_of_nonneg_left hT hα.le) a b hab,
    integral_sq_oyDiffusivePinnedOccupation_eq_clockShared hN hℓ ht q hq h₀ hT a b hab]
  let H (p : OYHistoryClock a.val b.val × OYHistoryClock a.val b.val) :=
    ∏ j, √(N:ℝ)*oyHistoryClockSharedOccupation (p,α*q j)
  have hH : Measurable H := Finset.measurable_prod _ (fun j _ ↦ measurable_const.mul
    (measurable_oyHistoryClockSharedOccupation.comp (measurable_id.prodMk measurable_const)))
  change (∫ p, H p ∂ν.prod ν) = _
  rw [← hP,integral_map (hC.measurable.prodMap hC.measurable).aemeasurable hH.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (√(N:ℝ) * ·) (oyHistoryClockSharedOccupation_dilation p.1 p.2 hα (q j))

private def oyOccupationUpperStrip (r : ℕ) (t δ : ℝ) : Set (Fin (r+1) → ℝ) :=
  oyJumpSimplex (r+1) 0 t ∩ {q | t-δ < q (Fin.last r)}

private theorem measurableSet_oyOccupationUpperStrip (r : ℕ) (t δ : ℝ) :
    MeasurableSet (oyOccupationUpperStrip r t δ) :=
  (isOpen_oyJumpSimplex _ _ _).measurableSet.inter (measurableSet_lt measurable_const (measurable_pi_apply _))

private theorem preimage_oyOccupationUpperStrip_dilation {r : ℕ} {α : ℝ} (hα : 0 < α) (t δ : ℝ) :
    (fun q : Fin (r+1) → ℝ ↦ fun j ↦ α*q j) ⁻¹' oyOccupationUpperStrip r (α*t) δ =
      oyOccupationUpperStrip r t (δ/α) := by
  unfold oyOccupationUpperStrip
  rw [preimage_inter,oyJumpSimplex_preimage_dilation _ hα t]
  congr 1
  ext q
  simp only [Set.mem_preimage,mem_ofPred_eq]
  have h : α*t-δ = α*(t-δ/α) := by field_simp
  rw [h,mul_lt_mul_iff_of_pos_left hα]

private theorem map_volume_durationDilation (k : ℕ) {α : ℝ} (hα : 0 < α) :
    (volume : Measure (Fin k → ℝ)).map (fun q j ↦ α*q j) =
      ENNReal.ofReal ((α^k)⁻¹) • volume := by
  let f : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := α • LinearMap.id
  have hd : LinearMap.det f = α^k := by simp [f,LinearMap.det_smul]
  change Measure.map f volume = _
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (hd ▸ (pow_pos hα k).ne'),hd,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hα.le k))]

theorem measurable_oyDiffusivePinnedOccupation_spatialSquare
    {m r L N ℓ : ℕ} (t : ℝ) (a b : ↥(oyBoundedConfigurations m L)) :
    Measurable (fun q : Fin (r+1) → ℝ ↦ ∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2) := by
  let Z := Fin (r+1) → ℝ
  let F (p : Z × Z) := oyDiffusivePinnedOccupation N t p.2 a b ℓ p.1
  have hF : Measurable F := by
    unfold F oyDiffusivePinnedOccupation
    apply measurable_const.mul
    apply measurable_oyPoissonBridgeStripOccupation_comp _ _ _ _ measurable_snd
    exact Measurable.of_eval (fun j ↦ (measurable_oyDiffusivePoint N).fst.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)))
  exact ((hF.pow_const 2).stronglyMeasurable.integral_prod_left').measurable

private theorem integral_oyDiffusivePinnedOccupation_upperStrip_duration_dilation
    {m r L N ℓ : ℕ} (hN : 0 < N) (hℓ : L ≤ ℓ) {t α : ℝ} (ht : 0 < t) (hα : 0 < α)
    (δ : ℝ) (a b : ↥(oyBoundedConfigurations m L)) (hab : ∀ i, a.val.level i ≤ b.val.level i) :
    (∫ q in oyOccupationUpperStrip r (α*t) δ,
      ∫ z, (oyDiffusivePinnedOccupation N (α*t) q a b ℓ z)^2) =
      α^(r+1) * ∫ q in oyOccupationUpperStrip r t (δ/α),
        ∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2 := by
  let S := oyOccupationUpperStrip r t (δ/α)
  let T := oyOccupationUpperStrip r (α*t) δ
  let F (q : Fin (r+1) → ℝ) (j : Fin (r+1)) := α*q j
  let H (q : Fin (r+1) → ℝ) := ∫ z, (oyDiffusivePinnedOccupation N (α*t) q a b ℓ z)^2
  let U (q : Fin (r+1) → ℝ) := ∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2
  let J := α^(r+1)
  let d := ENNReal.ofReal J⁻¹
  have hJ : 0 < J := pow_pos hα _
  have hF : Measurable F := Measurable.of_eval (fun j ↦ measurable_const.mul (measurable_pi_apply j))
  have hS : MeasurableSet S := measurableSet_oyOccupationUpperStrip _ _ _
  have hT : MeasurableSet T := measurableSet_oyOccupationUpperStrip _ _ _
  have hPre : F ⁻¹' T = S := preimage_oyOccupationUpperStrip_dilation hα t δ
  have hMap : (volume.restrict S).map F = d • volume.restrict T := by
    ext Q hQ
    rw [Measure.map_apply hF hQ,Measure.restrict_apply (hF hQ),smul_apply,Measure.restrict_apply hQ]
    have h := congrArg (fun μ : Measure (Fin (r+1) → ℝ) ↦ μ (Q ∩ T)) (map_volume_durationDilation (r+1) hα)
    change (volume.map F) (Q ∩ T) = (d • volume) (Q ∩ T) at h
    rw [Measure.map_apply hF (hQ.inter hT),preimage_inter,hPre,smul_apply] at h
    exact h
  have hH : Measurable H := measurable_oyDiffusivePinnedOccupation_spatialSquare (α*t) a b
  have hE : (∫ q in S, H (F q)) = J⁻¹ * ∫ q in T, H q := by
    rw [← integral_map hF.aemeasurable hH.aestronglyMeasurable,hMap,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hJ.le),smul_eq_mul]
  have hEq : (∫ q in S, U q) = ∫ q in S, H (F q) := by
    apply setIntegral_congr_fun hS
    intro q hq
    exact (integral_sq_oyDiffusivePinnedOccupation_duration_dilation hN hℓ ht hα q hq.1.1.monotone
      (hq.1.2 0).1.le (hq.1.2 _).2.le a b hab).symm
  change (∫ q in T,H q) = J * ∫ q in S,U q
  rw [hEq,hE,← mul_assoc,mul_inv_cancel₀ hJ.ne',one_mul]

/-- The terminal strip estimate at the reference duration transfers to all
nearby durations, with uniform geometric order dependence and the same
positive cutoff exponent. -/
theorem exists_eventually_integral_sq_oyDiffusivePinnedOccupation_upperStrip_duration_le_geometric
    {m : ℕ} (hm : 0 < m) {t R ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {k L ℓ : ℕ}, L ≤ ℓ →
      |oyConsecutivePinCenter N t k| ≤ R →
      ∀ a b : ↥(oyBoundedConfigurations m L),
        a.val = oyConsecutiveParticleConfiguration m 0 → b.val = oyConsecutiveParticleConfiguration m k →
        ∀ {s δ : ℝ}, t/2 ≤ s → s ≤ 2*t → 0 < δ → δ ≤ s/2 → ∀ r : ℕ,
          (∫ q in oyJumpSimplex (r+1) 0 s ∩ {q | s-δ < q (Fin.last r)},
            ∫ z, (oyDiffusivePinnedOccupation N s q a b ℓ z)^2) ≤ C*ρ^r*δ^(1/4:ℝ) := by
  obtain ⟨C,hC,hStrip⟩ := exists_eventually_integral_sq_oyDiffusivePinnedOccupation_upperStrip_le_geometric
    (m := m) (R := R) hm ht (g := 2/ρ) (by positivity)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hStrip,eventually_gt_atTop (0:ℕ)] with N hStripN hN
  intro k L ℓ hℓ hk a b ha hb s δ hs hst hδ hδs r
  let α := s/t
  have hs₀ := (half_pos ht).trans_le hs
  have hα : 0 < α := div_pos hs₀ ht
  have hα₁ : 1/2 ≤ α := (le_div_iff₀ ht).2 (by linarith)
  have hα₂ : α ≤ 2 := (div_le_iff₀ ht).2 hst
  have hTime : α*t = s := div_mul_cancel₀ s ht.ne'
  have hδt : δ/α ≤ t/2 := (div_le_iff₀ hα).2 (by rw [mul_comm,← mul_div_assoc,hTime]; exact hδs)
  have hab (i : Fin m) : a.val.level i ≤ b.val.level i := by simp [ha,hb,oyConsecutiveParticleConfiguration]
  change (∫ q in oyOccupationUpperStrip r s δ, ∫ z,(oyDiffusivePinnedOccupation N s q a b ℓ z)^2) ≤ _
  rw [← hTime,integral_oyDiffusivePinnedOccupation_upperStrip_duration_dilation hN hℓ ht hα δ a b hab]
  have hAt := hStripN hℓ hk a b ha hb (div_pos hδ hα) hδt r
  have hR : (δ/α)^(1/4:ℝ) ≤ 2*δ^(1/4:ℝ) := by
    calc
      _ ≤ (2*δ)^(1/4:ℝ) :=
        Real.rpow_le_rpow (div_nonneg hδ.le hα.le)
          ((div_le_iff₀ hα).2 (by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hα₁)])) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hδ.le]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
            (Real.rpow_one _)) (Real.rpow_nonneg hδ.le _)
  have hρr : (2:ℝ)^(r+1)*(C*(2/ρ)⁻¹^r) = 2*C*ρ^r := by
    rw [inv_div,div_pow,pow_succ]
    field_simp
  calc
    _ ≤ α^(r+1)*(C*(2/ρ)⁻¹^r*(δ/α)^(1/4:ℝ)) := mul_le_mul_of_nonneg_left hAt (by positivity)
    _ ≤ 2^(r+1)*(C*(2/ρ)⁻¹^r*(2*δ^(1/4:ℝ))) := by
      exact mul_le_mul (pow_le_pow_left₀ hα.le hα₂ _)
        (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc,hρr]; ring

end HalfSpaceKPZ.Polymer
