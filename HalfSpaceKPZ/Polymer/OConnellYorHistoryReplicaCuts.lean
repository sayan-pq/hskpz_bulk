module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryClockReadout
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonBridgeReflection

/-! # Exact occupation correlation of two independent history clocks -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} {a b : OYParticleConfiguration m}

private theorem norm_prod_configuration_observable_le {r : ℕ} (w : Fin r → OYParticleConfiguration m → ℝ)
    {M : ℝ} (hM : ∀ j c, ‖w j c‖ ≤ M) (c : Fin r → OYParticleConfiguration m) :
    ‖∏ j,w j (c j)‖ ≤ (max M 0)^r := by
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦
    (hM j (c j)).trans (le_max_left _ _))).trans_eq (Fin.prod_const r _)

/-- The normalized history clock law has the exact Poisson bridge
cylinder expectations for products of bounded configuration observables. -/
theorem integral_oyHistoryClockLaw_observables {r L : ℕ} {rate : ℝ≥0} (hRate : 0 < rate)
    (hL : ∀ i, b.level i ≤ L) (q : Fin (r+1) → ℝ) (hq : Monotone q)
    {t : ℝ} (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t)
    (w : Fin (r+1) → OYParticleConfiguration m → ℝ) {M : ℝ} (hM : ∀ j c, ‖w j c‖ ≤ M) :
    (∫ x, ∏ j, w j (oyHistoryClockConfiguration x (q j)) ∂oyHistoryClockLaw a b 0 t) =
    ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
      (∏ j,w j (c j).val)*oyPoissonNonintersectingBridgeCylinderMass rate q t a b (fun j ↦ (c j).val) := by
  let F (x : OYHistoryClock a b) := ∏ j,w j (oyHistoryClockConfiguration x (q j))
  have mF : Measurable F := Finset.univ.measurable_fun_prod fun i _ ↦
    measurable_oyHistoryClockConfiguration_observable (q i) (w i)
  have ht : 0 ≤ t := h₀.trans ((hq (Fin.zero_le _)).trans hT)
  have hI (p : OYJumpHistory a b) : IntegrableOn (fun u ↦ F ⟨p,u⟩) (oyJumpSimplex p.length 0 t) := by
    have := isFiniteMeasure_oyJumpSimplex_restrict p.length 0 t
    exact Integrable.of_bound ((mF.comp (measurable_oyHistoryClock_mk a b p)).aestronglyMeasurable)
      ((max M 0)^(r+1)) (ae_of_all _ fun u ↦ norm_prod_configuration_observable_le w hM _)
  change (∫ x, F x ∂oyHistoryClockLaw a b 0 t) = _
  rw [integral_oyHistoryClockLaw a b L ht F mF.stronglyMeasurable hI,smul_eq_mul,← div_eq_inv_mul]
  exact oyHistoryClock_observables_eq_poissonBridge hRate a b hL q hq h₀ hT w

/-- The expected product of common-site counts for the two actual clocks
equals the product-coupled Poisson bridge cylinder sum. -/
theorem integral_prod_oyHistoryClockSharedOccupation_eq_cylinderSum {r L : ℕ} {rate : ℝ≥0}
    (hRate : 0 < rate) (a b : ↥(oyBoundedConfigurations m L))
    (hab : ∀ i, a.val.level i ≤ b.val.level i)
    (q : Fin (r+1) → ℝ) (hq : Monotone q) {t : ℝ} (ht : 0 < t)
    (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t) :
    let μ := oyHistoryClockLaw a.val b.val 0 t
    (∫ x, ∏ j,oyHistoryClockSharedOccupation (x,q j) ∂μ.prod μ) =
      oyPoissonBridgeCollisionCylinderSum rate t q a b := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw _ _ ht hab
  let J := Fin (r+1) → ↥(oyBoundedConfigurations m L)
  let P (c : J) := oyPoissonNonintersectingBridgeCylinderMass rate q t a.val b.val (fun j ↦ (c j).val)
  let H (x : OYHistoryClock a.val b.val × OYHistoryClock a.val b.val) :=
    ∏ j,oyHistoryClockSharedOccupation (x,q j)
  let w (c d : OYParticleConfiguration m) := oyParticleCollisionMultiplicity c d
  have hw (c d : OYParticleConfiguration m) : ‖w c d‖ ≤ (m:ℝ)^2 := by
    rw [Real.norm_of_nonneg (oyParticleCollisionMultiplicity_nonneg c d)]
    exact oyParticleCollisionMultiplicity_le c d
  have mH : Measurable H := Finset.univ.measurable_fun_prod fun i _ ↦
    measurable_oyHistoryClockSharedOccupation.comp (measurable_id.prodMk measurable_const)
  have hI : Integrable H (μ.prod μ) := by
    apply Integrable.of_bound mH.aestronglyMeasurable ((max ((m:ℝ)^2) 0)^(r+1))
    exact ae_of_all _ fun x ↦ norm_prod_configuration_observable_le
      (fun j d ↦ w (oyHistoryClockConfiguration x.1 (q j)) d) (fun _ _ ↦ hw _ _) _
  let G (d : J) (x : OYHistoryClock a.val b.val) :=
    ∏ j,w (oyHistoryClockConfiguration x (q j)) (d j).val
  have hFirst (x : OYHistoryClock a.val b.val) : (∫ y, H (x,y) ∂μ) = ∑ d : J, G d x*P d :=
    integral_oyHistoryClockLaw_observables hRate (mem_oyBoundedConfigurations.mp b.property) q hq h₀ hT
      (fun j d ↦ w (oyHistoryClockConfiguration x (q j)) d) (fun _ _ ↦ hw _ _)
  have hSecond (d : J) : (∫ x, G d x ∂μ) =
      ∑ c : J, (∏ j,w (c j).val (d j).val)*P c :=
    integral_oyHistoryClockLaw_observables hRate (mem_oyBoundedConfigurations.mp b.property) q hq h₀ hT
      (fun j c ↦ w c (d j).val) (fun _ _ ↦ hw _ _)
  have hG (d : J) : Integrable (G d) μ := by
    have mG : Measurable (G d) := Finset.univ.measurable_fun_prod fun i _ ↦
      measurable_oyHistoryClockConfiguration_observable (q i) (fun c ↦ w c (d i).val)
    exact Integrable.of_bound mG.aestronglyMeasurable ((max ((m:ℝ)^2) 0)^(r+1))
      (ae_of_all _ fun x ↦ norm_prod_configuration_observable_le
        (fun j c ↦ w c (d j).val) (fun _ _ ↦ hw _ _) _)
  change (∫ x, H x ∂μ.prod μ) = _
  rw [integral_prod H hI]
  simp_rw [hFirst]
  rw [integral_finsetSum _ (fun d _ ↦ (hG d).mul_const _)]
  simp only [integral_mul_const,hSecond,Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold oyPoissonBridgeCollisionCylinderSum
  exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ by unfold P w; ring

end HalfSpaceKPZ.Polymer
