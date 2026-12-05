module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryCylinder
public import HalfSpaceKPZ.Polymer.OConnellYorJumpHistoryRate
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonMultiCutLimit

/-! # Exact projected history law under the pinned Poisson bridge -/

noncomputable section

public section

open Finset MeasureTheory Set Real
open scoped NNReal Classical

namespace HalfSpaceKPZ.Polymer

private def oyClockPoissonFactor {m : ℕ} (rate : ℝ≥0) (a b : OYParticleConfiguration m) (s t : ℝ) : ℝ :=
  exp (-(m:ℝ)*((rate:ℝ)*(t-s))) *
    (rate:ℝ)^(((∑ i, b.level i : ℕ):ℤ)-((∑ i, a.level i : ℕ):ℤ))

private theorem oyPoissonNonintersectingTransition_eq_factor_mul {m : ℕ}
    (a b : OYParticleConfiguration m) (rate : ℝ≥0) {s t : ℝ} (hst : s ≤ t) :
    oyPoissonNonintersectingTransition rate (t-s) a b =
      oyClockPoissonFactor rate a b s t *
        oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ 1) s a b t := by
  rw [oyPoissonNonintersectingTransition_eq_clockVolume a b 0 rate hst,
    oyNonintersectingClockVolume_eq_unitJumpKernel]
  by_cases h : (∑ i, a.level i) ≤ ∑ i, b.level i
  · rw [oyClockPoissonFactor,← Int.natCast_sub h,zpow_natCast,mul_assoc]
  · have he : oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ 1) s a b t = 0 :=
      oyNonintersectingJumpKernel_eq_zero_of_not_le _ _ _ _ _ (fun hab ↦ h (sum_le_sum fun i _ ↦ hab i))
    simp only [he,mul_zero]

private theorem oyClockPoissonFactor_comp {m : ℕ} {rate : ℝ≥0} (hR : 0 < rate)
    (a b c : OYParticleConfiguration m) (s u t : ℝ) :
    oyClockPoissonFactor rate a b s u * oyClockPoissonFactor rate b c u t =
      oyClockPoissonFactor rate a c s t := by
  have hR' : (rate:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hR).ne'
  unfold oyClockPoissonFactor
  rw [mul_mul_mul_comm,← exp_add,← zpow_add₀ hR',sub_add_sub_cancel']
  congr 2
  ring

private theorem prod_oyClockPoissonFactor {m r : ℕ} {rate : ℝ≥0} (hR : 0 < rate)
    (c : Fin (r+1) → OYParticleConfiguration m) (q : Fin (r+1) → ℝ) :
    (∏ j : Fin r, oyClockPoissonFactor rate (c j.castSucc) (c j.succ) (q j.castSucc) (q j.succ)) =
      oyClockPoissonFactor rate (c 0) (c (Fin.last r)) (q 0) (q (Fin.last r)) := by
  induction r with
  | zero =>
    simp only [Fin.prod_univ_zero,show Fin.last 0 = 0 from Fin.ext rfl,
      oyClockPoissonFactor,sub_self,mul_zero,exp_zero,zpow_zero,one_mul]
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    have h := ih (Fin.init c) (Fin.init q)
    simp only [Fin.init,Fin.castSucc_zero] at h
    simp only [Fin.succ_castSucc,Fin.succ_last,h]
    exact oyClockPoissonFactor_comp hR _ _ _ _ _ _

/-- The normalized simplex volume of any prescribed history cylinder is
exactly the corresponding pinned, nonintersecting Poisson cylinder mass.
The Poisson rate can be any positive value. -/
theorem oyHistoryCutVolume_div_clockVolume_eq_poissonBridgeCylinder {m r : ℕ}
    {rate : ℝ≥0} (hR : 0 < rate) (a b : OYParticleConfiguration m)
    (c : Fin (r+1) → OYParticleConfiguration m) (q : Fin (r+1) → ℝ) (hq : Monotone q)
    {t : ℝ} (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t) {L : ℕ}
    (hB : ∀ j, b.level j ≤ L) (hC : ∀ i j, (c i).level j ≤ L) :
    oyHistoryCutVolume a b c q 0 t / oyNonintersectingClockVolume a b L 0 t =
      oyPoissonNonintersectingBridgeCylinderMass rate q t a b c := by
  let K := oyNonintersectingJumpKernel (m := m) (fun _ ↦ ContinuousMap.const ℝ 1)
  let d := Fin.last r
  have ht : 0 ≤ t := h₀.trans ((hq (Fin.zero_le d)).trans hT)
  have hIn : oyPoissonNonintersectingTransition rate (q 0) a (c 0) =
      oyClockPoissonFactor rate a (c 0) 0 (q 0) * K 0 a (c 0) (q 0) := by
    simpa only [sub_zero,K] using oyPoissonNonintersectingTransition_eq_factor_mul a (c 0) rate h₀
  have hOut : oyPoissonNonintersectingTransition rate (t-q d) (c d) b =
      oyClockPoissonFactor rate (c d) b (q d) t * K (q d) (c d) b t :=
    oyPoissonNonintersectingTransition_eq_factor_mul (c d) b rate hT
  have hDen : oyPoissonNonintersectingTransition rate t a b =
      oyClockPoissonFactor rate a b 0 t * K 0 a b t := by
    simpa only [sub_zero,K] using oyPoissonNonintersectingTransition_eq_factor_mul a b rate ht
  have hGap (j : Fin r) : oyPoissonNonintersectingTransition rate (q j.succ-q j.castSucc)
      (c j.castSucc) (c j.succ) =
    oyClockPoissonFactor rate (c j.castSucc) (c j.succ) (q j.castSucc) (q j.succ) *
      K (q j.castSucc) (c j.castSucc) (c j.succ) (q j.succ) :=
    oyPoissonNonintersectingTransition_eq_factor_mul _ _ rate (hq j.castSucc_lt_succ.le)
  have hScale : oyClockPoissonFactor rate a b 0 t ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) (zpow_ne_zero _ (NNReal.coe_pos.mpr hR).ne')
  rw [oyHistoryCutVolume_eq_transitionProduct a b c q hq h₀ hT hB hC,oyNonintersectingClockVolume_eq_unitJumpKernel,
    oyPoissonNonintersectingBridgeCylinderMass,hIn,hDen]
  change _ = _ * _ * oyPoissonNonintersectingTransition rate (t-q d) (c d) b / _
  rw [hOut]
  simp_rw [hGap,Finset.prod_mul_distrib,prod_oyClockPoissonFactor hR]
  have hE : oyClockPoissonFactor rate a (c 0) 0 (q 0) *
      oyClockPoissonFactor rate (c 0) (c d) (q 0) (q d) *
      oyClockPoissonFactor rate (c d) b (q d) t = oyClockPoissonFactor rate a b 0 t := by
    rw [oyClockPoissonFactor_comp hR,oyClockPoissonFactor_comp hR]
  rw [show (oyClockPoissonFactor rate a (c 0) 0 (q 0) * K 0 a (c 0) (q 0)) *
      (oyClockPoissonFactor rate (c 0) (c d) (q 0) (q d) *
        (∏ j : Fin r, K (q j.castSucc) (c j.castSucc) (c j.succ) (q j.succ))) *
      (oyClockPoissonFactor rate (c d) b (q d) t * K (q d) (c d) b t) =
    (oyClockPoissonFactor rate a (c 0) 0 (q 0) * oyClockPoissonFactor rate (c 0) (c d) (q 0) (q d) *
      oyClockPoissonFactor rate (c d) b (q d) t) *
      (K 0 a (c 0) (q 0) * (∏ j : Fin r, K (q j.castSucc) (c j.castSucc) (c j.succ) (q j.succ)) *
        K (q d) (c d) b t) by ring,hE,mul_div_mul_left _ _ hScale]

end HalfSpaceKPZ.Polymer
