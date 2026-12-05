module

public import HalfSpaceKPZ.Polymer.OConnellYorCompactOverlapMoment
public import HalfSpaceKPZ.Polymer.OConnellYorUpperStripMomentIdentity
public import HalfSpaceKPZ.Polymer.OConnellYorBadTimeEnvelopes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Quantitative geometric tails uniformly in the coalescing endpoint -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology Interval

namespace HalfSpaceKPZ.Polymer

private theorem integral_oyBackwardRoot_strip (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ u in Ioo (t-δ) t, (√(t-u))⁻¹) = 2*√δ := by
  have hSub : t-δ ≤ t := sub_le_self _ hδ.le
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hSub,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ (√v)⁻¹) t,
    sub_self,sub_sub_cancel,intervalIntegral.integral_of_le hδ.le,integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ u in Ioo 0 δ, u^(-(1/2:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      change (√u)⁻¹ = u^(-(1/2:ℝ))
      rw [Real.rpow_neg hu.1.le, Real.sqrt_eq_rpow]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hδ.le,
        integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ))),
        show -(1/2:ℝ)+1 = 1/2 by norm_num,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),sub_zero,
        ← Real.sqrt_eq_rpow]
      ring

/-- At every order, the square coefficient mass in a terminal time strip is
`O(δ^(1/4))` times arbitrary geometric decay in the order, uniformly for all
terminal grid points in a fixed compact window. -/
theorem exists_eventually_integral_oyConsecutiveClockOverlap_upperStrip_le_geometric
    {m : ℕ} (hm : 0 < m) {t R : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, |oyConsecutivePinCenter N t k| ≤ R →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ t/2 → ∀ n : ℕ,
        let s := oyConsecutiveParticleConfiguration m 0
        let b := oyConsecutiveParticleConfiguration m k
        let μ := oyHistoryClockLaw s b 0 t
        (∫ q in oyJumpSimplex (n+1) 0 t ∩ {q | t-δ < q (Fin.last n)},
          (∫ p, ∏ j : Fin (n+1), √(N:ℝ)*oyHistoryClockSharedOccupation (p,q j) ∂μ.prod μ)) ≤
          C*a⁻¹^n*δ^(1/4:ℝ) := by
  obtain ⟨M,hExp⟩ := exists_eventually_integral_exp_oyConsecutiveClockOverlap_le_compact
    (R := R) hm ht (2*a+1) (by positivity)
  obtain ⟨D,hD,hMean⟩ := exists_eventually_oyConsecutiveClockMeanSharedOccupation_le_compact (R := R) hm ht
  let C := √(2*D)*√(max M 1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hExp,hMean] with N hExpN hMeanN
  intro k hk δ hδ hδT n s b μ
  let X := OYHistoryClock s b × OYHistoryClock s b
  let F (p : X × ℝ) := √(N:ℝ)*oyHistoryClockSharedOccupation p
  let W := √(N:ℝ)*(m:ℝ)^2
  let U := Ioo (t-δ) t
  let V := Ioo (0:ℝ) t
  have hab (i : Fin m) : s.level i ≤ b.level i := by dsimp [s,b,oyConsecutiveParticleConfiguration]; omega
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw s b ht hab
  have mF : Measurable F := measurable_oyHistoryClockSharedOccupation.const_mul _
  have hF (p : X × ℝ) : 0 ≤ F p ∧ F p ≤ W := by
    have h := oyHistoryClockSharedOccupation_nonneg_le p
    exact ⟨mul_nonneg (sqrt_nonneg _) h.1,mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)⟩
  have hFinite (s t : ℝ) : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo s t)) := by
    constructor; rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  let := hFinite 0 t
  let := hFinite (t-δ) t
  have mX : Measurable (fun p ↦ ∫ u in V, F (p,u)) := mF.stronglyMeasurable.integral_prod_right'.measurable
  have hExpInt : Integrable (fun p ↦ exp ((2*a+1)*(∫ u in V,F (p,u)))) (μ.prod μ) := by
    apply Integrable.of_bound (measurable_exp.comp (mX.const_mul _)).aestronglyMeasurable
      (exp ((2*a+1)*(W*(volume : Measure ℝ).real V)))
    apply ae_of_all
    intro p
    change ‖exp ((2*a+1)*(∫ u in V,F (p,u)))‖ ≤ _
    rw [Real.norm_of_nonneg (exp_pos _).le]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hI : IntegrableOn (fun u ↦ F (p,u)) V :=
      Integrable.of_bound (mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable W
        (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hF (p,u)).1]; exact (hF (p,u)).2)
    have h := integral_mono hI (integrable_const W) (fun u ↦ (hF (p,u)).2)
    simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_comm] using h
  have hExpBound : (∫ p, exp ((2*a+1)*(∫ u in V,F (p,u))) ∂μ.prod μ) ≤ max M 1 := by
    simp only [F,V,integral_const_mul,← mul_assoc]
    exact (hExpN k hk).trans (le_max_left _ _)
  let g (u : ℝ) := (√(t-u))⁻¹
  have hh (u : ℝ) (hu : u ∈ U) : 0 < u ∧ t/2 ≤ u ∧ u < t := by
    exact ⟨by linarith [hu.1],by linarith [hu.1],hu.2⟩
  have hg : IntegrableOn g U := by
    have hI := (integrable_oyOverlapOneCutEnvelope ht 1).integrableOn (s := U)
    have mg : Measurable g := ((measurable_const.sub measurable_id).sqrt).inv
    apply hI.mono_nonneg mg.aestronglyMeasurable (ae_of_all _ fun u ↦ inv_nonneg.mpr (sqrt_nonneg _))
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact ae_of_all _ fun u hu ↦ by
      simpa only [one_mul] using oyOverlapOneCutEnvelope_backward (c := 1) zero_le_one (hh u hu).1 (hh u hu).2.2
  have hLow : (∫ u in U, (∫ p, F (p,u) ∂μ.prod μ)) ≤ (2*D)*√δ := by
    have hP : Integrable F ((μ.prod μ).prod (volume.restrict U)) :=
      Integrable.of_bound mF.aestronglyMeasurable W (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (hF p).1]; exact (hF p).2)
    have hOne : ∀ᵐ u ∂volume.restrict U, (∫ p, F (p,u) ∂μ.prod μ) ≤ D*g u := by
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      exact ae_of_all _ fun u hu ↦ by
        simp only [F,integral_const_mul]
        change oyConsecutiveClockMeanSharedOccupation m N t k u ≤ D*(√(t-u))⁻¹
        exact hMeanN k hk (hh u hu).2.1 (hh u hu).2.2
    refine (integral_mono_ae hP.integral_prod_right (hg.const_mul D) hOne).trans_eq ?_
    rw [integral_const_mul,integral_oyBackwardRoot_strip t hδ]
    ring
  have h := integral_oyJumpSimplex_upperStrip_prod_le_geometric (μ.prod μ)
    (b := t-δ) (by linarith) (sub_le_self _ hδ.le) ha n mF hF hExpInt
  change _ ≤ a⁻¹^n * √(∫ u in U, (∫ p,F (p,u) ∂μ.prod μ)) *
    √(∫ p,exp ((2*a+1)*(∫ u in V,F (p,u))) ∂μ.prod μ) at h
  refine h.trans ?_
  calc
    _ ≤ a⁻¹^n*√((2*D)*√δ)*√(max M 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hLow) (by positivity)) (sqrt_le_sqrt hExpBound)
        (sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [sqrt_mul (by positivity : 0 ≤ 2*D)]
      have hRoot : √(√δ) = δ^(1/4:ℝ) := by rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hδ.le]; norm_num
      rw [hRoot]
      unfold C
      ring

end HalfSpaceKPZ.Polymer
