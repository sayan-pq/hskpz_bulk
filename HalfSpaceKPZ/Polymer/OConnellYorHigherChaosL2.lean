module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationMass
import HalfSpaceKPZ.Polymer.OConnellYorSpaceTimeProduct

/-! # Fixed-order diffusive convergence in the common spacetime `L²` -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem measurable_oyRescaledOrderMeanIndicator (N m : ℕ) (t x y : ℝ) :
    Measurable (oyRescaledOrderMeanIndicator N m t x y) := by
  let β := oyDiffusiveTemperature N
  let b := (oyDiffusiveRank N y t).toNat
  let k := oyDiffusiveCount N 0 x t y
  have : SFinite (oyJumpLaw k 0 t) := by unfold oyJumpLaw; infer_instance
  exact ((measurable_orderedOccupationProduct m
    (measurable_oyRescaledPathIndicator N β b k 0 t)).stronglyMeasurable.integral_prod_left'
    (μ := oyJumpLaw k 0 t)).measurable

private theorem measurableSet_all_times_mem_Ioo (m : ℕ) (t : ℝ) :
    MeasurableSet {z : Fin m → ℝ × ℝ | ∀ i, (z i).2 ∈ Ioo 0 t} := by
  rw [show {z : Fin m → ℝ × ℝ | ∀ i, (z i).2 ∈ Ioo 0 t} =
      ⋂ i, (fun z : Fin m → ℝ × ℝ ↦ (z i).2) ⁻¹' Ioo 0 t by ext z; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i).snd

theorem measurable_oyRescaledInteriorOrderCoefficient (N m : ℕ) (t x y : ℝ) :
    Measurable (oyRescaledInteriorOrderCoefficient N m t x y) := by
  unfold oyRescaledInteriorOrderCoefficient
  exact Measurable.ite (measurableSet_all_times_mem_Ioo m t)
    (measurable_oyRescaledOrderMeanIndicator N m t x y) measurable_const

private theorem measurable_oyNormalizedSHEOrderKernel (m : ℕ) (t x y : ℝ) :
    Measurable (oyNormalizedSHEOrderKernel m t x y) :=
  ((measurable_kernelChain (fullSHEKernelBound t).measurable m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).div_const _

theorem oyRescaledInteriorOrderCoefficient_nonneg (N m : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) : 0 ≤ oyRescaledInteriorOrderCoefficient N m t x y z := by
  unfold oyRescaledInteriorOrderCoefficient
  split
  · apply integral_nonneg
    intro u
    refine indicator_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ ?_) _
    unfold oyRescaledPathIndicator oyWickPathIndicator oyDiffusiveTemperature
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  · exact le_rfl

private theorem oyNormalizedSHEOrderKernel_nonneg (m : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ)
    (z : Fin m → ℝ × ℝ) : 0 ≤ oyNormalizedSHEOrderKernel m t x y z :=
  div_nonneg (kernelChain_nonneg (fullSHEKernelBound t).nonneg ht _) (heatKernel_nonneg ..)

theorem oyRescaledInteriorOrderCoefficient_eq_zero_of_time {m : ℕ} (N : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) (hz : Prod.snd ∘ z ∉ oyJumpSimplex m 0 t) :
    oyRescaledInteriorOrderCoefficient N m t x y z = 0 := by
  unfold oyRescaledInteriorOrderCoefficient
  split
  next h =>
    unfold oyRescaledOrderMeanIndicator
    simp only [indicator_of_notMem (show z ∉ orderedSimplex m from fun hO ↦ hz ⟨hO,h⟩),integral_zero]
  next _ => rfl

private theorem oyNormalizedSHEOrderKernel_eq_zero_of_time {m : ℕ} (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) (hz : Prod.snd ∘ z ∉ oyJumpSimplex m 0 t) :
    oyNormalizedSHEOrderKernel m t x y z = 0 := by
  unfold oyNormalizedSHEOrderKernel
  rw [show kernelChain fullChainKernel m (x,0) (y,t) z = 0 from
    not_ne_iff.mp (fun h ↦ hz (kernelChain_nonzero_timeOrder h)),zero_div]

private noncomputable def oyHigherTimeWeight (m : ℕ) (t : ℝ) : (Fin m → ℝ) → ℝ :=
  (oyJumpSimplex m 0 t).indicator (oyInverseSqrtGapProduct 0 t)

private theorem measurable_oyHigherTimeWeight (m : ℕ) (t : ℝ) :
    Measurable (oyHigherTimeWeight m t) := by
  apply Measurable.indicator _ (isOpen_oyJumpSimplex m 0 t).measurableSet
  unfold oyInverseSqrtGapProduct
  refine Finset.measurable_prod _ fun i _ ↦ (measurable_gapPower _).comp ?_
  have hτ (j : Fin (m+2)) : Measurable (fun u : Fin m → ℝ ↦ oyPathTimes 0 t u j) := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact measurable_const
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa only [oyPathTimes,Fin.cons_succ,Fin.snoc_last] using
          (measurable_const (a := t) : Measurable (fun _ : Fin m → ℝ ↦ t))
      · simpa only [oyPathTimes,Fin.cons_succ,Fin.snoc_castSucc] using measurable_pi_apply j
  exact (hτ i.succ).sub (hτ i.castSucc)

private theorem oyHigherTimeWeight_nonneg (m : ℕ) (t : ℝ) (q : Fin m → ℝ) :
    0 ≤ oyHigherTimeWeight m t q :=
  indicator_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) _

private theorem exists_eventually_oyRescaledInteriorOrderCoefficient_le {m : ℕ} {t : ℝ}
    (ht : 0 < t) (x y : ℝ) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ z : Fin m → ℝ × ℝ,
      oyRescaledInteriorOrderCoefficient N m t x y z ≤ C*oyHigherTimeWeight m t (Prod.snd ∘ z) := by
  obtain ⟨D,hD,hM⟩ := exists_oyPoissonBridgeCountMass_le_timeEnvelope
  let k (N : ℕ) := oyDiffusiveCount N 0 x t y
  let C := Real.exp 1*(D*√t)^(m+1)*(√(2/t))^m
  have hC : 0 ≤ C := by positivity
  have hScale := (oyDiffusiveCount_scaling (x := x) (y := y) ht).2.1
  have hLow : ∀ᶠ N in atTop, t/2 < (k N:ℝ)/N :=
    hScale.eventually_const_lt (by linarith : t/2 < t-0)
  refine ⟨C,?_⟩
  filter_upwards [eventually_oyDiffusiveEndpointRanks ht x y,hLow] with N hRanks hLow
  intro z
  let q := Prod.snd ∘ z
  by_cases hq : q ∈ oyJumpSimplex m 0 t
  · have hI : ∀ i, (z i).2 ∈ Ioo 0 t := hq.2
    rw [oyRescaledInteriorOrderCoefficient,ite_eq_left hI,
      oyRescaledOrderMeanIndicator_eq_multinomial N m ht hq.1 hI hRanks.2.1 hRanks.2.2]
    split
    next hA =>
      let ρ := oyNoiseCutRanks N t x y z
      have hStart : ρ 0-ρ (Fin.last (m+1)) = (k N:ℤ) := by
        dsimp only [ρ]
        rw [oyNoiseCutRanks_zero,oyNoiseCutRanks_last]
        exact (Int.toNat_of_nonneg (sub_nonneg.mpr hRanks.2.2)).symm
      have hCount : ∑ i, oyRankGapCounts ρ i = k N := sum_oyRankGapCounts hA hStart
      have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hRanks.1
      have hk : 0 < (k N:ℝ) := by
        have h := (lt_div_iff₀ hN).mp hLow
        exact (mul_pos (half_pos ht) hN).trans h
      have hnk : 0 < k N := Nat.cast_pos.mp hk
      have hR : √(N:ℝ)/√(k N:ℝ) ≤ √(2/t) := by
        rw [← Real.sqrt_div hN.le]
        apply Real.sqrt_le_sqrt
        have h := (lt_div_iff₀ hN).mp hLow
        apply (div_le_div_iff₀ hk ht).mpr
        linarith
      have hF : oyMultiCutFractions (oyNoiseCutTimes t z) = oyCutFractions 0 t q := by
        unfold oyMultiCutFractions oyCutFractions
        rw [oyNoiseCutTimes_zero,oyNoiseCutTimes_last]
        rfl
      rw [hF,oyHigherTimeWeight,indicator_of_mem hq]
      calc
        _ ≤ (√(N:ℝ))^m*oyPoissonBridgeTimeEnvelope D (k N) 0 t q :=
          mul_le_mul_of_nonneg_left (hM m _ hnk ht q hq _ hCount) (by positivity)
        _ = Real.exp 1*(D*√t)^(m+1)*(√(N:ℝ)/√(k N:ℝ))^m*oyInverseSqrtGapProduct 0 t q := by
          unfold oyPoissonBridgeTimeEnvelope
          rw [sub_zero,pow_succ,div_pow,div_pow]
          field_simp [(Real.sqrt_pos_of_pos hk).ne']
          ring
        _ ≤ _ := by
          have hW : 0 ≤ oyInverseSqrtGapProduct 0 t q := prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hR m) (by positivity)) hW
    next _ => exact mul_nonneg hC (oyHigherTimeWeight_nonneg m t q)
  · rw [oyRescaledInteriorOrderCoefficient_eq_zero_of_time N t x y z hq]
    exact mul_nonneg hC (oyHigherTimeWeight_nonneg m t q)

private theorem integrable_weighted_of_cut_mass {m : ℕ} {t : ℝ} (ht : 0 < t)
    {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} (hM : Measurable F) (h₀ : ∀ p, 0 ≤ F p)
    (hMass : ∀ q ∈ oyJumpSimplex m 0 t, Integrable (fun z : Fin m → ℝ ↦ F (z,q)) ∧
      (∫ z : Fin m → ℝ, F (z,q)) = 1) :
    Integrable (fun p ↦ oyHigherTimeWeight m t p.2*F p) ∧
      (∫ p, oyHigherTimeWeight m t p.2*F p) = ∫ q, oyHigherTimeWeight m t q := by
  let W := oyHigherTimeWeight m t
  let G (p : (Fin m → ℝ) × (Fin m → ℝ)) := W p.2 * F p
  have hW : Integrable W := (integral_oyInverseSqrtGapProduct m ht).1.integrable_indicator
    (isOpen_oyJumpSimplex m 0 t).measurableSet
  have hI (q : Fin m → ℝ) : Integrable (fun z : Fin m → ℝ ↦ G (z,q)) := by
    by_cases hq : q ∈ oyJumpSimplex m 0 t
    · exact (hMass q hq).1.const_mul (W q)
    · simp [G,W,oyHigherTimeWeight,indicator_of_notMem hq]
  have hSec (q : Fin m → ℝ) : (∫ z : Fin m → ℝ, G (z,q)) = W q := by
    change (∫ z : Fin m → ℝ, W q * F (z,q)) = _
    rw [integral_const_mul]
    by_cases hq : q ∈ oyJumpSimplex m 0 t
    · rw [(hMass q hq).2,mul_one]
    · simp [W,oyHigherTimeWeight,indicator_of_notMem hq]
  have hGM : Measurable G := ((measurable_oyHigherTimeWeight m t).comp measurable_snd).mul hM
  have hGI : Integrable G := by
    refine (integrable_prod_iff' hGM.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hI,hW.congr (ae_of_all _ fun q ↦ ?_)⟩
    have hz (z : Fin m → ℝ) : 0 ≤ G (z,q) := mul_nonneg (oyHigherTimeWeight_nonneg m t q) (h₀ _)
    simp_rw [fun z : Fin m → ℝ ↦ Real.norm_of_nonneg (hz z)]
    exact (hSec q).symm
  exact ⟨hGI,(integral_prod_symm G hGI).trans (integral_congr_ae (ae_of_all _ hSec))⟩

/-- At every fixed order, the interior coefficient converges in square
integral with respect to the common spacetime product measure. -/
theorem tendsto_integral_sq_sub_oyRescaledInteriorOrderCoefficient {t : ℝ} (ht : 0 < t)
    (x y : ℝ) (m : ℕ) :
    Tendsto (fun N : ℕ ↦ ∫ z, (oyRescaledInteriorOrderCoefficient N m t x y z-
      oyNormalizedSHEOrderKernel m t x y z)^2) atTop (𝓝 0) := by
  let Z (p : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) := (p.1 i,p.2 i)
  let F (N : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) := oyRescaledInteriorOrderCoefficient N m t x y (Z p)
  let G (p : (Fin m → ℝ) × (Fin m → ℝ)) := oyNormalizedSHEOrderKernel m t x y (Z p)
  let W (p : (Fin m → ℝ) × (Fin m → ℝ)) := oyHigherTimeWeight m t p.2
  have hZ : MeasurePreserving Z volume volume := measurePreserving_zipSpaceTime m
  have hFm (N : ℕ) : Measurable (F N) := (measurable_oyRescaledInteriorOrderCoefficient N m t x y).comp hZ.measurable
  have hGm : Measurable G := (measurable_oyNormalizedSHEOrderKernel m t x y).comp hZ.measurable
  have hWm : Measurable W := (measurable_oyHigherTimeWeight m t).comp measurable_snd
  have hF₀ (N : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) : 0 ≤ F N p :=
    oyRescaledInteriorOrderCoefficient_nonneg N m t x y _
  have hG₀ (p : (Fin m → ℝ) × (Fin m → ℝ)) : 0 ≤ G p :=
    oyNormalizedSHEOrderKernel_nonneg m ht x y _
  have hW₀ (p : (Fin m → ℝ) × (Fin m → ℝ)) : 0 ≤ W p := oyHigherTimeWeight_nonneg m t _
  have hGmass := integrable_weighted_of_cut_mass ht hGm hG₀
    (fun q hq ↦ integrable_integral_oyNormalizedSHEOrderKernel_space ht x y hq)
  have hMass : ∀ᶠ N in atTop, Integrable (fun p ↦ W p*F N p) ∧
      (∫ p, W p*F N p) = ∫ p, W p*G p := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    refine (integrable_weighted_of_cut_mass ht (hFm N) (hF₀ N) ?_).imp id
      (fun h ↦ h.trans hGmass.2.symm)
    intro q hq
    simp only [F,Z,oyRescaledInteriorOrderCoefficient,ite_eq_left hq.2]
    exact integrable_integral_oyRescaledOrderMeanIndicator_space hN ht x y hq
  have hLim (p : (Fin m → ℝ) × (Fin m → ℝ)) : Tendsto (fun N ↦ F N p) atTop (𝓝 (G p)) := by
    by_cases hp : p.2 ∈ oyJumpSimplex m 0 t
    · have hI : ∀ i, (Z p i).2 ∈ Ioo 0 t := hp.2
      simpa only [F,G,oyRescaledInteriorOrderCoefficient,ite_eq_left hI] using
        tendsto_oyRescaledOrderMeanIndicator ht (Z p) hp.1 hI (x := x) (y := y)
    · have hF (N : ℕ) : F N p = 0 := oyRescaledInteriorOrderCoefficient_eq_zero_of_time N t x y _ hp
      have hG : G p = 0 := oyNormalizedSHEOrderKernel_eq_zero_of_time t x y _ hp
      simp only [hF,hG,tendsto_const_nhds]
  obtain ⟨C,hFbound⟩ := exists_eventually_oyRescaledInteriorOrderCoefficient_le (m := m) ht x y
  have hFb : ∀ᶠ N in atTop, ∀ p, F N p ≤ C*W p := hFbound.mono fun _ h p ↦ h (Z p)
  have hGb (p : (Fin m → ℝ) × (Fin m → ℝ)) : G p ≤ C*W p :=
    le_of_tendsto (hLim p) (hFb.mono fun _ h ↦ h p)
  refine (tendsto_integral_sq_sub_of_weighted_mass hFm hGm hWm hF₀ hG₀ hW₀
    hGmass.1 hMass hLim hGb hFb).2.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
  let H (z : Fin m → ℝ × ℝ) :=
    (oyRescaledInteriorOrderCoefficient N m t x y z-oyNormalizedSHEOrderKernel m t x y z)^2
  change (∫ p, H (Z p)) = ∫ z, H z
  have hHm : Measurable H := ((measurable_oyRescaledInteriorOrderCoefficient N m t x y).sub
    (measurable_oyNormalizedSHEOrderKernel m t x y)).pow_const 2
  rw [← integral_map hZ.measurable.aemeasurable hHm.aestronglyMeasurable,hZ.map_eq]

end HalfSpaceKPZ.Polymer
