module

public import HalfSpaceKPZ.Polymer.LandscapeCompactInitialRewards
public import HalfSpaceKPZ.Polymer.LandscapeBrownianRewardTruncation
public import HalfSpaceKPZ.Probability.Limits
public import HalfSpaceKPZ.Probability.CompactUniformDensityLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Whole-line variational limits under parabolic source envelopes -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Full-line positive-temperature rewards. -/
@[expose] def landscapeWholeLineLogRewards {ι : Type*} (β : ℝ) (y : ι → ℝ)
    (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) : ι → ℝ :=
  fun i ↦ log (∫ x : ℝ, exp (β*landscapeInitialRewardSlice (y i) p x))/β

theorem measurable_landscapeWholeLineLogRewards {ι : Type*} [Fintype ι]
    (β : ℝ) (y : ι → ℝ) : Measurable (landscapeWholeLineLogRewards β y) := by
  apply Measurable.of_eval
  intro i
  have mF : Measurable (fun q : ((C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) × ℝ) ↦
      exp (β*landscapeInitialRewardSlice (y i) q.1 q.2)) :=
    ((continuous_eval.comp (((continuous_landscapeInitialRewardSlice (y i)).comp continuous_fst).prodMk
      continuous_snd)).measurable.const_mul β).exp
  exact (measurable_log.comp (mF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).div_const β

/-- Measurable variational rewards obtained as suprema over exhausting
compact intervals. They equal the whole-line suprema whenever finite. -/
@[expose] def landscapeWholeLineMaxRewards {ι : Type*} (y : ι → ℝ)
    (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) : ι → ℝ :=
  fun i ↦ ⨆ m : ℕ, landscapeCompactInitialMaxRewards (fun _ ↦ -((m:ℝ)+1)) (fun _ ↦ (m:ℝ)+1) y p i

theorem measurable_landscapeWholeLineMaxRewards {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    Measurable (landscapeWholeLineMaxRewards y) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.iSup
  intro m
  exact (measurable_pi_apply i).comp
    (continuous_landscapeCompactInitialMaxRewards (fun _ ↦ -((m:ℝ)+1)) (fun _ ↦ (m:ℝ)+1) y).measurable

private theorem exists_sSup_range_eq_compact_of_parabolic_bound (f : C(ℝ,ℝ))
    {a : ℝ} (ha : 0 < a) (U : ℝ) (hU : ∀ x, f x ≤ U-a*x^2) :
    ∃ R ≥ (1:ℝ), ∀ r ≥ R, sSup (f '' Icc (-r) r) = sSup (range f) := by
  let R := max 1 (√(max 0 ((U-f 0)/a)))
  have hR : 1 ≤ R := le_max_left ..
  have hU' : U-f 0 ≤ a*R^2 := by
    have hr : √(max 0 ((U-f 0)/a)) ≤ R := le_max_right ..
    have hSq := pow_le_pow_left₀ (sqrt_nonneg _) hr 2
    rw [sq_sqrt (le_max_left _ _)] at hSq
    exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hSq) |>.trans_eq (mul_comm _ _)
  refine ⟨R,hR,?_⟩
  intro r hr
  have hr' : 0 ≤ r := (zero_le_one.trans hR).trans hr
  have hb : BddAbove (range f) :=
    ⟨U,by rintro _ ⟨x,rfl⟩; exact (hU x).trans (sub_le_self _ (by positivity))⟩
  have hz : f 0 ∈ f '' Icc (-r) r := ⟨0,⟨neg_nonpos.mpr hr',hr'⟩,rfl⟩
  have hs : (f '' Icc (-r) r).Nonempty := ⟨f 0,hz⟩
  have hImg : f '' Icc (-r) r ⊆ range f := image_subset_range ..
  apply le_antisymm (csSup_le_csSup hb hs hImg)
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ Icc (-r) r
  · exact le_csSup (hb.mono hImg) ⟨x,hx,rfl⟩
  · have hAbs : r ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
    have hX : R^2 ≤ x^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (zero_le_one.trans hR) (hr.trans hAbs) 2
    have hx' : f x ≤ f 0 := by
      have h := hU'.trans (mul_le_mul_of_nonneg_left hX ha.le)
      linarith only [h,hU x]
    exact hx'.trans (le_csSup (hb.mono hImg) hz)

/-- Under a quadratic penalty on each slice, the whole-line reward is
the true supremum. The compact approximants are eventually equal to it. -/
theorem eventually_landscapeCompactInitialMaxRewards_eq_wholeLine {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) {a : ℝ} (ha : 0 < a)
    (hU : ∀ i, ∃ U : ℝ, ∀ x : ℝ, landscapeInitialRewardSlice (y i) p x ≤ U-a*x^2) :
    (∀ i, landscapeWholeLineMaxRewards y p i = sSup (range (landscapeInitialRewardSlice (y i) p))) ∧
      ∀ᶠ m : ℕ in atTop, landscapeCompactInitialMaxRewards (fun _ ↦ -((m:ℝ)+1))
        (fun _ ↦ (m:ℝ)+1) y p = landscapeWholeLineMaxRewards y p := by
  have hEq (i : ι) : ∀ᶠ m : ℕ in atTop,
      landscapeCompactInitialMaxRewards (fun _ ↦ -((m:ℝ)+1)) (fun _ ↦ (m:ℝ)+1) y p i =
        sSup (range (landscapeInitialRewardSlice (y i) p)) := by
    obtain ⟨U,hU⟩ := hU i
    obtain ⟨R,_,hR⟩ := exists_sSup_range_eq_compact_of_parabolic_bound
      (landscapeInitialRewardSlice (y i) p) ha U hU
    have h : Tendsto (fun m : ℕ ↦ (m:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually_ge_atTop R] with m hm
    exact hR _ hm
  have hWhole (i : ι) :
      landscapeWholeLineMaxRewards y p i = sSup (range (landscapeInitialRewardSlice (y i) p)) := by
    obtain ⟨U,hU⟩ := hU i
    let f := landscapeInitialRewardSlice (y i) p
    have hf : BddAbove (range f) :=
      ⟨U,by rintro _ ⟨x,rfl⟩; exact (hU x).trans (sub_le_self _ (by positivity))⟩
    have hl (m : ℕ) : sSup (f '' Icc (-((m:ℝ)+1)) ((m:ℝ)+1)) ≤ sSup (range f) := by
      have hm : 0 ≤ (m:ℝ)+1 := by positivity
      exact csSup_le_csSup hf ⟨f 0,0,⟨neg_nonpos.mpr hm,hm⟩,rfl⟩ (image_subset_range ..)
    obtain ⟨m,hm⟩ := (hEq i).exists
    let g (l : ℕ) := sSup (f '' Icc (-((l:ℝ)+1)) ((l:ℝ)+1))
    have hg : BddAbove (range g) := ⟨_,by rintro _ ⟨l,rfl⟩; exact hl l⟩
    change g m = sSup (range f) at hm
    exact le_antisymm (ciSup_le hl) (hm.symm.trans_le (le_ciSup hg m))
  refine ⟨hWhole,?_⟩
  filter_upwards [eventually_all.mpr hEq] with m hm
  funext i
  rw [hWhole,hm i]

/-- Whole-line variational convergence retains a continuous scalar mark
of the initial path under the same quadratic upper envelope bounds. -/
theorem tendstoInDistribution_landscapeWholeLineRewards_marked {ι : Type*} [Fintype ι]
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (y : ι → ℝ)
    (mark : C(ℝ,ℝ) → ℝ) (cMark : Continuous mark)
    (ν : ProbabilityMeasure C(ℝ,ℝ)) {μs : ℕ → ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    {μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)} (hμ : Tendsto μs atTop (𝓝 μ))
    {a : ℝ} (ha : 0 < a)
    (hU : ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : ℝ, ∀ᶠ n in atTop,
      (ν.prod (μs n)).toMeasure {p | ∃ i x, U-a*x^2 < landscapeInitialRewardSlice (y i) p x} ≤ ε)
    (hL : ∀ᵐ p ∂(ν.prod μ).toMeasure,
      ∀ i, ∃ U : ℝ, ∀ x, landscapeInitialRewardSlice (y i) p x ≤ U-a*x^2) :
    TendstoInDistribution (fun n p ↦ (mark p.1,landscapeWholeLineLogRewards (β n) y p)) atTop
      (fun p ↦ (mark p.1,landscapeWholeLineMaxRewards y p))
      (fun n ↦ (ν.prod (μs n)).toMeasure) (ν.prod μ).toMeasure := by
  classical
  let P := C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)
  let ρ (n : ℕ) := ν.prod (μs n)
  let ρ₀ := ν.prod μ
  let r (j : ℕ) : ℝ := (j:ℝ)+1
  let W (j : ℕ) (p : P) := (mark p.1,landscapeCompactInitialMaxRewards (fun _ ↦ -r j) (fun _ ↦ r j) y p)
  let X (j n : ℕ) (p : P) := (mark p.1,landscapeCompactInitialLogRewards (β n) (fun _ ↦ -r j) (fun _ ↦ r j) y p)
  let Soft (n : ℕ) (p : P) := (mark p.1,landscapeWholeLineLogRewards (β n) y p)
  let Hard (p : P) := (mark p.1,landscapeWholeLineMaxRewards y p)
  have mMark : Measurable (fun p : P ↦ mark p.1) := cMark.measurable.comp measurable_fst
  have mW j : Measurable (W j) := mMark.prodMk (continuous_landscapeCompactInitialMaxRewards _ _ y).measurable
  have mX j n : Measurable (X j n) := mMark.prodMk (measurable_landscapeCompactInitialLogRewards _ _ _ _)
  have hC (j : ℕ) : TendstoInDistribution (X j) atTop (W j) (fun n ↦ (ρ n).toMeasure) ρ₀.toMeasure := by
    refine ⟨fun n ↦ (mX j n).aemeasurable,(mW j).aemeasurable,?_⟩
    have hR : 0 < r j := by unfold r; positivity
    have h := tendsto_probabilityMeasure_landscapeCompactInitialRewards_joint hβ _ _ y
      (fun _ ↦ neg_lt_self_iff.mpr hR) ν hμ
    let A (p : C(ℝ,ℝ) × (ι → ℝ)) := (mark p.1,p.2)
    have cA : Continuous A := (cMark.comp continuous_fst).prodMk continuous_snd
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h cA
    have hMap (ρ' : ProbabilityMeasure P) (V : P → ι → ℝ) (mV : Measurable V) :
        (ρ'.map (fun p ↦ (p.1,V p))).map A = ρ'.map (fun p ↦ (mark p.1,V p)) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map cA.measurable (measurable_fst.prodMk mV)]
      rfl
    have he (n : ℕ) : ((ρ n).toMeasure.map (X j n)).toProbabilityMeasure = (ρ n).map (X j n) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      rfl
    have he₀ : (ρ₀.toMeasure.map (W j)).toProbabilityMeasure = ρ₀.map (W j) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      rfl
    have hMaps (n : ℕ) := hMap (ρ n) (landscapeCompactInitialLogRewards (β n)
      (fun _ ↦ -r j) (fun _ ↦ r j) y) (measurable_landscapeCompactInitialLogRewards _ _ _ _)
    have hMap₀ := hMap ρ₀ (landscapeCompactInitialMaxRewards (fun _ ↦ -r j) (fun _ ↦ r j) y)
      (continuous_landscapeCompactInitialMaxRewards _ _ _).measurable
    change Tendsto (fun n ↦ ((ρ n).map (fun p ↦ (p.1,(X j n p).2))).map A) atTop
      (𝓝 ((ρ₀.map (fun p ↦ (p.1,(W j p).2))).map A)) at hh
    change ((ρ₀.map (fun p ↦ (p.1,(W j p).2))).map A) = ρ₀.map (W j) at hMap₀
    rw [hMap₀] at hh
    simp only [he,he₀]
    exact hh.congr hMaps
  have hD : TendstoInDistribution W atTop Hard
      (fun _ ↦ ρ₀.toMeasure) ρ₀.toMeasure := by
    apply tendstoInDistribution_of_ae_tendsto (fun j ↦ (mW j).aemeasurable)
      (mMark.prodMk (measurable_landscapeWholeLineMaxRewards y)).aemeasurable
    filter_upwards [hL] with p hp
    have he : (fun j ↦ W j p) =ᶠ[atTop] fun _ ↦ Hard p :=
      (eventually_landscapeCompactInitialMaxRewards_eq_wholeLine y p ha hp).2.mono
        fun _ h ↦ congrArg (fun v ↦ (mark p.1,v)) h
    exact tendsto_const_nhds.congr' he.symm
  refine tendstoInDistribution_of_convergenceTogether
    (fun n ↦ mMark.prodMk (measurable_landscapeWholeLineLogRewards (β n) y)) mX hC hD ?_
  intro δ hδ ε hε
  let η := ENNReal.ofReal (ε/2)
  have hη : 0 < η := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨U,hUpper⟩ := hU η hη
  have hρ : Tendsto ρ atTop (𝓝 ρ₀) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hμ)
  let := upgradeIsCompletelyMetrizable P
  have hK := hρ.isCompact_insert_range
  have hSub : closure (range ρ) ⊆ insert ρ₀ (range ρ) :=
    closure_minimal (subset_insert _ _) hK.isClosed
  have hT := isTightMeasureSet_of_isCompact_closure (hK.of_isClosed_subset isClosed_closure hSub)
  obtain ⟨K,hCompact,hTails⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT η hη
  have hB (i : ι) : ∃ B : ℝ, ∀ p ∈ K, ∀ x ∈ Icc (-1:ℝ) 1,
      -B ≤ landscapeInitialRewardSlice (y i) p x := by
    have hFun : Continuous (fun q : P × ℝ ↦ landscapeInitialRewardSlice (y i) q.1 q.2) :=
      continuous_eval.comp (((continuous_landscapeInitialRewardSlice (y i)).comp continuous_fst).prodMk
        continuous_snd)
    obtain ⟨L,hL⟩ := ((hCompact.prod isCompact_Icc).image hFun).bddBelow
    exact ⟨-L,fun p hp x hx ↦ by
      rw [neg_neg]
      exact hL ⟨(p,x),⟨hp,hx⟩,rfl⟩⟩
  choose B hB using hB
  let B₀ := ∑ i : ι, |B i|
  have hB₀ (i : ι) : B i ≤ B₀ :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (B j)) (Finset.mem_univ i))
  obtain ⟨R,_,hR⟩ := exists_laplaceReward_truncationRadius_of_parabolic_envelopes ha U B₀
  have hRadius : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hInv := (tendsto_inv_atTop_zero.comp hβ).const_mul (log 2)
  have hError : Tendsto (fun n ↦ log 2/β n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using hInv
  filter_upwards [hRadius.eventually_ge_atTop R] with j hj
  filter_upwards [hUpper,hβ.eventually_ge_atTop 1,hError.eventually_lt_const hδ]
    with n hUₙ hβₙ hSmall
  let Bad := {p : P | ∃ i x, U-a*x^2 < landscapeInitialRewardSlice (y i) p x}
  have hInc : {p : P | δ ≤ dist (X j n p) (Soft n p)} ⊆ Bad ∪ Kᶜ := by
    intro p hp
    by_contra h
    have hEnv (i : ι) (x : ℝ) : landscapeInitialRewardSlice (y i) p x ≤ U-a*x^2 :=
      le_of_not_gt (fun hx ↦ h (Or.inl ⟨i,x,hx⟩))
    have hpK : p ∈ K := by by_contra hk; exact h (Or.inr hk)
    have hErr (i : ι) : dist ((X j n p).2 i) ((Soft n p).2 i) < δ := by
      have hI := hR (r j) hj (β n) hβₙ _ (landscapeInitialRewardSlice (y i) p).continuous
        (hEnv i) (fun x hx ↦ (neg_le_neg (hB₀ i)).trans (hB i p hpK x hx))
      have hLo : 0 ≤ landscapeWholeLineLogRewards (β n) y p i - (X j n p).2 i := hI.1
      change dist (landscapeCompactInitialLogRewards (β n) (fun _ ↦ -r j) (fun _ ↦ r j) y p i)
        (landscapeWholeLineLogRewards (β n) y p i) < δ
      rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg hLo]
      exact hI.2.trans_lt hSmall
    have hDist : dist (X j n p) (Soft n p) = dist (X j n p).2 (Soft n p).2 := by
      rw [Prod.dist_eq]
      change max (dist (mark p.1) (mark p.1)) _ = _
      rw [dist_self,max_eq_right dist_nonneg]
    exact (not_lt_of_ge hp) (hDist.trans_lt ((dist_pi_lt_iff hδ).mpr hErr))
  change (ρ n).toMeasure.real _ ≤ ε
  have hU' : (ρ n).toMeasure.real Bad ≤ ε/2 :=
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hUₙ).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  have hK' : (ρ n).toMeasure.real Kᶜ ≤ ε/2 :=
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
      (hTails _ ⟨ρ n,mem_range_self n,rfl⟩)).trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)
  exact ((measureReal_mono hInc).trans (measureReal_union_le _ _)).trans (by linarith only [hU',hK'])

end HalfSpaceKPZ.Polymer
