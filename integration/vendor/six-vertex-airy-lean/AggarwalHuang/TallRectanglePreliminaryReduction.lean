import AggarwalHuang.TallRectangleLowerBoundary
import AggarwalHuang.TallRectangleCouplingScales
import AggarwalHuang.TallRectangleCouplingConditional

/-!
# The quantitative comparison in Theorem 12.4

Proposition 12.13 yields improved Hölder regularity on the boundary
rectangle event. Full path locations and the conditional Markov
estimate then give ICE on the exterior. Corollary 12.10(1) gives the
preliminary coupling, whose rank and discrepancy scales are improved
to those needed in Theorem 12.4.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private def couplingFailureRate (C c : ℝ) (k : ℕ) : ℝ :=
  C*Real.exp (-c*(Real.log (k:ℝ))^2)

private theorem couplingFailureRate_tendsto (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (couplingFailureRate C c) atTop (𝓝 0) := by
  have hLog : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSq := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hLog
  unfold couplingFailureRate
  simpa only [Function.comp_def,mul_zero] using
    (Real.tendsto_exp_atBot.comp (hSq.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C

/-- The specialization of Proposition 12.13 used in Theorem 12.4. -/
def HasTallImprovedHolderEstimate (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∃ R ≥ 4, ∃ C > 1, ∃ M > 0, ∃ c > 0,
    ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q → ∀ᶠ k : ℕ in atTop,
      let L := tallExactAspect q
      let N := (tallExactAspectRoot q)^3*k
      let n := ⌈L^((2:ℝ)^(-(2000:ℤ)))*(k:ℝ)⌉₊
      μ (boundaryTallRectangleEvent N k 4 B L \
        tallImprovedHolderEvent k n L 1 2 (3/8) R ((2:ℝ)^14)) ≤
          ENNReal.ofReal (couplingFailureRate M c k)

/-- The full path-location bound from Lemma 12.6 on the smaller time
window and for the reference ranks. -/
def HasTallPathLocationEstimate (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∃ C > 1, ∃ M > 0, ∃ c > 0,
    ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q → ∀ᶠ k : ℕ in atTop,
      let N := (tallExactAspectRoot q)^3*k
      let n := q^((2:ℕ)^1001)*k
      μ (boundaryTallRectangleEvent N k 4 B (tallExactAspect q) \
        tallPathLocationEvent k n 2 (192*B^3)) ≤ ENNReal.ofReal (couplingFailureRate M c k)

/-- Corollary 12.10(1) at the parameters used in §12.4. It starts with an
already fixed exterior satisfying the conditional initial coupling
estimate. -/
def HasTallPreliminaryUpperCoupling : Prop :=
  ∀ B ≥ 1, ∀ R ≥ 4, ∃ ζ ∈ Icc ((2:ℝ)^(-(250:ℤ))) 1,
    ∀ ξ ∈ Ioo (0:ℝ) (1/2), ∀ Ξ ≥ 1, ∃ C > 1, ∃ K > 0, ∃ M > 0, ∃ c > 0,
      ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q →
      (tallExactAspect q)^(4*(2:ℝ)^14*tallRectangleChi/ζ) ≤ tallExactReferenceAspect q →
      ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, m+1 = q^((2:ℕ)^1001)*k → ∀ X : Ensemble,
        StrictlyOrdered X →
        let a := -2*onScaleTime k
        let b := 2*onScaleTime k
        let κ := avoidanceBlockMeasure 1 a b 0 m X
        let Q := freeOrderedBridgeMeasure (fun i => X i.val a/tallBridgeUnitScale k)
          (fun i => X i.val b/tallBridgeUnitScale k)
        κ.real (tallInitialCouplingBlockEvent k m (tallExactAspect q) 1 B (3/8) R ((2:ℝ)^14))ᶜ ≤
          couplingFailureRate Ξ ξ k →
        ∃ γ : ProbabilityMeasure (BridgeFamily (m+1) × Block m),
          γ.toMeasure.fst = Q ∧ γ.toMeasure.snd = κ ∧
            γ.toMeasure.real {p | tallBlockUpperRelation k
              ⌈(tallExactReferenceAspect q)^(3*ζ/2:ℝ)*(k:ℝ)⌉₊
              (K*(tallExactReferenceAspect q)^(-ζ/8:ℝ)) p}ᶜ ≤ couplingFailureRate M c k

private theorem referenceCount_le_holderCount {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    q^((2:ℕ)^1001)*k ≤ ⌈(tallExactAspect q)^((2:ℝ)^(-(2000:ℤ)))*(k:ℝ)⌉₊ := by
  rw [← tallExactAspect_referenceCount]
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (tallExactAspect_one_le hq)
  exact (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (-3000:ℤ) ≤ -2000))

private theorem couplingFailureRate_le_mul
    {M Ξ c ξ : ℝ} (hM : M ≤ Ξ) (hc : 2*ξ ≤ c) (hΞ : 0 ≤ Ξ) (k : ℕ) :
    couplingFailureRate M c k ≤ couplingFailureRate Ξ ξ k*couplingFailureRate 1 ξ k := by
  rw [couplingFailureRate,couplingFailureRate,couplingFailureRate,one_mul,mul_assoc,← Real.exp_add]
  apply mul_le_mul hM (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) hΞ
  have h := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log (k:ℝ)))
  linarith

private theorem outerExterior_le_inner {k m N : ℕ} (hk : 0 < k) (hN : m+1 ≤ N) :
    exteriorSigma 0 (N-1) (-4*onScaleTime k) (4*onScaleTime k) ≤
      exteriorSigma 0 m (-2*onScaleTime k) (2*onScaleTime k) := by
  have hRank : m ≤ N-1 := by omega
  change (⨆ (i : ℕ) (t : ℝ) (_ : ¬ (i ∈ Icc 0 (0+(N-1)) ∧
      t ∈ Ioo (-4*onScaleTime k) (4*onScaleTime k))),
      MeasurableSpace.comap (fun X : Ensemble => X i t) (inferInstance : MeasurableSpace ℝ)) ≤ _
  apply iSup_le
  intro i
  apply iSup_le
  intro t
  apply iSup_le
  intro h
  exact (measurable_eval_exterior 0 m i (-2*onScaleTime k) (2*onScaleTime k) t
    (fun hIn => h ⟨⟨hIn.1.1,by simpa only [zero_add] using
      (show i ≤ N-1 from (by simpa only [zero_add] using hIn.1.2 : i ≤ m).trans hRank)⟩,
      ⟨by linarith only [hIn.2.1,onScaleTime_pos hk],
        by linarith only [hIn.2.2,onScaleTime_pos hk]⟩⟩)).comap_le

/-- Theorem 12.4 on the exact aspects used for Proposition 16.1, from
the two path estimates and the preliminary conditional coupling. -/
theorem hasTallBoundaryRemovalEstimate_of_preliminary
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hHolder : HasTallImprovedHolderEstimate μ) (hLoc : HasTallPathLocationEstimate μ)
    (hPre : HasTallPreliminaryUpperCoupling) : HasTallBoundaryRemovalEstimate μ := by
  apply hasTallBoundaryRemovalEstimate_of_upper hG.2.1
  intro B hB
  obtain ⟨R,hR,C₁,hC₁,M₁,hM₁,c₁,hc₁,hHold⟩ := hHolder B hB
  obtain ⟨C₂,hC₂,M₂,hM₂,c₂,hc₂,hLoc⟩ := hLoc B hB
  let ξ := min (1/4:ℝ) (min c₁ c₂/2)
  let Ξ := max 1 (max M₁ M₂)
  have hξ : ξ ∈ Ioo (0:ℝ) (1/2) :=
    ⟨lt_min (by norm_num) (half_pos (lt_min hc₁ hc₂)),
      (min_le_left ..).trans_lt (by norm_num)⟩
  have hΞ : 1 ≤ Ξ := le_max_left _ _
  have hCxy : 1 ≤ 192*B^3 := by
    have hb₃ := one_le_pow₀ (n := 3) hB
    linarith only [hb₃]
  obtain ⟨ζ,hζ,hPre⟩ := hPre (192*B^3) hCxy R hR
  obtain ⟨C₃,hC₃,K,hK,M,hM,c,hc,hPre⟩ := hPre ξ hξ Ξ hΞ
  obtain ⟨C₄,hC₄,hError⟩ := tallExactReferenceAspect_preliminary_error hK
  let C := max (max C₁ C₂) (max C₃ C₄)
  refine ⟨C,hC₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro δ hδ q hq hqC
  have hL₁ : C₁ ≤ tallExactAspect q := (le_max_left _ _).trans ((le_max_left _ _).trans hqC)
  have hL₂ : C₂ ≤ tallExactAspect q := (le_max_right _ _).trans ((le_max_left _ _).trans hqC)
  have hL₃ : C₃ ≤ tallExactAspect q := (le_max_left _ _).trans ((le_max_right _ _).trans hqC)
  have hL₄ : C₄ ≤ tallExactAspect q := (le_max_right _ _).trans ((le_max_right _ _).trans hqC)
  have hCut := tallExactReferenceAspect_preliminary_cutoff hq hζ.1
  have hRate := (couplingFailureRate_tendsto 1 hξ.1).eventually_le_const (half_pos hδ)
  have hUpper := (couplingFailureRate_tendsto M hc).eventually_le_const hδ
  filter_upwards [hHold q hq hL₁,hLoc q hq hL₂,hPre q hq hL₃ hCut,hRate,hUpper,
    eventually_gt_atTop (0:ℕ)] with k hHold hLoc hPre hRate hUpper hk
  intro m hm
  dsimp only
  intro _
  let L := tallExactAspect q
  let N := (tallExactAspectRoot q)^3*k
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  let E := boundaryTallRectangleEvent N k 4 B L
  let n := ⌈L^((2:ℝ)^(-(2000:ℤ)))*(k:ℝ)⌉₊
  let J := tallInitialCouplingBlockEvent k m L 1 (192*B^3) (3/8) R ((2:ℝ)^14)
  let ε := couplingFailureRate Ξ ξ k
  let ρ := couplingFailureRate 1 ξ k
  have hερ : 0 < ε ∧ 0 < ρ := ⟨mul_pos (zero_lt_one.trans_le hΞ) (Real.exp_pos _),
    mul_pos zero_lt_one (Real.exp_pos _)⟩
  have hab : a < b := by dsimp only [a,b]; linarith only [onScaleTime_pos hk]
  have hmN : m+1 ≤ N := hm.trans_le (tallExactAspect_count_le hq k).2
  have hEM : MeasurableSet[exteriorSigma 0 m a b] E := by
    have hN : (N-1)+1 = N := Nat.sub_add_cancel ((Nat.succ_pos m).trans_le hmN)
    have he := measurableSet_boundaryTallRectangle_exterior (N-1) k (A := 4) (B := B) (L := L)
      (by norm_num)
    rw [hN] at he
    exact outerExterior_le_inner hk hmN _ he
  have hin : m+1 ≤ n := hm.trans_le (referenceCount_le_holderCount hq k)
  have hM₁Ξ : M₁ ≤ Ξ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂Ξ : M₂ ≤ Ξ := (le_max_right _ _).trans (le_max_right _ _)
  have hc₁ξ : 2*ξ ≤ c₁ := by
    have h := (min_le_right (1/4:ℝ) (min c₁ c₂/2)).trans (div_le_div_of_nonneg_right
      (min_le_left c₁ c₂) (by norm_num : (0:ℝ) ≤ 2))
    linarith only [h]
  have hc₂ξ : 2*ξ ≤ c₂ := by
    have h := (min_le_right (1/4:ℝ) (min c₁ c₂/2)).trans (div_le_div_of_nonneg_right
      (min_le_right c₁ c₂) (by norm_num : (0:ℝ) ≤ 2))
    linarith only [h]
  have hLoc' : μ (E \ tallPathLocationEvent k (m+1) 2 (192*B^3)) ≤ ENNReal.ofReal (ε*ρ) := by
    rw [hm]
    exact hLoc.trans (ENNReal.ofReal_le_ofReal
      (couplingFailureRate_le_mul hM₂Ξ hc₂ξ (zero_le_one.trans hΞ) k))
  have hHold' : μ (E \ tallImprovedHolderEvent k n L 1 2 (3/8) R ((2:ℝ)^14)) ≤
      ENNReal.ofReal (ε*ρ) :=
    hHold.trans (ENNReal.ofReal_le_ofReal (couplingFailureRate_le_mul hM₁Ξ hc₁ξ (zero_le_one.trans hΞ) k))
  obtain ⟨A,hA,hAM,hAP,hIce⟩ := exists_tallInitialCouplingExterior
    hin hEM hερ.1 hερ.2.le hερ.2.le hHold' hLoc'
  rw [tallInitialCouplingEvent_eq_preimage hk] at hIce
  refine ⟨A,hA,hAM,hAP.trans (ENNReal.ofReal_le_ofReal (by linarith only [hRate])),?_⟩
  have hKernel := conditionalEventFailure_ae_eq_avoidanceBlockMeasure hG hab
      (measurableSet_tallInitialCouplingBlockEvent k m L 1 (192*B^3) (3/8) R ((2:ℝ)^14))
  filter_upwards [ae_restrict_of_ae hKernel,ae_restrict_of_ae hG.2.1,
    ae_restrict_mem (exteriorSigma_le 0 m a b A hAM)] with X hKern hOrd hXA
  have hInit : (avoidanceBlockMeasure 1 a b 0 m X).real Jᶜ ≤ ε := (hKern ▸ hIce X hXA)
  obtain ⟨γ,hγ₁,hγ₂,hγ⟩ := hPre m hm X hOrd hInit
  refine ⟨γ,hγ₁,hγ₂,?_⟩
  have hSub : {p : BridgeFamily (m+1) × Block m | tallBlockUpperRelation k
      ⌈(tallExactReferenceAspect q)^(3*ζ/2:ℝ)*(k:ℝ)⌉₊
      (K*(tallExactReferenceAspect q)^(-ζ/8:ℝ)) p} ⊆
      {p | tallBlockUpperRelation k (q^2*k) (tallRectangleCouplingError L) p} := by
    intro p hp i hi t
    have hh := hp i (hi.trans_le (tallExactComparisonCount_le_preliminary hq k hζ.1)) t
    exact hh.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (hError q hL₄ ζ hζ.1).2 (sq_nonneg _)) _)
  exact ((measureReal_mono (compl_subset_compl.mpr hSub) (measure_ne_top _ _)).trans hγ).trans hUpper

end
end AggarwalHuang
