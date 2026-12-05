module

public import HalfSpaceKPZ.Polymer.AiryHighRankBounds
public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Probability.DyadicEighthOscillation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Uniform coarse high-rank bounds on growing spatial windows -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private def airyRankWindowAnchor (k : ℕ) (i : Fin (2*k+1)) : ℝ := (i.val:ℝ)-(k:ℝ)

private theorem exists_airyRankWindowAnchor (k : ℕ) {s : ℝ} (hs : |s| ≤ (k:ℝ)) :
    ∃ i : Fin (2*k+1), s ∈ Icc (airyRankWindowAnchor k i) (airyRankWindowAnchor k i+1) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  let j := ⌊s⌋
  have hJLo : -((k:ℕ):ℤ) ≤ j := Int.le_floor.mpr (by exact_mod_cast hl)
  have hJUp : j ≤ (k:ℤ) := by exact_mod_cast (Int.floor_le s).trans hu
  let n := (j+(k:ℤ)).toNat
  have hN : (n:ℤ) = j+(k:ℤ) := Int.toNat_of_nonneg (by omega)
  have hN' : n < 2*k+1 := by omega
  let i : Fin (2*k+1) := ⟨n,hN'⟩
  have hE : airyRankWindowAnchor k i = (j:ℝ) := by
    have e : (n:ℝ) = (j:ℝ)+k := by exact_mod_cast hN
    unfold airyRankWindowAnchor i
    linarith
  refine ⟨i,?_⟩
  rw [hE]
  exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩

private theorem tendsto_rank_exp_four {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ ((k+1:ℕ):ℝ)^4*Real.exp (-c*((k+1:ℕ):ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ ((k+1:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,show (4:ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast,neg_mul] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).comp h

/-- A rank-uniform one-time exponential estimate extends to every point
of the growing window after allowing a fixed additional margin. -/
theorem ae_airyRankedContinuousPathLaw_window_rank_bounds_of_tails {lo hi c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ)
    (hTail : ∀ᶠ k : ℕ in atTop, ∀ s : ℝ,
      airyRankedProcessLaw.real {x | x (k,s) ≤ -hi*((k+1:ℕ):ℝ)^(2/3:ℝ)} ≤
        Real.exp (-c*((k+1:ℕ):ℝ)) ∧
      airyRankedProcessLaw.real {x | -lo*((k+1:ℕ):ℝ)^(2/3:ℝ) < x (k,s)} ≤
        Real.exp (-c*((k+1:ℕ):ℝ))) :
    ∀ᵐ f ∂airyRankedContinuousPathLaw,
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
        -(hi+δ)*((k+1:ℕ):ℝ)^(2/3:ℝ) ≤ f k s ∧
          f k s ≤ -(lo-δ)*((k+1:ℕ):ℝ)^(2/3:ℝ) := by
  obtain ⟨D,hD,hOsc⟩ := exists_measure_unitOscillation_le_of_eighthMoment
  let C := (549755814016:ℝ)*ouLocalAbsMomentConstant 4
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (ouLocalAbsMomentConstant_nonneg 4)
  let K (k : ℕ) : ℝ := (k+1:ℕ)
  let B (k : ℕ) := (K k)^(2/3:ℝ)
  let η (k : ℕ) := δ*B k
  have hK (k : ℕ) : 1 ≤ K k := by
    unfold K
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hKp (k : ℕ) : 0 < K k := zero_lt_one.trans_le (hK k)
  have hη (k : ℕ) : 0 < η k :=
    mul_pos hδ (Real.rpow_pos_of_pos (hKp k) _)
  let ν := airyRankedContinuousPathLaw
  let E (k : ℕ) (i : Fin (2*k+1)) : Set (ℕ → C(ℝ,ℝ)) :=
    {f | f k (airyRankWindowAnchor k i) ≤ -hi*B k} ∪
    {f | -lo*B k < f k (airyRankWindowAnchor k i)} ∪
    {f | ∃ t ∈ Icc (airyRankWindowAnchor k i) (airyRankWindowAnchor k i+1),
      η k < |f k t-f k (airyRankWindowAnchor k i)|}
  have hEval (k : ℕ) (a : ℝ) (q : Set ℝ) (mq : MeasurableSet q) :
      ν {f | f k a ∈ q} = airyRankedProcessLaw {x | x (k,a) ∈ q} := by
    let S := (fun x : ℕ × ℝ → ℝ ↦ x (k,a)) ⁻¹' q
    have mS : MeasurableSet S := (measurable_pi_apply (k,a)) mq
    change ν (airyRankedPathEvaluation ⁻¹' S) = airyRankedProcessLaw S
    rw [← airyRankedContinuousPathLaw_map_eval,Measure.map_apply measurable_airyRankedPathEvaluation mS]
  have hOsc' (k : ℕ) (a : ℝ) :
      ν {f | ∃ t ∈ Icc a (a+1), η k < |f k t-f k a|} ≤
        ENNReal.ofReal (D*C/(η k)^8) :=
    hOsc (P := ν) (X := fun t f ↦ f k t) (ae_of_all _ fun f ↦ (f k).continuous) a C hC
      (fun s _ t _ ↦ airyRankedContinuousPathLaw_eighthMoment k s t) (η k) (hη k)
  let C₁ := D*C/δ^8
  have hC₁ : 0 ≤ C₁ := div_nonneg (mul_nonneg hD hC) (pow_nonneg hδ.le _)
  have hTiny (k : ℕ) : D*C/(η k)^8 ≤ C₁/(K k)^4 := by
    have hbLo : (K k)^4 ≤ (B k)^8 := by
      unfold B
      rw [← Real.rpow_mul_natCast (hKp k).le,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hK k) (by norm_num)
    unfold η C₁
    rw [mul_pow,← div_div]
    exact div_le_div_of_nonneg_left hC₁ (pow_pos (hKp k) _) hbLo
  have hExp : ∀ᶠ k : ℕ in atTop, Real.exp (-c*K k) ≤ 1/(K k)^4 := by
    filter_upwards [(tendsto_rank_exp_four hc).eventually_lt_const zero_lt_one] with k hk
    apply (le_div_iff₀ (pow_pos (hKp k) _)).mpr
    exact (mul_comm _ _).trans_le hk.le
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hTail.and hExp)
  let Fail (k : ℕ) : Set (ℕ → C(ℝ,ℝ)) := if m ≤ k then ⋃ i, E k i else ∅
  let d (k : ℕ) : ℝ := (2*(2+C₁))/(K k)^3
  have hProb (k : ℕ) (hk : m ≤ k) (i : Fin (2*k+1)) :
      ν (E k i) ≤ ENNReal.ofReal ((2+C₁)/(K k)^4) := by
    let a := airyRankWindowAnchor k i
    obtain ⟨hLow,hUp⟩ := (hm k hk).1 a
    have hExp' := (hm k hk).2
    have hfL : ν {f | f k a ≤ -hi*B k} ≤ ENNReal.ofReal (1/(K k)^4) := by
      change ν {f | f k a ∈ Iic (-hi*B k)} ≤ _
      rw [hEval k a _ measurableSet_Iic,← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hLow.trans hExp')
    have hfU : ν {f | -lo*B k < f k a} ≤ ENNReal.ofReal (1/(K k)^4) := by
      change ν {f | f k a ∈ Ioi (-lo*B k)} ≤ _
      rw [hEval k a _ measurableSet_Ioi,← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hUp.trans hExp')
    have hfO := (hOsc' k a).trans (ENNReal.ofReal_le_ofReal (hTiny k))
    calc
      _ ≤ (ν {f | f k a ≤ -hi*B k} + ν {f | -lo*B k < f k a})+
          ν {f | ∃ t ∈ Icc a (a+1), η k < |f k t-f k a|} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ (ENNReal.ofReal (1/(K k)^4)+ENNReal.ofReal (1/(K k)^4))+
          ENNReal.ofReal (C₁/(K k)^4) := add_le_add (add_le_add hfL hfU) hfO
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (div_nonneg hC₁ (by positivity))]
        congr 1
        ring
  have hFail (k : ℕ) : ν (Fail k) ≤ ENNReal.ofReal (d k) := by
    by_cases hk : m ≤ k
    · simp only [Fail,ite_eq_left hk]
      refine (measure_iUnion_le _).trans ((tsum_le_tsum (hProb k hk)).trans ?_)
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2*K k)*((2+C₁)/(K k)^4) := mul_le_mul_of_nonneg_right
          (by unfold K; push_cast; linarith) (by positivity)
        _ = d k := by unfold d; field_simp [ne_of_gt (hKp k)]
    · simp only [Fail,ite_eq_right hk,measure_empty,zero_le]
  have hSummable : Summable d := by
    have hp : Summable (fun k : ℕ ↦ 1/((k:ℝ)^3)) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hShift := (summable_nat_add_iff 1).mpr hp
    simpa only [d,K,mul_one_div] using hShift.mul_left (2*(2+C₁))
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hSummable.tsum_ofReal_ne_top
    (tsum_le_tsum hFail))] with f hf
  filter_upwards [hf,eventually_ge_atTop m] with k hfk hk
  intro s hs
  obtain ⟨i,hCell⟩ := exists_airyRankWindowAnchor k hs
  have hx : f ∉ E k i := by
    intro hE
    exact hfk (by rw [show Fail k = ⋃ i, E k i from ite_eq_left hk]; exact mem_iUnion.mpr ⟨i,hE⟩)
  have hAbs : |f k s-f k (airyRankWindowAnchor k i)| ≤ η k := by
    apply le_of_not_gt
    exact fun h ↦ hx (Or.inr ⟨s,hCell,h⟩)
  have hL : -hi*B k ≤ f k (airyRankWindowAnchor k i) := by
    apply le_of_not_gt
    intro h
    exact hx (Or.inl (Or.inl h.le))
  have hU : f k (airyRankWindowAnchor k i) ≤ -lo*B k :=
    not_lt.mp (fun h ↦ hx (Or.inl (Or.inr h)))
  obtain ⟨hl,hu⟩ := abs_le.mp hAbs
  change -(hi+δ)*B k ≤ f k s ∧ f k s ≤ -(lo-δ)*B k
  unfold η at hl hu
  exact ⟨by linarith only [hL,hl],by linarith only [hU,hu]⟩


/-- Almost surely, all sufficiently high stationary Airy paths stay
between two fixed negative multiples of rank to the two-thirds power,
uniformly throughout the growing window `[-rank,rank]`. -/
theorem exists_ae_airyRankedContinuousPathLaw_window_rank_bounds :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᵐ f ∂airyRankedContinuousPathLaw,
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
        -hi*((k+1:ℕ):ℝ)^(2/3:ℝ) ≤ f k s ∧
          f k s ≤ -lo*((k+1:ℕ):ℝ)^(2/3:ℝ) := by
  obtain ⟨lo,hi,c,hlo,hhi,hc,hTail⟩ := exists_airyRankedProcessLaw_highRank_exponential_bounds
  refine ⟨lo/2,hi+lo/2,half_pos hlo,add_pos hhi (half_pos hlo),?_⟩
  simpa only [show lo-lo/2 = lo/2 by ring] using
    ae_airyRankedContinuousPathLaw_window_rank_bounds_of_tails hc (half_pos hlo) hTail

theorem measurableSet_window_rank_bounds (lo hi : ℝ) :
    MeasurableSet {f : ℕ → C(ℝ,ℝ) | ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
      -hi*((k+1:ℕ):ℝ)^(2/3:ℝ) ≤ f k s+s^2 ∧
        f k s+s^2 ≤ -lo*((k+1:ℕ):ℝ)^(2/3:ℝ)} := by
  let U (k : ℕ) := Icc (-(k:ℝ)) (k:ℝ)
  let l (k : ℕ) : ℝ := -hi*((k+1:ℕ):ℝ)^(2/3:ℝ)
  let u (k : ℕ) : ℝ := -lo*((k+1:ℕ):ℝ)^(2/3:ℝ)
  let A (k : ℕ) : Set (ℕ → C(ℝ,ℝ)) :=
    {f | ∀ s : U k, l k ≤ f k s.val+s.val^2 ∧ f k s.val+s.val^2 ≤ u k}
  have mA (k : ℕ) : MeasurableSet (A k) := by
    have h0 : (0:ℝ) ∈ U k := ⟨by simp,Nat.cast_nonneg _⟩
    let : Nonempty (U k) := ⟨⟨0,h0⟩⟩
    obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq (U k)
    let F (j : ℕ) : Set (ℕ → C(ℝ,ℝ)) :=
      {f | l k ≤ f k (r j).val+(r j).val^2 ∧ f k (r j).val+(r j).val^2 ≤ u k}
    have hA : A k = ⋂ j : ℕ, F j := by
      ext f
      simp only [A,F,mem_ofPred_eq,mem_iInter]
      constructor
      · exact fun h j ↦ h (r j)
      · intro h s
        let g (x : U k) := f k x.val+x.val^2
        have hg : Continuous g := ((f k).continuous.comp continuous_subtypeVal).add
          (continuous_subtypeVal.pow 2)
        exact hr.induction_on s ((isClosed_le continuous_const hg).inter (isClosed_le hg continuous_const)) h
    rw [hA]
    refine MeasurableSet.iInter fun j ↦ ?_
    have mG : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f k (r j).val+(r j).val^2) :=
      ((ContinuousMap.measurable_eval (r j).val).comp (measurable_pi_apply k)).add_const _
    exact (measurableSet_le measurable_const mG).inter (measurableSet_le mG measurable_const)
  have e : {f : ℕ → C(ℝ,ℝ) | ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
      l k ≤ f k s+s^2 ∧ f k s+s^2 ≤ u k} =
      ⋃ n : ℕ, ⋂ k : {k : ℕ // n ≤ k}, A k.val := by
    ext f
    simp only [mem_ofPred_eq,eventually_atTop,mem_iUnion,mem_iInter,A,Subtype.forall,
      mem_Icc,abs_le,U]
  change MeasurableSet {f : ℕ → C(ℝ,ℝ) | ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
      l k ≤ f k s+s^2 ∧ f k s+s^2 ≤ u k}
  rw [e]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun k ↦ mA k.val

/-- The same almost-sure uniform rank bounds hold in the parabolic
coordinates used for last passage after restoring the deterministic square. -/
theorem exists_ae_parabolicAiryRankedPathLaw_window_rank_bounds :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᵐ f ∂parabolicAiryRankedPathLaw,
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, |s| ≤ (k:ℝ) →
        -hi*((k+1:ℕ):ℝ)^(2/3:ℝ) ≤ f k s+s^2 ∧
          f k s+s^2 ≤ -lo*((k+1:ℕ):ℝ)^(2/3:ℝ) := by
  obtain ⟨lo,hi,hlo,hhi,h⟩ := exists_ae_airyRankedContinuousPathLaw_window_rank_bounds
  refine ⟨lo,hi,hlo,hhi,?_⟩
  rw [parabolicAiryRankedPathLaw_eq_map]
  exact (ae_map_iff measurable_parabolicAiryRankedPathShift.aemeasurable
    (measurableSet_window_rank_bounds lo hi)).mpr (h.mono fun f hf ↦ by
      simpa only [parabolicAiryRankedPathShift_apply,sub_add_cancel] using hf)

end HalfSpaceKPZ.Polymer
