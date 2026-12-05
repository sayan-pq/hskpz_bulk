module

public import HalfSpaceKPZ.Polymer.AiryEntranceBrownianMelon
public import HalfSpaceKPZ.Polymer.BrownianDysonEdgePathLimit
public import HalfSpaceKPZ.Probability.WeakConvergenceCompactRestrictions
public import HalfSpaceKPZ.Probability.PathLaws

import Mathlib.Data.Finset.Sort

/-! # Transfer of the Dyson edge limit to the actual Brownian melon -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The exact unscaled Brownian melon finite-grid identity. The ordered
grid is ascending in both time and rank, so descending melon ranks are
read in reverse order. -/
@[expose] def BrownianMelonDysonGridIdentity : Prop :=
  ∀ (n k : ℕ) (T : Fin (k+1) → ℝ), StrictMono T → (∀ j, 0 < T j) →
    brownianMelonDriverLaw.map (fun p j (i : Fin (n+1)) ↦
      lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 n 0 i.rev.val (T j)) =
      (volume.restrict (strictOUGridChamber (Fin (k+1)) (n+1))).withDensity
        (fun x ↦ ENNReal.ofReal (brownianDysonChainDensity T x))

private theorem map_standardAiryEdgeBrownianMelonLaw_grid_eq
    (hDyson : BrownianMelonDysonGridIdentity) {k : ℕ} (n : ℕ) (y : Fin (k+1) → ℝ)
    (hy : StrictMono y) (hClip : ∀ j, ((n:ℝ)+1)/2 ≤ standardBrownianEdgeTime n (y j)) :
    (standardAiryEdgeBrownianMelonLaw n).toMeasure.map
      (fun f j (i : Fin (n+1)) ↦ f i.rev.val (y j)) =
    (rankedBrownianDysonEdgePathLaw n).toMeasure.map
      (fun f j (i : Fin (n+1)) ↦ f i.rev.val (y j)) := by
  let T := standardBrownianEdgeTime n ∘ y
  have hT : StrictMono T := by
    intro j k hjk
    unfold T standardBrownianEdgeTime Function.comp
    have hC : 0 < 2*((n:ℝ)+1)^(2/3:ℝ) := by positivity
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hy hjk) hC) _
  have hPos (j : Fin (k+1)) : 0 < T j := (by positivity : 0 < ((n:ℝ)+1)/2).trans_le (hClip j)
  let P (f : ℕ → C(ℝ,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) := f i.rev.val (y j)
  have mP : Measurable P := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  let Q (p : ℕ → C(ℝ≥0,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) :=
    lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 n 0 i.rev.val (T j)
  have mQ : Measurable Q := by
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
    have me : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f i.rev.val (T j)) :=
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
    exact me.comp ((measurable_lineEnsembleTropicalMelon n).comp measurable_brownianMelonDriverLines)
  let N : ℝ := (n:ℝ)+1
  let A := brownianMelonRescaledPaths n N (2*N^(2/3:ℝ)) (N^(-(1/3):ℝ)) (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ))
  have mA : Measurable A := measurable_brownianMelonRescaledPaths ..
  change Measure.map P (Measure.map A brownianMelonDriverLaw) = _
  rw [map_rankedBrownianDysonEdgePathLaw_grid_eq n y hy hClip, Measure.map_map mP mA]
  have hPQ : P ∘ A = standardBrownianEdgeGridReadout n y ∘ Q := by
    funext p j i
    simp only [Function.comp_apply, P, A, brownianMelonRescaledPaths, lineEnsembleAffineRescale,
      ContinuousMap.coe_mk, standardBrownianEdgeGridReadout, standardBrownianEdgeValue, Q, T,
      standardBrownianEdgeTime, N]
    ring
  rw [hPQ, ← Measure.map_map (measurable_standardBrownianEdgeGridReadout n y) mQ,
    hDyson n k T hT hPos]

private def rankedCompact (d R : ℕ) : Set (Fin (d+1) × ℝ) :=
  univ ×ˢ Icc (-(R:ℝ)) R

private instance rankedCompact_compactSpace (d R : ℕ) : CompactSpace (rankedCompact d R) :=
  isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)

private theorem rankedCompact_mono (d : ℕ) : Monotone (rankedCompact d) := by
  intro R S hRS p hp
  exact ⟨trivial, Icc_subset_Icc (by exact neg_le_neg (Nat.cast_le.mpr hRS)) (Nat.cast_le.mpr hRS) hp.2⟩

private theorem rankedCompact_exhaust (d : ℕ) (K : Set (Fin (d+1) × ℝ)) (hK : IsCompact K) :
    ∃ R, K ⊆ rankedCompact d R := by
  have hBound := (hK.image continuous_snd).isBounded
  obtain ⟨R,hR⟩ := hBound.subset_closedBall (0:ℝ)
  obtain ⟨M,hM⟩ := exists_nat_gt R
  refine ⟨M,fun p hp ↦ ⟨trivial,?_⟩⟩
  have hh := Metric.mem_closedBall.mp (hR (mem_image_of_mem Prod.snd hp))
  rw [Real.dist_eq, sub_zero] at hh
  exact abs_le.mp (hh.trans hM.le)

private theorem eventually_le_standardBrownianEdgeTime_of_mem_interval (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ Icc (-(R:ℝ)) R,
      ((n:ℝ)+1)/2 ≤ standardBrownianEdgeTime n y := by
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hInf : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hN
  filter_upwards [hInf.eventually_ge_atTop (4*(R:ℝ))] with n hn y hy
  let N : ℝ := (n:ℝ)+1
  have hN₀ : 0 < N := by dsimp [N]; positivity
  have hE : N^(1/3:ℝ)*N^(2/3:ℝ) = N := by rw [← rpow_add hN₀]; norm_num
  have h0 := mul_le_mul_of_nonneg_right hn (rpow_nonneg hN₀.le (2/3:ℝ))
  have h1 := mul_le_mul_of_nonneg_left hy.1 (rpow_nonneg hN₀.le (2/3:ℝ))
  change 4*(R:ℝ)*N^(2/3:ℝ) ≤ N^(1/3:ℝ)*N^(2/3:ℝ) at h0
  rw [hE] at h0
  change N/2 ≤ N+2*N^(2/3:ℝ)*y
  linarith only [h0,h1]



private theorem continuous_melonRestrictRankedPaths (d : ℕ) :
    Continuous (restrictRankedPaths d) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := (ℕ → C(ℝ,ℝ)) × (Fin (d+1) × ℝ)
  have c : Continuous fun p : X ↦ p.1 p.2.1.val := by
    let E (q : (ℕ → C(ℝ,ℝ)) × Fin (d+1)) := q.1 q.2.val
    have cE : Continuous E := continuous_prod_of_discrete_right.mpr fun i ↦ continuous_apply i.val
    exact cE.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact continuous_eval.comp (c.prodMk (continuous_snd.comp continuous_snd))

private theorem map_standardAiryEdgeBrownianMelonLaw_compact_eq
    (hDyson : BrownianMelonDysonGridIdentity) {d R n : ℕ} (hd : d ≤ n)
    (hClip : ∀ y ∈ Icc (-(R:ℝ)) R, ((n:ℝ)+1)/2 ≤ standardBrownianEdgeTime n y) :
    ((standardAiryEdgeBrownianMelonLaw n).map (restrictRankedPaths d)).map
      (ContinuousMap.restrict (rankedCompact d R)) =
    ((rankedBrownianDysonEdgePathLaw n).map (restrictRankedPaths d)).map
      (ContinuousMap.restrict (rankedCompact d R)) := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply HalfSpaceKPZ.measure_eq_of_map_finset_eval_eq
  intro S
  by_cases hEmpty : S = ∅
  · subst S
    have m : Measurable (fun f : C(rankedCompact d R,ℝ) ↦ (∅ : Finset (rankedCompact d R)).restrict (⇑f)) :=
      Measurable.of_eval fun i ↦ (Finset.notMem_empty _ i.prop).elim
    exact Measure.ext fun B _ ↦ by
      have hU : (B : Set ((∅ : Finset (rankedCompact d R)) → ℝ)) = ∅ ∨ B = univ := by
        by_cases h : B.Nonempty
        · exact Or.inr (eq_univ_of_forall fun x ↦ (Subsingleton.elim x h.choose).symm ▸ h.choose_spec)
        · exact Or.inl (not_nonempty_iff_eq_empty.mp h)
      rcases hU with h | h
      · simp only [h, measure_empty]
      · simp only [h, Measure.map_apply m MeasurableSet.univ, preimage_univ, measure_univ]
  let Y := S.image (fun p ↦ p.val.2)
  have hY : Y.Nonempty := (Finset.ne_empty_iff_nonempty.mp hEmpty).image _
  let k := Y.card-1
  have hk : Y.card = k+1 := by have := Finset.card_pos.mpr hY; dsimp [k]; omega
  let e := Y.orderIsoOfFin hk
  let y (j : Fin (k+1)) := (e j).val
  have hy : StrictMono y := fun _ _ hj ↦ e.strictMono hj
  have hyClip (j : Fin (k+1)) : ((n:ℝ)+1)/2 ≤ standardBrownianEdgeTime n (y j) := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (e j).property
    apply hClip
    change (e j).val ∈ Icc (-(R:ℝ)) R
    rw [← he]
    exact p.property.2
  let E (f : ℕ → C(ℝ,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) := f i.rev.val (y j)
  have mE : Measurable E := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  let G (x : Fin (k+1) → Fin (n+1) → ℝ) (p : S) :=
    x (e.symm ⟨p.val.val.2,Finset.mem_image_of_mem _ p.property⟩)
      (Fin.castLE (Nat.succ_le_succ hd) p.val.val.1).rev
  have mG : Measurable G := by
    apply Measurable.of_eval
    intro p
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  let P := restrictRankedPaths d
  let C : C(Fin (d+1) × ℝ,ℝ) → C(rankedCompact d R,ℝ) := ContinuousMap.restrict (rankedCompact d R)
  let L (f : C(rankedCompact d R,ℝ)) := S.restrict (⇑f)
  have mP : Measurable P := measurable_restrictRankedPaths d
  have mC : Measurable C := (ContinuousMap.continuous_restrict _).measurable
  have mL : Measurable L := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have hE : L ∘ C ∘ P = G ∘ E := by
    funext f p
    change f p.val.val.1.val p.val.val.2 = f ((Fin.castLE (Nat.succ_le_succ hd) p.val.val.1).rev.rev).val
      ((e (e.symm ⟨p.val.val.2,Finset.mem_image_of_mem _ p.property⟩)).val)
    rw [Fin.rev_rev, OrderIso.apply_symm_apply]
    rfl
  have hLaw (ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) :
      ((ν.map P).map C).toMeasure.map L = (ν.toMeasure.map E).map G := by
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map mC mP, Measure.map_map mL (mC.comp mP), hE, ← Measure.map_map mG mE]
  rw [hLaw, hLaw, map_standardAiryEdgeBrownianMelonLaw_grid_eq hDyson n y hy hyClip]

/-- Once the exact raw Brownian melon grid law is identified, the actual
standard Brownian melon converges in the full ranked compact-open topology.
Every fixed compact restriction eventually agrees in law with the Dyson
edge paths. -/
theorem tendsto_standardAiryEdgeBrownianMelonLaw_of_gridIdentity
    (hDyson : BrownianMelonDysonGridIdentity) :
    Tendsto standardAiryEdgeBrownianMelonLaw atTop (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure) := by
  apply HalfSpaceKPZ.tendsto_probabilityMeasure_natProduct_of_prefix
  intro d
  let F (f : C(Fin (d+1) × ℝ,ℝ)) (i : Fin (d+1)) : C(ℝ,ℝ) :=
    f.comp ⟨fun t ↦ (i,t), continuous_const.prodMk continuous_id⟩
  have cF : Continuous F := continuous_pi fun _ ↦ ContinuousMap.continuous_precomp _
  have he : (fun x (i : Fin (d+1)) ↦ x i.val) = F ∘ restrictRankedPaths d := rfl
  have hMap (ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) :
      ν.map (fun x (i : Fin (d+1)) ↦ x i.val) = (ν.map (restrictRankedPaths d)).map F := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, he]
    rw [Measure.map_map cF.measurable (measurable_restrictRankedPaths d)]
  simp_rw [hMap]
  apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ cF
  apply HalfSpaceKPZ.tendsto_probabilityMeasure_continuousMap_of_restrict
    (K := rankedCompact d) (rankedCompact_mono d) (rankedCompact_exhaust d)
  intro R
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      tendsto_rankedBrownianDysonEdgePathLaw (continuous_melonRestrictRankedPaths d))
    (ContinuousMap.continuous_restrict (rankedCompact d R))
  apply hh.congr'
  filter_upwards [eventually_ge_atTop d,eventually_le_standardBrownianEdgeTime_of_mem_interval R] with n hd hy
  exact (map_standardAiryEdgeBrownianMelonLaw_compact_eq hDyson hd hy).symm



/-- A coarse late-crossing bound at positive fraction of the characteristic
square-root depth is sufficient when proved for all small positive source
parameters. The numerical constant can be arbitrary and need not be sharp. -/
theorem airyEntrance_directional_growth_of_brownianMelon_coarseCrossing
    (hμ : Tendsto standardAiryEdgeBrownianMelonLaw atTop
      (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure))
    {c a₀ : ℝ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (hClock : ∀ x' ∈ Ioo (0:ℝ) a₀, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      ∃ (hsy : standardAiryEdgeBrownianSource x' k ≤ 0),
        (standardAiryEdgeBrownianMelonLaw k).toMeasure
          {f | -c*Real.sqrt (((n+1:ℕ):ℝ)/x') <
            lineEnsembleReverseJumpTimes k (rightmostLineEnsembleGeodesic f 0 k hsy) (n+1)} ≤ ε)
    {x : ℝ} (hx : 0 < x) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε := by
  let x' := min (a₀/2) (min (x/2) (2*x*c^2))
  have hx' : 0 < x' := lt_min (half_pos ha₀) (lt_min (half_pos hx) (by positivity))
  have ha' : x' < a₀ := (min_le_left _ _).trans_lt (half_lt_self ha₀)
  have hxx' : x' < x := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hx)
  have hSmall : x' ≤ 2*x*c^2 := (min_le_right _ _).trans (min_le_right _ _)
  have hThresh (n : ℕ) : -c*√(((n+1:ℕ):ℝ)/x') ≤ airySheetLastPassageStart x n := by
    let N : ℝ := (n+1:ℕ)
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have h : N/(2*x) ≤ c^2*(N/x') := by
      apply (div_le_iff₀ (by positivity : 0 < 2*x)).mpr
      have hm := mul_le_mul_of_nonneg_right hSmall (div_nonneg hN hx'.le)
      have he : x'*(N/x') = N := mul_div_cancel₀ _ hx'.ne'
      rw [he] at hm
      calc
        _ ≤ 2*x*c^2*(N/x') := hm
        _ = _ := by ring
    have h' := sqrt_le_sqrt h
    rw [sqrt_mul (sq_nonneg c), sqrt_sq hc.le] at h'
    change -c*√(N/x') ≤ -√(N/(2*x))
    linarith only [h']
  refine airyEntrance_directional_growth_of_standardBrownianMelon hx hx' hμ ?_
  intro ε hε
  filter_upwards [hClock x' ⟨hx',ha'⟩ ε hε] with n hn
  filter_upwards [hn,eventually_ge_atTop (n+1)] with k hk hkN
  obtain ⟨hsy,hb⟩ := hk
  have hCut : airySheetLastPassageStart x n ≤ 0 := neg_nonpos.mpr (sqrt_nonneg _)
  have hh := measure_lineEnsembleHasMaximizingCrossingBy_compl_le_rightmost
    (standardAiryEdgeBrownianMelonLaw k).toMeasure 0 n (k-(n+1)) hCut hsy
  rw [Nat.add_sub_of_le hkN] at hh
  exact hh.trans ((measure_mono fun f hf ↦ (hThresh n).trans_lt hf).trans hb)

end HalfSpaceKPZ.Polymer
