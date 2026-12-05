module

public import HalfSpaceKPZ.Polymer.BrownianRectangleFixedRankEntrance
public import HalfSpaceKPZ.Polymer.CompactOpenChartLawTightness
public import HalfSpaceKPZ.Polymer.LineEnsembleRightmostGeodesic
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Joint weak limits of Brownian rectangles with their optimizing clocks -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

/-- The rightmost optimizing reverse clocks of a Brownian rectangle read
in the melon, extended by the terminal clock when the interval is empty. -/
@[expose] def brownianRectangleRightmostClocks (x y : ℝ) (n : ℕ) (f : ℕ → C(ℝ,ℝ)) : ℕ → ℝ :=
  if h : standardAiryEdgeBrownianSource x n ≤ y then
    lineEnsembleReverseJumpTimes n (rightmostLineEnsembleGeodesic f 0 n h)
  else fun _ ↦ y

theorem measurable_brownianRectangleRightmostClocks (x y : ℝ) (n : ℕ) :
    Measurable (brownianRectangleRightmostClocks x y n) := by
  change Measurable (fun f ↦ brownianRectangleRightmostClocks x y n f)
  by_cases h : standardAiryEdgeBrownianSource x n ≤ y
  · simp only [brownianRectangleRightmostClocks,dite_eq_left h]
    exact Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp (measurable_rightmostLineEnsembleGeodesic 0 n h)
  · simp only [brownianRectangleRightmostClocks,dite_eq_right h]
    exact measurable_const

private theorem brownianRectangleRightmostClocks_zero (x y : ℝ) (n : ℕ) (f : Paths) :
    brownianRectangleRightmostClocks x y n f 0 = y := by
  by_cases h : standardAiryEdgeBrownianSource x n ≤ y
  · simpa only [brownianRectangleRightmostClocks,dite_eq_left h] using
      lineEnsembleReverseJumpTimes_zero (isGreatest_rightmostLineEnsembleGeodesic f 0 n h).1.1
  · simp only [brownianRectangleRightmostClocks,dite_eq_right h]

private theorem antitone_brownianRectangleRightmostClocks (x y : ℝ) (n : ℕ) (f : Paths) :
    Antitone (brownianRectangleRightmostClocks x y n f) := by
  by_cases h : standardAiryEdgeBrownianSource x n ≤ y
  · simpa only [brownianRectangleRightmostClocks,dite_eq_left h] using
      antitone_lineEnsembleReverseJumpTimes (isGreatest_rightmostLineEnsembleGeodesic f 0 n h).1.1.1
  · simp only [brownianRectangleRightmostClocks,dite_eq_right h]
    exact antitone_const

private theorem brownianRectangleRightmostClocks_bound (x y : ℝ) (n j : ℕ) (f : Paths) :
    brownianRectangleRightmostClocks x y n f j ∈ Icc (min (standardAiryEdgeBrownianSource x n) y) y := by
  refine ⟨?_,(antitone_brownianRectangleRightmostClocks x y n f (Nat.zero_le j)).trans_eq
    (brownianRectangleRightmostClocks_zero x y n f)⟩
  by_cases h : standardAiryEdgeBrownianSource x n ≤ y
  · rw [min_eq_left h,brownianRectangleRightmostClocks,dite_eq_left h]
    have hu := (isGreatest_rightmostLineEnsembleGeodesic f 0 n h).1.1
    exact hu.2.1.symm.le.trans (hu.1 (Fin.zero_le _))
  · simp only [brownianRectangleRightmostClocks,dite_eq_right h,min_le_right]

/-- The entire sequence of rightmost entrance-clock laws is tight in the
product topology. Finitely many small sizes have deterministic bounds. -/
theorem isTightMeasureSet_brownianRectangleRightmostClocks {x : ℝ} (hx : 0 < x) (y : ℝ) :
    IsTightMeasureSet (range fun n ↦ (standardAiryEdgeBrownianMelonLaw n).toMeasure.map
      (brownianRectangleRightmostClocks x y n)) := by
  let μ (n : ℕ) := (standardAiryEdgeBrownianMelonLaw n).toMeasure
  let C := brownianRectangleRightmostClocks x y
  apply isTightMeasureSet_pi_of_coordinate
  intro j
  simp_rw [Measure.map_map (measurable_pi_apply j) (measurable_brownianRectangleRightmostClocks x y _)]
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hTail : ∃ a : ℝ, ∀ᶠ n : ℕ in atTop, μ n {f | C n f j < a} ≤ ε := by
    cases j with
    | zero =>
      refine ⟨y, Eventually.of_forall fun n ↦ ?_⟩
      simp only [C,brownianRectangleRightmostClocks_zero,lt_self_iff_false,ofPred_false,measure_empty,zero_le]
    | succ j =>
      obtain ⟨N,hN⟩ := (eventually_measure_brownianRectangle_fixedRank_entrance_below_le hx j y hε).exists
      refine ⟨-(N:ℝ),?_⟩
      filter_upwards [hN,(tendsto_standardAiryEdgeBrownianSource x).eventually_le_atBot y] with n hn hs
      refine (measure_mono ?_).trans hn
      intro f hf
      exact ⟨_,(isGreatest_rightmostLineEnsembleGeodesic f 0 n hs).1.1,
        (isGreatest_rightmostLineEnsembleGeodesic f 0 n hs).1.2,
        by
          change C n f (j+1) < -(N:ℝ) at hf
          simpa only [C,brownianRectangleRightmostClocks,dite_eq_left hs] using hf⟩
  obtain ⟨a,ha⟩ := hTail
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  obtain ⟨b,hb⟩ := (Set.finite_range (fun n : Fin N ↦ min (standardAiryEdgeBrownianSource x n.val) y)).bddBelow
  let K := Icc (min a b) y
  refine ⟨K,isCompact_Icc,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply ((measurable_pi_apply j).comp (measurable_brownianRectangleRightmostClocks x y n))
    (show MeasurableSet Kᶜ from isClosed_Icc.measurableSet.compl)]
  change μ n ((fun f ↦ C n f j) ⁻¹' Kᶜ) ≤ ε
  have hi (f : Paths) := brownianRectangleRightmostClocks_bound x y n j f
  by_cases hn : N ≤ n
  · refine (measure_mono ?_).trans (hN n hn)
    intro f hf
    exact lt_of_not_ge fun hf' ↦ hf ⟨(min_le_left a b).trans hf',(hi f).2⟩
  · have hEmpty : ((fun f ↦ C n f j) ⁻¹' Kᶜ) = ∅ := eq_empty_iff_forall_notMem.mpr fun f hf ↦
      hf ⟨((min_le_right a b).trans (hb ⟨⟨n,lt_of_not_ge hn⟩,rfl⟩)).trans (hi f).1,(hi f).2⟩
    rw [hEmpty,measure_empty]
    exact zero_le

private theorem brownianRectangleRightmostClocks_finiteSuffix (x y : ℝ) {n j : ℕ} (hj : j ≤ n)
    (hs : standardAiryEdgeBrownianSource x n ≤ y) (f : Paths) :
    let c := brownianRectangleRightmostClocks x y n f
    lineEnsembleLastPassage f 0 j (c (j+1)) y = lineEnsemblePathWeight f 0 j (lineEnsembleSuffixFromReverse j c) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  let p := rightmostLineEnsembleGeodesic f 0 (j+l) hs
  let c := lineEnsembleReverseJumpTimes (j+l) p
  have hP := (isGreatest_rightmostLineEnsembleGeodesic f 0 (j+l) hs).1
  have hS := (lineEnsembleLastPassage_suffix_maximizes f 0 j l hP.1 hP.2).2
  have hC : lineEnsembleSuffixFromReverse j c = lineEnsembleSuffixJumpTimes j l p := by
    funext i
    unfold lineEnsembleSuffixFromReverse c lineEnsembleReverseJumpTimes lineEnsembleSuffixJumpTimes
    apply congrArg p
    apply Fin.ext
    change j+l+1-(j+1-i.val) = l+i.val
    have hI := i.isLt
    omega
  simp only [brownianRectangleRightmostClocks,dite_eq_left hs]
  change lineEnsembleLastPassage f 0 j (c (j+1)) y = _
  rw [← hC] at hS
  exact hS

set_option maxHeartbeats 800000 in
/-- Attach countably many actual rightmost Brownian rectangle geodesics
to any prescribed joint ranked weak limit. The original joint limit is
preserved as the first marginal, and every limiting clock vector is
optimizing on each of its finite suffixes. -/
theorem exists_subseq_brownianRectangle_geodesicJointLimit
    {I B : Type*} [Countable I] [TopologicalSpace B] [PolishSpace B]
    [MeasurableSpace B] [BorelSpace B]
    (x y : I → ℝ) (hx : ∀ i, 0 < x i) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {ν : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × B)}
    {νs : ℕ → ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × B)}
    (hν : Tendsto νs atTop (𝓝 ν))
    (hBaseTight : IsTightMeasureSet (range fun n ↦ (νs n).toMeasure))
    (hRanks : ∀ n, (νs n).map Prod.fst = standardAiryEdgeBrownianMelonLaw (d n)) :
    ∃ (v : ℕ → ℕ) (π : ProbabilityMeasure (((ℕ → C(ℝ,ℝ)) × B) × (I → ℕ → ℝ))),
      StrictMono v ∧ Tendsto (fun n ↦ (νs (v n)).map (fun p ↦ (p,
        fun i ↦ brownianRectangleRightmostClocks (x i) (y i) (d (v n)) p.1))) atTop (𝓝 π) ∧
      π.map Prod.fst = ν ∧ ∀ᵐ p ∂π.toMeasure, ∀ i, IsInfiniteLineEnsembleGeodesic p.1.1 0 (y i) (p.2 i) := by
  let C (n : ℕ) (p : Paths × B) := fun i ↦ brownianRectangleRightmostClocks (x i) (y i) (d n) p.1
  let Q (n : ℕ) (p : Paths × B) := (p,C n p)
  let P (n : ℕ) := (νs n).map (Q n)
  have mC (n : ℕ) : Measurable (C n) := Measurable.of_eval fun i ↦
    (measurable_brownianRectangleRightmostClocks (x i) (y i) (d n)).comp measurable_fst
  have mQ (n : ℕ) : Measurable (Q n) := measurable_id.prodMk (mC n)
  have hF (n : ℕ) : (P n).map Prod.fst = νs n := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((νs n).toMeasure.map (Q n)).map Prod.fst = (νs n).toMeasure
    rw [Measure.map_map measurable_fst (mQ n)]
    exact Measure.map_id
  have hS (n : ℕ) (i : I) : ((P n).toMeasure.snd).map (fun c ↦ c i) =
      (standardAiryEdgeBrownianMelonLaw (d n)).toMeasure.map (brownianRectangleRightmostClocks (x i) (y i) (d n)) := by
    have hR := congrArg ProbabilityMeasure.toMeasure (hRanks n)
    rw [ProbabilityMeasure.toMeasure_map] at hR
    rw [← hR]
    change (((νs n).toMeasure.map (Q n)).map Prod.snd).map (fun c : I → ℕ → ℝ ↦ c i) = _
    rw [Measure.map_map (measurable_pi_apply i) measurable_snd,
      Measure.map_map ((measurable_pi_apply i).comp measurable_snd) (mQ n),
      Measure.map_map (measurable_brownianRectangleRightmostClocks (x i) (y i) (d n)) measurable_fst]
    rfl
  have hTight : IsTightMeasureSet (range fun n ↦ (P n).toMeasure) := by
    apply IsTightMeasureSet.prodMk
    · rw [← Set.range_comp]
      change IsTightMeasureSet (range fun n ↦ ((P n).map Prod.fst).toMeasure)
      simpa only [hF] using hBaseTight
    · rw [← Set.range_comp]
      apply isTightMeasureSet_pi_of_coordinate
      intro i
      change IsTightMeasureSet (range fun n ↦ ((P n).toMeasure.snd).map (fun c : I → ℕ → ℝ ↦ c i))
      simp_rw [hS]
      apply (isTightMeasureSet_brownianRectangleRightmostClocks (hx i) (y i)).subset
      rintro _ ⟨n,rfl⟩
      exact mem_range_self (d n)
  have hCompact : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact mem_range_self n
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  obtain ⟨π,_,v,hv,hπ⟩ := hCompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨v,π,hv,hπ,?_,?_⟩
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π hπ continuous_fst
    change Tendsto (fun n ↦ (P (v n)).map Prod.fst) atTop (𝓝 (π.map Prod.fst)) at h
    simp_rw [hF] at h
    exact tendsto_nhds_unique h (hν.comp hv.tendsto_atTop)
  · let E (i : I) (j : ℕ) : Set (((Paths × B) × (I → ℕ → ℝ))) := {p |
      (p.2 i) 0 = y i ∧ Antitone (p.2 i) ∧
      lineEnsembleLastPassage p.1.1 0 j ((p.2 i) (j+1)) (y i) =
        lineEnsemblePathWeight p.1.1 0 j (lineEnsembleSuffixFromReverse j (p.2 i))}
    have hClosed (i : I) (j : ℕ) : IsClosed (E i j) := by
      have cClock : Continuous (fun p : (Paths × B) × (I → ℕ → ℝ) ↦ p.2 i) :=
        (continuous_apply i).comp continuous_snd
      have cF : Continuous (fun p : (Paths × B) × (I → ℕ → ℝ) ↦ p.1.1) := continuous_fst.comp continuous_fst
      have cSuffix : Continuous (fun p : (Paths × B) × (I → ℕ → ℝ) ↦ lineEnsembleSuffixFromReverse j (p.2 i)) :=
        continuous_pi fun s ↦ (continuous_apply (j+1-s.val)).comp cClock
      exact (isClosed_eq ((continuous_apply 0).comp cClock) continuous_const).inter
        ((isClosed_antitone.preimage cClock).inter (isClosed_eq
          ((continuous_lineEnsembleLastPassage 0 j).comp (cF.prodMk
            (((continuous_apply (j+1)).comp cClock).prodMk continuous_const)))
          ((continuous_lineEnsemblePathWeight 0 j).comp (cF.prodMk cSuffix))))
    have hZero (i : I) (j : ℕ) : ∀ᶠ n in atTop, (P n).toMeasure (E i j)ᶜ = 0 := by
      filter_upwards [hd.eventually_ge_atTop j,
        ((tendsto_standardAiryEdgeBrownianSource (x i)).comp hd).eventually_le_atBot (y i)] with n hn hs
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (mQ n) (hClosed i j).measurableSet.compl]
      apply ae_iff.mp
      exact ae_of_all _ fun p ↦ ⟨brownianRectangleRightmostClocks_zero _ _ _ _,
        antitone_brownianRectangleRightmostClocks _ _ _ _, brownianRectangleRightmostClocks_finiteSuffix _ _ hn hs p.1⟩
    have hE (i : I) (j : ℕ) : ∀ᵐ p ∂π.toMeasure, p ∈ E i j := by
      apply ae_iff.mpr
      refine le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hπ
        (hClosed i j).isOpen_compl).trans ?_) zero_le
      exact liminf_le_of_frequently_le' ((hv.tendsto_atTop.eventually (hZero i j)).mono fun _ h ↦ h.le).frequently
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hE i)] with p hp i
    have h0 := (hp i 0).1
    have hA := (hp i 0).2.1
    refine ⟨h0,hA,fun j ↦ ⟨?_,(hp i j).2.2⟩⟩
    refine ⟨fun a b hab ↦ hA (Nat.sub_le_sub_left hab _),?_,?_⟩
    · simp only [lineEnsembleSuffixFromReverse,Fin.val_zero,Nat.sub_zero]
    · simpa only [lineEnsembleSuffixFromReverse,Fin.val_last,Nat.sub_self] using h0

end HalfSpaceKPZ.Polymer
