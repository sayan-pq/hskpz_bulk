module

public import HalfSpaceKPZ.Polymer.AiryGeodesicEntranceEvents
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Infinite Airy optimizers from fixed-rank tightness in probability -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Coordinatewise uniform lower-tail tightness and one upper bound give
almost-sure existence of a convergent subsequence in the countable product.
The original sequence may leave every compact set infinitely often. -/
theorem ae_exists_tendsto_subseq_of_uniformCoordinateTightness
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℕ → ℝ) (b : ℝ)
    (hUpper : ∀ n ω r, X n ω r ≤ b)
    (hTight : ∀ (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ a : ℝ, ∀ n, μ {ω | X n ω r < a} ≤ ε) :
    ∀ᵐ ω ∂μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℕ → ℝ,
      Tendsto (fun n ↦ X (φ n) ω) atTop (𝓝 x) := by
  let B : Set Ω := {ω | ¬∃ K : Set (ℕ → ℝ), IsCompact K ∧ ∃ᶠ n in atTop, X n ω ∈ K}
  have hB : μ B = 0 := by
    by_contra hB'
    obtain ⟨ε,hε,hε'⟩ := exists_between (pos_iff_ne_zero.mpr hB')
    obtain ⟨δ,hδ,hSum⟩ := ENNReal.exists_pos_sum_of_countable' (ne_of_gt hε) ℕ
    choose a ha using fun r ↦ hTight r (δ r) (hδ r)
    let K : Set (ℕ → ℝ) := univ.pi (fun r ↦ Icc (a r) b)
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hProb (n : ℕ) : μ {ω | X n ω ∉ K} ≤ ε := by
      have hSub : {ω | X n ω ∉ K} ⊆ ⋃ r, {ω | X n ω r < a r} := by
        intro ω hω
        by_contra hc
        have ha' : ∀ r, a r ≤ X n ω r := by
          intro r
          exact not_lt.mp fun hl ↦ hc (mem_iUnion.mpr ⟨r,hl⟩)
        exact hω (fun r _ ↦ ⟨ha' r,hUpper n ω r⟩)
      refine (measure_mono hSub).trans ((measure_iUnion_le _).trans ?_)
      exact (tsum_le_tsum fun r ↦ ha r n).trans hSum.le
    let E (N : ℕ) : Set Ω := ⋂ n : {n : ℕ // N ≤ n}, {ω | X n.val ω ∉ K}
    have hE : Monotone E := by
      intro N M hNM ω hω
      exact mem_iInter.mpr fun n ↦ mem_iInter.mp hω ⟨n.val,hNM.trans n.property⟩
    have hBad : B ⊆ ⋃ N, E N := by
      intro ω hω
      have hNot : ¬ ∃ᶠ n in atTop, X n ω ∈ K := fun h ↦ hω ⟨K,hK,h⟩
      obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hNot)
      exact mem_iUnion.mpr ⟨N,mem_iInter.mpr fun n ↦ hN n.val n.property⟩
    have hE' (N : ℕ) : μ (E N) ≤ ε :=
      (measure_mono (iInter_subset _ ⟨N,le_rfl⟩)).trans (hProb N)
    apply (not_le_of_gt hε')
    exact (measure_mono hBad).trans (by
      rw [hE.measure_iUnion]
      exact iSup_le hE')
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hB] with ω hω
  have h : ∃ K : Set (ℕ → ℝ), IsCompact K ∧ ∃ᶠ n in atTop, X n ω ∈ K :=
    Classical.not_not.mp hω
  obtain ⟨K,hK,hMem⟩ := h
  obtain ⟨x,_,φ,hφ,hConv⟩ := hK.tendsto_subseq' hMem
  exact ⟨φ,hφ,x,hConv⟩

/-- Uniform tightness in probability of single-depth rightmost entrance
clocks suffices for a subsequential infinite optimizer on the actual
parabolic Airy law. The input does not require a limsup lower-tail bound. -/
theorem ae_exists_infiniteAiryGeodesic_of_uniform_entrance_tightness {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hTight : ∀ (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ a : ℝ, ∀ n,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic x y n f) (r+1) < a} ≤ ε) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ,
      Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (φ n)
        (rightmostAiryFiniteGeodesic x y (φ n) f)) atTop (𝓝 c) ∧
      IsInfiniteLineEnsembleGeodesic f 0 y c := by
  let X (n : ℕ) (f : ℕ → C(ℝ,ℝ)) := lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f)
  have hY (n : ℕ) (f : ℕ → C(ℝ,ℝ)) : X n f 0 = y := by
    by_cases h : airySheetLastPassageStart x n ≤ y
    · exact lineEnsembleReverseJumpTimes_zero (isGreatest_rightmostAiryFiniteGeodesic x y n f h).1.1
    · simp only [X,rightmostAiryFiniteGeodesic,dite_eq_right h,lineEnsembleReverseJumpTimes]
  have hUpper (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (r : ℕ) : X n f r ≤ y := by
    by_cases h : airySheetLastPassageStart x n ≤ y
    · rw [← hY n f]
      exact antitone_lineEnsembleReverseJumpTimes
        (isGreatest_rightmostAiryFiniteGeodesic x y n f h).1.1.1 (Nat.zero_le r)
    · simp only [X,rightmostAiryFiniteGeodesic,dite_eq_right h,lineEnsembleReverseJumpTimes,le_refl]
  have hAll (r : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ a : ℝ, ∀ n, parabolicAiryRankedPathLaw {f | X n f r < a} ≤ ε := by
    cases r with
    | zero =>
      refine ⟨y,fun n ↦ ?_⟩
      simp only [hY,lt_self_iff_false,ofPred_false,measure_empty,zero_le]
    | succ r => exact hTight r ε hε
  filter_upwards [ae_exists_tendsto_subseq_of_uniformCoordinateTightness parabolicAiryRankedPathLaw
    X y hUpper hAll] with f hf
  obtain ⟨φ,hφ,c,hC⟩ := hf
  have hPath : ∀ᶠ n in atTop,
      rightmostAiryFiniteGeodesic x y (φ n) f ∈ lineEnsembleJumpTimes (φ n) (airySheetLastPassageStart x (φ n)) y ∧
      lineEnsembleLastPassage f 0 (φ n) (airySheetLastPassageStart x (φ n)) y =
        lineEnsemblePathWeight f 0 (φ n) (rightmostAiryFiniteGeodesic x y (φ n) f) := by
    filter_upwards [hφ.tendsto_atTop.eventually ((tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot y)]
      with n h
    exact (isGreatest_rightmostAiryFiniteGeodesic x y (φ n) f h).1
  exact ⟨φ,hφ,c,hC,isInfiniteLineEnsembleGeodesic_of_tendsto_reverseJumpTimes f 0 y
    (airySheetLastPassageStart x) (fun n ↦ rightmostAiryFiniteGeodesic x y n f) hφ.tendsto_atTop hPath hC⟩

/-- It is enough to bound the lower tails for all sufficiently large
depths. Finitely many earlier clocks have deterministic lower bounds. -/
theorem ae_exists_infiniteAiryGeodesic_of_eventual_entrance_tightness {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hTight : ∀ (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ a : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic x y n f) (r+1) < a} ≤ ε) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ,
      Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (φ n)
        (rightmostAiryFiniteGeodesic x y (φ n) f)) atTop (𝓝 c) ∧
      IsInfiniteLineEnsembleGeodesic f 0 y c := by
  apply ae_exists_infiniteAiryGeodesic_of_uniform_entrance_tightness hx y
  intro r ε hε
  obtain ⟨a,hA⟩ := hTight r ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  let S (n : ℕ) := min (airySheetLastPassageStart x n) y
  obtain ⟨B,hB⟩ := (Set.finite_range (fun n : Fin N ↦ S n.val)).bddBelow
  refine ⟨min a B,fun n ↦ ?_⟩
  by_cases h : N ≤ n
  · exact (measure_mono (fun (_ : ℕ → C(ℝ,ℝ)) hf ↦ lt_of_lt_of_le hf (min_le_left a B))).trans (hN n h)
  have hN' : n < N := Nat.lt_of_not_ge h
  have hLo (f : ℕ → C(ℝ,ℝ)) : min a B ≤ lineEnsembleReverseJumpTimes n
      (rightmostAiryFiniteGeodesic x y n f) (r+1) := by
    have h₁ : min a B ≤ S n := (min_le_right _ _).trans (hB ⟨⟨n,hN'⟩,rfl⟩)
    refine h₁.trans ?_
    unfold S
    by_cases h₂ : airySheetLastPassageStart x n ≤ y
    · have hP := (isGreatest_rightmostAiryFiniteGeodesic x y n f h₂).1.1
      rw [min_eq_left h₂,lineEnsembleReverseJumpTimes,← hP.2.1]
      exact hP.1 (Fin.zero_le _)
    · rw [min_eq_right (le_of_not_ge h₂),rightmostAiryFiniteGeodesic,dite_eq_right h₂,
        lineEnsembleReverseJumpTimes]
  have hEmpty : {f | lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f) (r+1) <
      min a B} = ∅ := eq_empty_iff_forall_notMem.mpr fun f hf ↦ (not_lt_of_ge (hLo f)) hf
  rw [hEmpty,measure_empty]
  exact hε.le

end HalfSpaceKPZ.Polymer
