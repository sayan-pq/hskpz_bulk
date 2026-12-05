module

public import HalfSpaceKPZ.Polymer.AiryRankedSmallIntervals
public import HalfSpaceKPZ.Polymer.AiryTopLineGapLimits
public import HalfSpaceKPZ.Polymer.FiniteRealOrthantLaw

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed

/-! # Finite-dimensional distributions of all ranked Airy lines -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A finite Hermite observation at any finite list of time and rank
indices. A rank absent at small particle numbers is assigned zero. -/
@[expose] def hermiteSoftEdgeRankedObservation {k q : ℕ} (n : ℕ) (s : Fin q → Fin (k+1))
    (i : Fin q → ℕ) (ω : ℕ → Fin (n+1) → ℝ) (j : Fin q) : ℝ :=
  if h : i j < n+1 then orderedConfiguration (hermiteSoftEdgeConfiguration n ω (s j)) ⟨i j,h⟩ else 0

theorem measurable_hermiteSoftEdgeRankedObservation {k q : ℕ} (n : ℕ)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) : Measurable (hermiteSoftEdgeRankedObservation n s i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : i j < n+1
  · simp only [hermiteSoftEdgeRankedObservation,h,dite_true]
    change Measurable ((fun x : Fin (n+1) → ℝ ↦ x ⟨i j,h⟩) ∘
      orderedConfiguration ∘ (fun ω ↦ hermiteSoftEdgeConfiguration n ω (s j)))
    apply (measurable_pi_apply _).comp (measurable_orderedConfiguration.comp ?_)
    apply Measurable.of_eval
    intro p
    have m : Measurable (fun ω : ℕ → Fin (n+1) → ℝ ↦ ω (s j).val) := measurable_pi_apply _
    exact (((measurable_pi_apply p).comp m).sub_const _).const_mul _
  · simp only [hermiteSoftEdgeRankedObservation,h,dite_false,measurable_const]

/-- The finite Hermite laws of arbitrary selected order statistics. -/
@[expose] def hermiteSoftEdgeRankedLaw {k q : ℕ} (n : ℕ) (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) : ProbabilityMeasure (Fin q → ℝ) :=
  ⟨(noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map
      (hermiteSoftEdgeRankedObservation n s i),
    (Measure.isProbabilityMeasure_map_iff (measurable_hermiteSoftEdgeRankedObservation n s i).aemeasurable).mpr
      inferInstance⟩

theorem hermiteSoftEdgeRankedLaw_real {k q : ℕ} (n : ℕ) (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ)
    {A : Set (Fin q → ℝ)} (mA : MeasurableSet A) :
    (hermiteSoftEdgeRankedLaw n t ht s i : Measure _).real A =
      (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).real
        (hermiteSoftEdgeRankedObservation n s i ⁻¹' A) := by
  unfold Measure.real
  change ((noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map
    (hermiteSoftEdgeRankedObservation n s i) A).toReal = _
  rw [Measure.map_apply (measurable_hermiteSoftEdgeRankedObservation n s i) mA]

private theorem eventually_hermiteSoftEdge_rank_present {q : ℕ} (i : Fin q → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j, i j < n+1 := by
  apply eventually_all.mpr
  intro j
  exact (eventually_ge_atTop (i j)).mono fun _ hn ↦ Nat.lt_succ_of_le hn

private theorem exists_tendsto_hermiteSoftEdgeRankedLaw_real_Iic {k q : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) (b : Fin q → ℝ)
    (L : ℝ) (hL : ∀ j, L ≤ b j) :
    ∃ P : ProbabilityMeasure (Fin (Fintype.card (Fin q → Bool)) → ℕ),
      (∀ z : Fin (Fintype.card (Fin q → Bool)) → ℝ, (∀ c, z c ∈ Ioo (0:ℝ) 1) →
        (∫ x, ∏ c, (z c)^(x c) ∂(P : Measure (Fin (Fintype.card (Fin q → Bool)) → ℕ))) =
          extendedAiryCountFredholm t (fun _ ↦ L) (fun p ↦ 1-z (airyUpperRaySignature s b p))) ∧
      Tendsto (fun n ↦ (hermiteSoftEdgeRankedLaw n t ht s i : Measure _).real (Iic b))
        atTop (𝓝 ((P : Measure _).real (airyOrderedCountOrthant i))) := by
  obtain ⟨P,hPGF,h⟩ := exists_tendsto_hermiteSoftEdge_ranked_orthant t ht
    (hermiteOccupiedSoftEdgeConvergence t).to_extended s b i L hL
  refine ⟨P,hPGF,h.congr' ?_⟩
  filter_upwards [eventually_hermiteSoftEdge_rank_present i] with n hn
  rw [hermiteSoftEdgeRankedLaw_real n t ht s i (measurableSet_realPi_Iic b)]
  congr 1
  ext ω
  change (∀ j, configurationAboveCount (hermiteSoftEdgeConfiguration n ω (s j)) (b j) ≤ i j) ↔
    ∀ j, hermiteSoftEdgeRankedObservation n s i ω j ≤ b j
  simp only [hermiteSoftEdgeRankedObservation,hn,dite_true,orderedConfiguration_le_iff_count]

private theorem eventually_hermiteSoftEdge_ranked_upper_tail {k q : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ n in atTop, (hermiteSoftEdgeRankedLaw n t ht s i : Measure (Fin q → ℝ)).real
      (Iic (fun _ ↦ B))ᶜ < ε := by
  obtain ⟨B,hB⟩ := ((tendsto_extendedAiryGapFunction_const_atTop t).eventually_const_lt
    (show 1-ε < 1 by linarith)).exists
  have hB' := (tendsto_hermiteSoftEdgeMaximaLaw_real_Iic t ht (fun _ ↦ B)).eventually_const_lt hB
  refine ⟨B,?_⟩
  filter_upwards [hB',eventually_hermiteSoftEdge_rank_present i] with n hn hi
  let μ := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
  let g (ω : ℕ → Fin (n+1) → ℝ) (j : Fin (k+1)) :=
    (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ *
      (configurationMaximum (ω j.val) - 2*Real.sqrt ((n+1:ℕ):ℝ))
  have mg : Measurable g := Measurable.of_eval fun j ↦
    (((measurable_configurationMaximum _).comp (measurable_pi_apply j.val)).sub_const _).const_mul _
  let C : Set (Fin (k+1) → ℝ) := Iic (fun _ ↦ B)
  have mC : MeasurableSet C := measurableSet_realPi_Iic _
  have hC : (hermiteSoftEdgeMaximaLaw n t ht).real C = μ.real (g ⁻¹' C) := by
    unfold hermiteSoftEdgeMaximaLaw noncollidingOUMaximaLaw Measure.real
    rw [Measure.map_apply mg mC]
  rw [hermiteSoftEdgeRankedLaw_real n t ht s i (measurableSet_realPi_Iic _).compl]
  have hsub : g ⁻¹' C ⊆ hermiteSoftEdgeRankedObservation n s i ⁻¹' Iic (fun _ ↦ B) := by
    intro ω hω j
    rw [hermiteSoftEdgeRankedObservation,dite_eq_left (hi j),orderedConfiguration,Function.comp_apply]
    apply le_trans _ (hω (s j))
    apply mul_le_mul_of_nonneg_left (sub_le_sub_right _ _) (inv_nonneg.mpr (by
      unfold hermiteSoftEdgeSpatialMesh
      positivity))
    exact (configurationMaximum_le_iff _ _).mp le_rfl _
  have hLe := measureReal_mono (μ := μ) (compl_subset_compl.mpr hsub)
  rw [← Set.preimage_compl,measureReal_compl (mC.preimage mg),probReal_univ,← hC] at hLe
  exact hLe.trans_lt (by change 1-ε < (hermiteSoftEdgeMaximaLaw n t ht).real C at hn; linarith)

private theorem isTight_hermiteSoftEdgeRankedLaw {k q : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    IsTightMeasureSet (range fun n ↦ (hermiteSoftEdgeRankedLaw n t ht s i : Measure (Fin q → ℝ))) := by
  classical
  let μ (n : ℕ) := (hermiteSoftEdgeRankedLaw n t ht s i : Measure (Fin q → ℝ))
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt (μ := μ)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨0,fun _ _ ↦ he ▸ le_top⟩
  let δ : ℝ := ε.toReal / (2*((q:ℝ)+1))
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' he) (by positivity)
  obtain ⟨B,hB⟩ := eventually_hermiteSoftEdge_ranked_upper_tail t ht s i hδ
  choose A hA using fun j ↦ eventually_hermiteSoftEdge_ranked_lower_tail t ht
    (hermiteOccupiedSoftEdgeConvergence t).to_extended (s j) (i j) hδ
  obtain ⟨a,ha⟩ := Finite.bddAbove_range (fun j ↦ |A j|)
  refine ⟨max 0 (max |B| a),fun r hr ↦ ?_⟩
  have hr₀ : 0 ≤ r := (le_max_left _ _).trans hr
  let E : Set (Fin q → ℝ) := {x | r < ‖x‖}
  let Z (j : Fin q) : Set (Fin q → ℝ) := {x | x j ≤ A j}
  have mZ (j : Fin q) : MeasurableSet (Z j) := (measurable_pi_apply j) measurableSet_Iic
  have hSub : E ⊆ (Iic (fun _ ↦ B))ᶜ ∪ ⋃ j, Z j := by
    intro x hx
    by_cases hb : x ∈ Iic (fun _ ↦ B)
    · apply Or.inr
      by_contra h
      have hn : ‖x‖ ≤ r := (pi_norm_le_iff_of_nonneg hr₀).2 fun j ↦ by
        have hAj : A j ≤ x j := by
          by_contra! hj
          exact h (mem_iUnion.mpr ⟨j,hj.le⟩)
        have hAbs : |A j| ≤ r := (ha (mem_range_self j)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
        have hBj : x j ≤ B := hb j
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨(neg_le_neg hAbs).trans ((neg_abs_le _).trans hAj),
          hBj.trans ((le_abs_self _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hr)))⟩
      exact (not_lt_of_ge hn) hx
    · exact Or.inl hb
  have hlim : ∀ᶠ n in atTop, μ n E ≤ ε := by
    filter_upwards [hB,eventually_all.mpr hA,eventually_hermiteSoftEdge_rank_present i] with n hn ha' hi
    have hZ (j : Fin q) : (μ n).real (Z j) < δ := by
      rw [hermiteSoftEdgeRankedLaw_real n t ht s i (mZ j)]
      have hP : hermiteSoftEdgeRankedObservation n s i ⁻¹' Z j =
          {ω | configurationAboveCount (hermiteSoftEdgeConfiguration n ω (s j)) (A j) ≤ i j} := by
        ext ω
        change hermiteSoftEdgeRankedObservation n s i ω j ≤ A j ↔ _
        simp only [hermiteSoftEdgeRankedObservation,dite_eq_left (hi j),orderedConfiguration_le_iff_count,mem_ofPred_eq]
      rw [hP]
      exact ha' j
    have hbound := (measureReal_mono (μ := μ n) hSub).trans
      ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_iUnion_fintype_le _) _))
    have hsum : (∑ j : Fin q, (μ n).real (Z j)) ≤ (q:ℝ)*δ := by
      calc
        _ ≤ ∑ _j : Fin q, δ := Finset.sum_le_sum (fun j _ ↦ (hZ j).le)
        _ = _ := by simp
    have hs : (μ n).real E ≤ ((q:ℝ)+1)*δ := by linarith
    have hsε : ((q:ℝ)+1)*δ ≤ ε.toReal := by
      have heq : ((q:ℝ)+1)*δ = ε.toReal/2 := by
        dsimp [δ]
        field_simp
      rw [heq]
      linarith [ENNReal.toReal_nonneg (a := ε)]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).1 (hs.trans hsε)
  exact (limsup_le_limsup hlim).trans_eq (limsup_const ε)

private theorem eventually_hermiteSoftEdgeRankedLaw_orthant_right {k q : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) (b : Fin q → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin q → ℝ, (∀ j, b j < c j) ∧ ∀ᶠ n in atTop,
      (hermiteSoftEdgeRankedLaw n t ht s i : Measure _).real (Iic c) ≤
        (hermiteSoftEdgeRankedLaw n t ht s i : Measure _).real (Iic b) + ε := by
  let δ := ε / ((q:ℝ)+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose r hr hR using fun j ↦ eventually_hermiteSoftEdge_short_interval t ht
    (hermiteOccupiedSoftEdgeConvergence t).to_extended (s j) (b j) hδ
  let c (j : Fin q) := b j+r j
  refine ⟨c,fun j ↦ lt_add_of_pos_right _ (hr j),?_⟩
  filter_upwards [eventually_all.mpr hR,eventually_hermiteSoftEdge_rank_present i] with n hn hi
  let μ := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
  let f := hermiteSoftEdgeRankedObservation n s i
  let U (j : Fin q) := {ω | ∃ p, hermiteSoftEdgeConfiguration n ω (s j) p ∈ Ioc (b j) (c j)}
  have hSub : f ⁻¹' Iic c ⊆ f ⁻¹' Iic b ∪ ⋃ j, U j := by
    intro ω hc
    by_cases hb : f ω ∈ Iic b
    · exact Or.inl hb
    · right
      obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, f ω j ≤ b j from hb)
      refine mem_iUnion.mpr ⟨j,?_⟩
      let x := hermiteSoftEdgeConfiguration n ω (s j)
      let p := Tuple.sortDesc x ⟨i j,hi j⟩
      have hp : f ω j = x p := by
        simp only [f,hermiteSoftEdgeRankedObservation,dite_eq_left (hi j),orderedConfiguration,
          Function.comp_apply,x,p]
      refine ⟨p,?_⟩
      change b j < x p ∧ x p ≤ c j
      rw [← hp]
      exact ⟨lt_of_not_ge hj,hc j⟩
  rw [hermiteSoftEdgeRankedLaw_real n t ht s i (measurableSet_realPi_Iic c),
    hermiteSoftEdgeRankedLaw_real n t ht s i (measurableSet_realPi_Iic b)]
  have hbound := (measureReal_mono (μ := μ) hSub).trans
    ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_iUnion_fintype_le _) _))
  have hsum : (∑ j : Fin q, μ.real (U j)) ≤ (q:ℝ)*δ := by
    calc
      _ ≤ ∑ _j : Fin q, δ := Finset.sum_le_sum (fun j _ ↦ (hn j).le)
      _ = _ := by simp
  have hqe : (q:ℝ)*δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < (q:ℝ)+1)).mpr (by linarith)
  linarith

private theorem orthant_cdf_of_weak_cluster_with_right_bound {q : ℕ} {l : Filter ℕ} [l.NeBot]
    {μs : ℕ → ProbabilityMeasure (Fin q → ℝ)} {μ : ProbabilityMeasure (Fin q → ℝ)}
    {F : (Fin q → ℝ) → ℝ} (hweak : Tendsto μs l (𝓝 μ))
    (hcdf : ∀ b, Tendsto (fun n ↦ (μs n : Measure _).real (Iic b)) l (𝓝 (F b)))
    (hRight : ∀ (b : Fin q → ℝ) (ε : ℝ), 0 < ε → ∃ c : Fin q → ℝ, (∀ j, b j < c j) ∧ ∀ᶠ n in l,
      (μs n : Measure _).real (Iic c) ≤ (μs n : Measure _).real (Iic b) + ε)
    (b : Fin q → ℝ) : (μ : Measure _).real (Iic b) = F b := by
  have hn (c : Fin q → ℝ) : 0 ≤ F c :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hcdf c) fun _ ↦ ENNReal.toReal_nonneg
  have hmass (c : Fin q → ℝ) :
      Tendsto (fun n ↦ (μs n : Measure _) (Iic c)) l (𝓝 (ENNReal.ofReal (F c))) := by
    have h := (ENNReal.continuous_ofReal.tendsto (F c)).comp (hcdf c)
    refine h.congr fun n ↦ ?_
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hlo := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak (isClosed_Iic (a := b))
  rw [(hmass b).limsup_eq] at hlo
  have hlower : F b ≤ (μ : Measure _).real (Iic b) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hlo
    simpa only [ENNReal.toReal_ofReal (hn b),Measure.real] using h
  apply le_antisymm _ hlower
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c,hbc,hc⟩ := hRight b ε hε
  let V : Set (Fin q → ℝ) := ⋂ j, {x | x j < c j}
  have hV : IsOpen V := isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_apply j) continuous_const
  have hleft : Iic b ⊆ V := fun x hx ↦ mem_iInter.mpr fun j ↦ (hx j).trans_lt (hbc j)
  have hright : V ⊆ Iic c := fun x hx j ↦ (mem_iInter.mp hx j).le
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hV
  have hple := liminf_le_liminf (f := l) (Eventually.of_forall (fun n ↦
    measure_mono (μ := (μs n : Measure _)) hright))
  rw [(hmass c).liminf_eq] at hple
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono (μ := (μ : Measure _)) hleft).trans (hp.trans hple))
  have h' : (μ : Measure _).real (Iic b) ≤ F c := by
    simpa only [ENNReal.toReal_ofReal (hn c),Measure.real] using h
  exact h'.trans (le_of_tendsto_of_tendsto (hcdf c) ((hcdf b).add_const ε) hc)

/-- Arbitrary finite lists of Airy line heights have real joint laws, and
the entire sequence of genuine Hermite laws converges to them. Every joint
lower orthant is the exact ranked event in the corresponding cell-count
law with the Airy Fredholm generating function. -/
theorem exists_tendsto_airyRankedFiniteLaw {k q : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    ∃ P : ProbabilityMeasure (Fin q → ℝ),
      Tendsto (fun n ↦ hermiteSoftEdgeRankedLaw n t ht s i) atTop (𝓝 P) ∧
      ∀ (b : Fin q → ℝ) (L : ℝ), (∀ j, L ≤ b j) →
      ∃ Q : ProbabilityMeasure (Fin (Fintype.card (Fin q → Bool)) → ℕ),
        (∀ z : Fin (Fintype.card (Fin q → Bool)) → ℝ, (∀ c, z c ∈ Ioo (0:ℝ) 1) →
          (∫ x, ∏ c, (z c)^(x c) ∂(Q : Measure (Fin (Fintype.card (Fin q → Bool)) → ℕ))) =
            extendedAiryCountFredholm t (fun _ ↦ L) (fun p ↦ 1-z (airyUpperRaySignature s b p))) ∧
        (P : Measure _).real (Iic b) = (Q : Measure _).real (airyOrderedCountOrthant i) := by
  let μ n := hermiteSoftEdgeRankedLaw n t ht s i
  let S := closure (range μ)
  have hS : IsCompact S := by
    apply isCompact_closure_of_isTightMeasureSet
    have hE : {p : Measure (Fin q → ℝ) | ∃ a ∈ range μ, (a : Measure (Fin q → ℝ)) = p} =
        range (fun n ↦ (μ n : Measure (Fin q → ℝ))) := by
      ext p
      constructor
      · rintro ⟨a,⟨n,rfl⟩,rfl⟩
        exact mem_range_self n
      · rintro ⟨n,rfl⟩
        exact ⟨μ n,mem_range_self n,rfl⟩
    rw [hE]
    exact isTight_hermiteSoftEdgeRankedLaw t ht s i
  have hRange : ∀ᶠ n in atTop, μ n ∈ S := Eventually.of_forall fun n ↦ subset_closure (mem_range_self n)
  obtain ⟨P,_,hP⟩ := hS.exists_mapClusterPt (le_principal_iff.mpr hRange)
  have hAll (b : Fin q → ℝ) : ∃ a : ℝ, Tendsto (fun n ↦ (μ n : Measure _).real (Iic b)) atTop (𝓝 a) := by
    obtain ⟨L,hL⟩ := Finite.bddBelow_range b
    obtain ⟨Q,_,hQ⟩ := exists_tendsto_hermiteSoftEdgeRankedLaw_real_Iic t ht s i b L
      (fun j ↦ hL (mem_range_self j))
    exact ⟨_,hQ⟩
  choose F hF using hAll
  have hValue (p : ProbabilityMeasure (Fin q → ℝ)) (hp : MapClusterPt p atTop μ) (b : Fin q → ℝ) :
      (p : Measure _).real (Iic b) = F b := by
    obtain ⟨U,hU,hUp⟩ := mapClusterPt_iff_ultrafilter.mp hp
    apply orthant_cdf_of_weak_cluster_with_right_bound hUp (fun b ↦ (hF b).mono_left hU) _ b
    intro c ε hε
    obtain ⟨d,hd,hRight⟩ := eventually_hermiteSoftEdgeRankedLaw_orthant_right t ht s i c hε
    exact ⟨d,hd,hRight.filter_mono hU⟩
  refine ⟨P,hS.tendsto_nhds_of_unique_mapClusterPt hRange ?_,?_⟩
  · intro p _ hp
    apply ProbabilityMeasure.toMeasure_injective
    exact measure_realPi_eq_of_real_Iic fun b ↦ (hValue p hp b).trans (hValue P hP b).symm
  · intro b L hL
    obtain ⟨Q,hPGF,hQ⟩ := exists_tendsto_hermiteSoftEdgeRankedLaw_real_Iic t ht s i b L hL
    exact ⟨Q,hPGF,(hValue P hP b).trans (tendsto_nhds_unique (hF b) hQ)⟩

/-- The limiting law at a finite list of queried ranks and times. -/
@[expose] def airyRankedFiniteLaw {k q : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) : ProbabilityMeasure (Fin q → ℝ) :=
  (exists_tendsto_airyRankedFiniteLaw t ht s i).choose

theorem tendsto_hermiteSoftEdgeRankedLaw {k q : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    Tendsto (fun n ↦ hermiteSoftEdgeRankedLaw n t ht s i) atTop (𝓝 (airyRankedFiniteLaw t ht s i)) :=
  (exists_tendsto_airyRankedFiniteLaw t ht s i).choose_spec.1


/-- The genuine finite Hermite laws converge at every lower orthant,
including thresholds where weak convergence alone would not suffice. -/
theorem tendsto_hermiteSoftEdgeRankedLaw_real_Iic {k q : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) (b : Fin q → ℝ) :
    Tendsto (fun n ↦ (hermiteSoftEdgeRankedLaw n t ht s i : Measure _).real (Iic b)) atTop
      (𝓝 ((airyRankedFiniteLaw t ht s i : Measure _).real (Iic b))) := by
  have hAll (c : Fin q → ℝ) : ∃ a : ℝ,
      Tendsto (fun n ↦ (hermiteSoftEdgeRankedLaw n t ht s i : Measure _).real (Iic c)) atTop (𝓝 a) := by
    obtain ⟨L,hL⟩ := Finite.bddBelow_range c
    obtain ⟨Q,_,hQ⟩ := exists_tendsto_hermiteSoftEdgeRankedLaw_real_Iic t ht s i c L
      (fun j ↦ hL (mem_range_self j))
    exact ⟨_,hQ⟩
  choose C hC using hAll
  rw [orthant_cdf_of_weak_cluster_with_right_bound (tendsto_hermiteSoftEdgeRankedLaw t ht s i) hC
    (fun c ε hε ↦ eventually_hermiteSoftEdgeRankedLaw_orthant_right t ht s i c hε) b]
  exact hC b

/-- The finite ranked law is projective under coordinate selections,
including permutations and repetitions, on a fixed time grid. -/
theorem airyRankedFiniteLaw_map_queries {k q m : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) (e : Fin m → Fin q) :
    (airyRankedFiniteLaw t ht s i).map (fun x ↦ x ∘ e) =
      airyRankedFiniteLaw t ht (s ∘ e) (i ∘ e) := by
  let f (x : Fin q → ℝ) := x ∘ e
  have hC : Continuous f := continuous_pi fun j ↦ continuous_apply (e j)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_hermiteSoftEdgeRankedLaw t ht s i) hC
  have hFinite (n : ℕ) : (hermiteSoftEdgeRankedLaw n t ht s i).map f =
      hermiteSoftEdgeRankedLaw n t ht (s ∘ e) (i ∘ e) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [hermiteSoftEdgeRankedLaw,ProbabilityMeasure.coe_mk]
    exact Measure.map_map hC.measurable (measurable_hermiteSoftEdgeRankedObservation n s i)
  exact tendsto_nhds_unique (h.congr hFinite) (tendsto_hermiteSoftEdgeRankedLaw t ht (s ∘ e) (i ∘ e))

end HalfSpaceKPZ.Polymer
