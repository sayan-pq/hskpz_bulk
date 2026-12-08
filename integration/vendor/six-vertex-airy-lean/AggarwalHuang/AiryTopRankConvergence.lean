import AggarwalHuang.AiryGridProbability
import AggarwalHuang.FiniteOccupancyConvergence
import SixVertexJams.OrthantTightness

/-!
# Convergence of the ordered top ranks at one time

A finite occupied grid recovers the threshold counts on the event
of no upper exit or cell collision. The limiting error goes to zero.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams LineEnsemble Brownian Dyson Airy
open scoped ENNReal Topology

noncomputable section

private theorem softEdgeGapEvent_singleton_eq (n : ℕ) (t : ℝ) (S : Set ℝ) :
    softEdgeGapEvent n (singletonSoftEdgeTimeEquiv t) (verticalRegion ({t} : Finset ℝ) S) =
      {p | ∀ i, observeSoftEdgeDysonAt n t p i ∉ S} := by
  ext p
  simp only [softEdgeGapEvent,softEdgeRegionCount,mem_setOf_eq,Finite.card_eq_zero_iff]
  constructor
  · intro h i hi
    exact h.false ⟨(0,i),hi⟩
  · intro h
    refine ⟨?_⟩
    rintro ⟨⟨i,j⟩,hj⟩
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst i
    exact h j hj

theorem airyOneTimeGap_eq (t : ℝ) (S : Set ℝ) :
    {L | regionCount ({t} : Finset ℝ) (verticalRegion ({t} : Finset ℝ) S) L = 0} =
      {L : Ensemble | ∀ i, L i t ∉ S} := by
  ext L
  simp only [regionCount, Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem,mem_setOf_eq]
  constructor
  · intro h i
    exact h (⟨t,Finset.mem_singleton_self t⟩,i)
  · rintro h ⟨u,i⟩
    have hu : u.val = t := Finset.mem_singleton.mp u.property
    simpa [regionLabels,verticalRegion,hu] using h i

theorem measurableSet_void {Ω L : Type*} [MeasurableSpace Ω] [Countable L]
    {X : Ω → L → ℝ} (hX : ∀ i, Measurable (fun ω => X ω i)) {S : Set ℝ}
    (hS : MeasurableSet S) : MeasurableSet {ω | ∀ i, X ω i ∉ S} := by
  rw [show {ω | ∀ i, X ω i ∉ S} = ⋂ i, (fun ω => X ω i) ⁻¹' Sᶜ by ext ω; simp]
  exact MeasurableSet.iInter fun i => hX i hS.compl

theorem tendsto_rankGridOccupation_test {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    {J : Type*} [Fintype J] [DecidableEq J] (t : ℝ) (s : J → ℝ) (a : ℝ) (d : ℕ)
    (P : Finset (Fin (AiryCells.cellCount d) × Finset J) → Prop) :
    Tendsto (fun n => (hermitianBridgeFamilyMeasure n).real
      {p | P (rankGridOccupied (observeSoftEdgeDysonAt n t p) s a d)}) atTop
      (𝓝 (μ.real {L | P (rankGridOccupied (fun i => L i t) s a d)})) := by
  letI : IsProbabilityMeasure μ := hμ.1
  let f (n : ℕ) (p : BridgeFamily n) := rankGridOccupied (observeSoftEdgeDysonAt n t p) s a d
  let g (L : Ensemble) := rankGridOccupied (fun i => L i t) s a d
  have hF (n : ℕ) (S : Finset (Fin (AiryCells.cellCount d) × Finset J)) :
      {p | f n p ⊆ S} =
        {p | ∀ i, observeSoftEdgeDysonAt n t p i ∉ rankGridExcludedRegion s a d S} := by
    ext p
    exact rankGridOccupied_subset_iff_void _ _ _ _ _
  have hG (S : Finset (Fin (AiryCells.cellCount d) × Finset J)) :
      {L | g L ⊆ S} = {L : Ensemble | ∀ i, L i t ∉ rankGridExcludedRegion s a d S} := by
    ext L
    exact rankGridOccupied_subset_iff_void _ _ _ _ _
  apply tendsto_finiteOccupation_test_of_lowerEvents hermitianBridgeFamilyMeasure μ f g
  · intro n S
    rw [hF]
    exact measurableSet_void
      (fun i => (measurable_pi_apply i).comp (measurable_observeSoftEdgeDysonAt n t))
      (measurableSet_rankGridExcludedRegion s a d S)
  · intro S
    rw [hG]
    exact measurableSet_void (fun i => measurable_eval i t)
      (measurableSet_rankGridExcludedRegion s a d S)
  · intro S
    let R := rankGridExcludedRegion s a d S
    let T : Finset ℝ := {t}
    let B := verticalRegion T R
    have hB : MeasurableSet B :=
      measurableSet_verticalRegion _ (measurableSet_rankGridExcludedRegion s a d S)
    have hAbove : ∀ z ∈ B, a ≤ z.2 :=
      fun z hz => (rankGridExcludedRegion_subset_Ioi s a d S hz).le
    have h := tendsto_softEdgeGapProbability (singletonSoftEdgeTimeEquiv t)
      (singletonSoftEdgeTimeEquiv_strictMono t) hB hAbove
    rw [(airy_gapProbability_hasSum hμ T B hB a hAbove).tsum_eq] at h
    simp_rw [measureReal_def,hF,hG,← softEdgeGapEvent_singleton_eq,← airyOneTimeGap_eq]
    exact h

private theorem descendingRank_le_iff_countAbove {n : ℕ} {x : Fin n → ℝ}
    (hx : Antitone x) (j : Fin n) (s : ℝ) :
    x j ≤ s ↔ Nat.card {i : Fin n // s < x i} ≤ j.val := by
  let S := {i : Fin n // s < x i}
  constructor
  · intro h
    let f : S → Fin j.val := fun i => ⟨i.val.val,lt_of_not_ge fun hj =>
      i.property.not_ge ((hx hj).trans h)⟩
    have hf : Function.Injective f := fun i k he =>
      Subtype.ext (Fin.ext (congrArg (fun j : Fin j.val => j.val) he))
    simpa using Nat.card_le_card_of_injective f hf
  · contrapose!
    intro h
    let f (i : Fin (j.val+1)) : S :=
      ⟨⟨i.val,i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩,
        h.trans_le (hx (Nat.lt_succ_iff.mp i.isLt))⟩
    have hf : Function.Injective f := fun i k he =>
      Fin.ext (congrArg (fun w : S => w.val.val) he)
    have hC : j.val+1 ≤ Nat.card S := by simpa using Nat.card_le_card_of_injective f hf
    exact hC

theorem increasingRank_le_iff_countAbove {n : ℕ} {x : Fin n → ℝ}
    (hx : Monotone x) (j : Fin n) (s : ℝ) :
    x j.rev ≤ s ↔ Nat.card {i : Fin n // s < x i} ≤ j.val := by
  have h := descendingRank_le_iff_countAbove
    (show Antitone (x ∘ Fin.rev) from fun _ _ hij => hx (Fin.rev_le_rev.mpr hij)) j s
  let e : {i : Fin n // s < (x ∘ Fin.rev) i} ≃ {i : Fin n // s < x i} := {
    toFun i := ⟨i.val.rev,i.property⟩
    invFun i := ⟨i.val.rev,by simpa using i.property⟩
    left_inv i := Subtype.ext (Fin.rev_rev _)
    right_inv i := Subtype.ext (Fin.rev_rev _) }
  rw [Nat.card_congr e] at h
  exact h

theorem ae_monotone_observeSoftEdgeDysonAt {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ∀ᵐ p ∂hermitianBridgeFamilyMeasure n, Monotone (observeSoftEdgeDysonAt n t p) := by
  filter_upwards [hermitianBridgeFamilyMeasure_ordered_ae n] with p hp
  intro i j hij
  let u := bridgeUnitTimeOfStationary (t*hermiteEdgeStep n)
  have hS := bridgeStationaryScale_pos (bridgeUnitTimeOfStationary_interior (t*hermiteEdgeStep n))
  have hP : 0 ≤ ((n:ℝ)^(-(1/6:ℝ)))⁻¹ := by positivity
  change ((n:ℝ)^(-(1/6:ℝ)))⁻¹*((bridgeStationaryScale u)⁻¹*observeBridgeFamily u p i -
      2*Real.sqrt n) ≤ ((n:ℝ)^(-(1/6:ℝ)))⁻¹*((bridgeStationaryScale u)⁻¹*observeBridgeFamily u p j -
      2*Real.sqrt n)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (hp u hij) (inv_nonneg.mpr hS.le)) _) hP

theorem airyCountAbove_eq_nat_card {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) :
    ∀ᵐ L ∂μ, airyCountAbove t s L = (Nat.card {i : ℕ // s < L i t} : ℝ≥0∞) := by
  let T : Finset ℝ := {t}
  let R := upperRegion T (fun _ => s)
  have hR : MeasurableSet R := measurableSet_lt measurable_const measurable_snd
  filter_upwards [regionLabels_finite_ae hμ T R hR s
    (fun _ hz => (show s < _ from hz).le)] with L hL
  let S := regionLabels T R L
  let e : S ≃ {i : ℕ // s < L i t} := {
    toFun z := ⟨z.val.2,by
      have ht : z.val.1.val = t := Finset.mem_singleton.mp z.val.1.property
      have h : s < L z.val.2 z.val.1.val := z.property
      rwa [ht] at h⟩
    invFun i := ⟨(⟨t,Finset.mem_singleton_self t⟩,i.val),i.property⟩
    left_inv z := Subtype.ext (Prod.ext (Subtype.ext (Finset.mem_singleton.mp z.val.1.property).symm) rfl)
    right_inv _ := rfl }
  have hCard := Nat.card_congr e
  letI : Fintype S := hL.fintype
  change Measure.count S = _
  rw [Measure.count_apply_finite _ hL,← Set.ncard_eq_toFinset_card _ hL]
  exact congrArg (fun n : ℕ => (n:ℝ≥0∞)) hCard

/-- The (k) largest centered and rescaled eigenvalues, indexed from zero. -/
def softEdgeTopRankObservation (n : ℕ) (t : ℝ) (k : ℕ) (p : BridgeFamily n) : Fin k → ℝ :=
  fun j => if hj : j.val < n then observeSoftEdgeDysonAt n t p (Fin.rev ⟨j.val,hj⟩) else 0

theorem measurable_softEdgeTopRankObservation (n : ℕ) (t : ℝ) (k : ℕ) :
    Measurable (softEdgeTopRankObservation n t k) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j.val < n
  · simpa only [softEdgeTopRankObservation, dif_pos hj, Function.comp_def] using
      (measurable_pi_apply (Fin.rev ⟨j.val,hj⟩)).comp (measurable_observeSoftEdgeDysonAt n t)
  · simpa only [softEdgeTopRankObservation,dif_neg hj] using
      (measurable_const : Measurable (fun _ : BridgeFamily n => (0:ℝ)))

def softEdgeTopRankLaw (n : ℕ) (t : ℝ) (k : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
  (hermitianBridgeFamilyLaw n).map (softEdgeTopRankObservation n t k)

theorem measurable_airyTopRankObservation (t : ℝ) (k : ℕ) :
    Measurable (fun (L : Ensemble) (j : Fin k) => L j.val t) :=
  Measurable.of_eval fun j => measurable_eval j.val t

def airyTopRankLaw (A : ProbabilityMeasure Ensemble) (t : ℝ) (k : ℕ) :
    ProbabilityMeasure (Fin k → ℝ) :=
  A.map (fun (L : Ensemble) (j : Fin k) => L j.val t)

theorem abs_measureReal_sub_le_of_ae_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E F B : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∉ B → (ω ∈ E ↔ ω ∈ F)) :
    |μ.real E - μ.real F| ≤ μ.real B := by
  have hE : ∀ᵐ ω ∂μ, ω ∈ E → ω ∈ F ∪ B := h.mono fun ω hw hE => by
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · exact Or.inl ((hw hb).mp hE)
  have hF : ∀ᵐ ω ∂μ, ω ∈ F → ω ∈ E ∪ B := h.mono fun ω hw hF => by
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · exact Or.inl ((hw hb).mpr hF)
  have h₁ : μ.real E ≤ μ.real F + μ.real B :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hE)).trans
    (measureReal_union_le (μ := μ) F B)
  have h₂ : μ.real F ≤ μ.real E + μ.real B :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hF)).trans
    (measureReal_union_le (μ := μ) E B)
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem tendsto_softEdgeTopRankCDF (A : ProbabilityMeasure Ensemble)
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) (t : ℝ) {k : ℕ} (s : Fin k → ℝ) :
    Tendsto (fun n => (hermitianBridgeFamilyMeasure n).real
      {p | softEdgeTopRankObservation n t k p ≤ s}) atTop
      (𝓝 ((A : Measure Ensemble).real {L | ∀ j : Fin k, L j.val t ≤ s j})) := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : ℝ, ∀ j : Fin k, a ≤ s j := by
    by_cases hk : Nonempty (Fin k)
    · letI := hk
      exact ⟨Finset.univ.inf' Finset.univ_nonempty s,fun j => Finset.inf'_le s (Finset.mem_univ j)⟩
    · exact ⟨0,fun j => (hk ⟨j⟩).elim⟩
  let P (d : ℕ) (R : Finset (Fin (AiryCells.cellCount d) × Finset (Fin k))) :=
    ∀ j : Fin k, (R.filter fun c => j ∈ c.2).card ≤ j.val
  let Q (d : ℕ) (L : Ensemble) := P d (rankGridOccupied (fun i => L i t) s a d)
  let H (n d : ℕ) (p : BridgeFamily n) := P d (rankGridOccupied (observeSoftEdgeDysonAt n t p) s a d)
  let μ := (A : Measure Ensemble)
  let U := μ.real {L | ∀ j : Fin k, L j.val t ≤ s j}
  let V (n : ℕ) := (hermitianBridgeFamilyMeasure n).real {p | softEdgeTopRankObservation n t k p ≤ s}
  have hU (d : ℕ) : |U - μ.real {L | Q d L}| ≤ airyRankGridError t a d := by
    refine (abs_measureReal_sub_le_of_ae_iff (B := {L | rankGridBad (fun i => L i t) a d}) ?_).trans
      (measureReal_airy_rankGridBad_le hA t a d)
    have hCount : ∀ᵐ L ∂μ, ∀ j : Fin k,
        airyCountAbove t (s j) L = (Nat.card {i : ℕ // s j < L i t}:ℝ≥0∞) :=
      ae_all_iff.mpr fun j => airyCountAbove_eq_nat_card hA t (s j)
    filter_upwards [hA.2.1,hCount] with L hL hN hGood
    unfold Q P
    apply forall_congr'
    intro j
    rw [rank_le_iff_count_le hL t (s j) j.val,hN j]
    norm_cast
    rw [rankGridCount_eq_countAbove _ _ _ _ (rankGridGood_upper hGood)
      (fun b _ _ => rankGridGood_unique hGood b) j (ha j)]
  have hV {n : ℕ} (hk : k ≤ n) (hn : 0 < n) (d : ℕ) :
      |V n - (hermitianBridgeFamilyMeasure n).real {p | H n d p}| ≤ finiteRankGridError n t a d := by
    refine (abs_measureReal_sub_le_of_ae_iff
      (B := {p | rankGridBad (observeSoftEdgeDysonAt n t p) a d}) ?_).trans
      (measureReal_finite_rankGridBad_le hn t a d)
    filter_upwards [ae_monotone_observeSoftEdgeDysonAt hn t] with p hp hGood
    change (∀ j : Fin k, softEdgeTopRankObservation n t k p j ≤ s j) ↔ H n d p
    unfold H P
    apply forall_congr'
    intro j
    have hj : j.val < n := j.isLt.trans_le hk
    unfold softEdgeTopRankObservation
    rw [dif_pos hj,increasingRank_le_iff_countAbove hp]
    rw [rankGridCount_eq_countAbove _ _ _ _ (rankGridGood_upper hGood)
      (fun b _ _ => rankGridGood_unique hGood b) j (ha j)]
  change Tendsto V atTop (𝓝 U)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hNear := (Metric.tendsto_nhds.mp (tendsto_airyRankGridError_zero t a)) (ε/4) (by positivity)
  obtain ⟨d,hd⟩ := hNear.exists
  have hd' : airyRankGridError t a d < ε/4 := by
    rw [Real.dist_eq,sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hMid : Tendsto (fun n => (hermitianBridgeFamilyMeasure n).real {p | H n d p}) atTop
      (𝓝 (μ.real {L | Q d L})) := tendsto_rankGridOccupation_test hA t s a d (P d)
  have hNear' := (Metric.tendsto_nhds.mp (tendsto_finiteRankGridError t a d)) (ε/4) (by positivity)
  have hNear'' := (Metric.tendsto_nhds.mp hMid) (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop (0:ℕ),hNear',hNear'']
    with n hn hpos h₁ h₂
  rw [Real.dist_eq] at h₁ h₂ ⊢
  have h₃ := hV hn hpos d
  have h₄ := hU d
  calc
    |V n - U| ≤ |V n - (hermitianBridgeFamilyMeasure n).real {p | H n d p}| +
        |(hermitianBridgeFamilyMeasure n).real {p | H n d p} - μ.real {L | Q d L}| +
        |U - μ.real {L | Q d L}| := by
      have h := abs_sub_le (V n) ((hermitianBridgeFamilyMeasure n).real {p | H n d p}) U
      have h' := abs_sub_le ((hermitianBridgeFamilyMeasure n).real {p | H n d p}) (μ.real {L | Q d L}) U
      rw [abs_sub_comm (μ.real {L | Q d L}) U] at h'
      linarith only [h,h']
    _ < ε := by linarith only [h₁, h₂, h₃, h₄, hd',
      le_abs_self (finiteRankGridError n t a d - airyRankGridError t a d)]

/-- The finite Hermitian bridge soft-edge top ranks converge weakly,
at any deterministic Airy time, to the ordered Airy ranks. -/
theorem tendsto_softEdgeTopRankLaw (A : ProbabilityMeasure Ensemble)
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) (t : ℝ) (k : ℕ) :
    Tendsto (fun n => softEdgeTopRankLaw n t k) atTop (𝓝 (airyTopRankLaw A t k)) := by
  apply SixVertexJams.tendsto_probabilityMeasure_of_jointCDF
  intro s
  simp only [softEdgeTopRankLaw, airyTopRankLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_softEdgeTopRankObservation _ _ _) measurableSet_Iic,
    Measure.map_apply (measurable_airyTopRankObservation _ _) measurableSet_Iic]
  exact tendsto_softEdgeTopRankCDF A hA t s

end

end AggarwalHuang
