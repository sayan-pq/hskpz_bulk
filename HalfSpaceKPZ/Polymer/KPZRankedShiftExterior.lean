module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterPathMixing
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Shift-invariant ranked events belong to every window exterior -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)
private abbrev Coordinates := ℕ × ℝ → ℝ

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

/-- Spatial translation in parabolic coordinates. -/
@[expose] def kpzRankedParabolicShift (a : ℝ) (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ f i (x+a)+(x+a)^2-x^2,by fun_prop⟩

theorem measurable_kpzRankedParabolicShift (a : ℝ) : Measurable (kpzRankedParabolicShift a) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (((ContinuousMap.measurable_eval (x+a)).comp
    (measurable_pi_apply (X := fun _ : ℕ ↦ C(ℝ,ℝ)) i)).add_const ((x+a)^2)).sub_const (x^2)

theorem kpzRankedParabolicShift_comp (a b : ℝ) :
    kpzRankedParabolicShift a ∘ kpzRankedParabolicShift b = kpzRankedParabolicShift (a+b) := by
  funext f i
  ext x
  change f i ((x+a)+b)+((x+a)+b)^2-(x+a)^2+(x+a)^2-x^2 =
    f i (x+(a+b))+(x+(a+b))^2-x^2
  rw [sub_add_cancel,add_assoc]

private theorem kpzRankedParabolicShift_iterate (a : ℝ) (n : ℕ) :
    (kpzRankedParabolicShift a)^[n] = kpzRankedParabolicShift ((n:ℝ)*a) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero,Nat.cast_zero,zero_mul]
    funext f i
    ext x
    change f i x = f i (x+0)+(x+0)^2-x^2
    simp
  | succ n ih =>
    rw [Function.iterate_succ,ih,kpzRankedParabolicShift_comp,Nat.cast_succ,add_mul,one_mul]

/-- Restored stationarity is equivalent to invariance of the parabolic
law under the conjugated translation. -/
theorem measurePreserving_kpzRankedParabolicShift_of_restoredStationary
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {a : ℝ}
    (h : μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0)) :
    MeasurePreserving (kpzRankedParabolicShift a) μ.toMeasure μ.toMeasure := by
  let U (f : Paths) (i : ℕ) : C(ℝ,ℝ) := ⟨fun x ↦ f i x-x^2,by fun_prop⟩
  have mU : Measurable U := Measurable.of_eval fun i ↦
    ContinuousMap.measurable_iff_eval.mpr fun x ↦
      ((ContinuousMap.measurable_eval x).comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ C(ℝ,ℝ)) i)).sub_const (x^2)
  have hEq (b : ℝ) : U ∘ kpzRestoredRankedPathShift b = kpzRankedParabolicShift b := rfl
  have h₀ : U ∘ kpzRestoredRankedPathShift 0 = id := by
    funext f i
    ext x
    change f i (x+0)+(x+0)^2-x^2 = f i x
    simp
  have hM := congrArg (fun ν : ProbabilityMeasure Paths ↦ ν.toMeasure.map U) h
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map mU (continuous_kpzRestoredRankedPathShift a).measurable,
    Measure.map_map mU (continuous_kpzRestoredRankedPathShift 0).measurable,hEq a,h₀,Measure.map_id] at hM
  exact ⟨measurable_kpzRankedParabolicShift a,hM⟩

private theorem exists_rankedPath_eq_coordinate_preimage {S : Set Paths} (mS : MeasurableSet S) :
    ∃ B : Set Coordinates, MeasurableSet B ∧ S = airyRankedPathEvaluation ⁻¹' B := by
  have h : MeasurableSpace.comap airyRankedPathEvaluation inferInstance =
      (inferInstance : MeasurableSpace Paths) := by
    refine le_antisymm measurable_airyRankedPathEvaluation.comap_le ?_
    change MeasurableSpace.pi ≤ MeasurableSpace.comap airyRankedPathEvaluation inferInstance
    rw [MeasurableSpace.pi]
    apply iSup_le
    intro i
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
    apply iSup_le
    intro x
    rw [MeasurableSpace.comap_comp]
    have hEval : @Measurable _ _ (MeasurableSpace.comap airyRankedPathEvaluation inferInstance) _
        airyRankedPathEvaluation := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply (i,x)).comp hEval).comap_le
  obtain ⟨B,mB,hB⟩ := (MeasurableSpace.measurableSet_comap (f := airyRankedPathEvaluation)).mp
    (show MeasurableSet[MeasurableSpace.comap airyRankedPathEvaluation inferInstance] S by rwa [h])
  exact ⟨B,mB,hB.symm⟩

private theorem exists_rankedPath_approx_by_finiteEvaluations (μ : ProbabilityMeasure Paths)
    {S : Set Paths} (mS : MeasurableSet S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (I : Finset (ℕ × ℝ)) (B : Set (I → ℝ)), MeasurableSet B ∧
      μ.toMeasure (((fun f : Paths ↦ fun i : I ↦ f i.val.1 i.val.2) ⁻¹' B) ∆ S) < ε := by
  let C := measurableCylinders (fun _ : ℕ × ℝ ↦ ℝ)
  let ν := μ.toMeasure.map airyRankedPathEvaluation
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    measurable_airyRankedPathEvaluation.aemeasurable).2 inferInstance
  have hC : IsSetRing C := by
    refine ⟨empty_mem_measurableCylinders _,?_,?_⟩
    · intro s t hs ht
      exact union_mem_measurableCylinders hs ht
    · intro s t hs ht
      exact sdiff_mem_measurableCylinders hs ht
  have hCover : ∃ D : Set (Set Coordinates), D.Countable ∧ D ⊆ C ∧ ν (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr (univ_mem_measurableCylinders _),?_⟩
    simp
  obtain ⟨A,mA,hS⟩ := exists_rankedPath_eq_coordinate_preimage mS
  obtain ⟨V,hV,hMass⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν) hC hCover
    (generateFrom_measurableCylinders (α := fun _ : ℕ × ℝ ↦ ℝ)).symm mA hε
  obtain ⟨I,B,mB,rfl⟩ := (mem_measurableCylinders _).mp hV
  refine ⟨I,B,mB,?_⟩
  change ν (cylinder I B ∆ A) < ε at hMass
  rw [Measure.map_apply measurable_airyRankedPathEvaluation ((mB.cylinder I).symmDiff mA),
    preimage_symmDiff,← hS] at hMass
  exact hMass

@[expose] def kpzExteriorEval (m : ℕ) (a : ℝ) (T : ℝ≥0) (k : ℕ)
    (x : OYSpatialOutsideTime a T) (e : OYSpatialTopBlockExterior m a T) : ℝ :=
  if hk : k ≤ m then e.2 ⟨k,Nat.lt_succ_iff.mpr hk⟩ x else (e.1 (k-(m+1))).1 x

theorem measurable_kpzExteriorEval (m : ℕ) (a : ℝ) (T : ℝ≥0) (k : ℕ)
    (x : OYSpatialOutsideTime a T) : Measurable (kpzExteriorEval m a T k x) := by
  unfold kpzExteriorEval
  split
  · exact (ContinuousMap.measurable_eval x).comp ((measurable_pi_apply _).comp measurable_snd)
  · exact (ContinuousMap.measurable_eval x).comp
      (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst))

theorem kpzExteriorEval_exterior (m : ℕ) (a : ℝ) (T : ℝ≥0) (k : ℕ)
    (x : OYSpatialOutsideTime a T) (f : ℕ → C(ℝ,ℝ)) :
    kpzExteriorEval m a T k x (oySpatialTopBlockExterior m a T f) = f k x.val := by
  unfold kpzExteriorEval
  split
  · rfl
  · rename_i hk
    change f (m+1+(k-(m+1))) x.val = f k x.val
    congr 2
    omega

private theorem eventually_shift_time_outside {b : ℝ} (hb : b ≠ 0) (a : ℝ) (T : ℝ≥0) (t : ℝ) :
    ∀ᶠ j : ℕ in atTop, t+(j:ℝ)*b ∈ Iic a ∪ Ici (a+(T:ℝ)) := by
  rcases lt_or_gt_of_ne hb with hb' | hb'
  · have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg hb'
    filter_upwards [h.eventually_le_atBot (a-t)] with j hj
    exact Or.inl (by change t+(j:ℝ)*b ≤ a; linarith only [hj])
  · have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hb'
    filter_upwards [h.eventually_ge_atTop (a+(T:ℝ)-t)] with j hj
    exact Or.inr (by change a+(T:ℝ) ≤ t+(j:ℝ)*b; linarith only [hj])

/-- Up to null sets, an event invariant under a nonzero translation is
determined by the full exterior of every bounded resampling window. -/
theorem exists_exterior_preimage_ae_eq_of_kpzRankedParabolicShift_invariant
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {b : ℝ} (hb : b ≠ 0)
    (hPres : MeasurePreserving (kpzRankedParabolicShift b) μ.toMeasure μ.toMeasure)
    {S : Set (ℕ → C(ℝ,ℝ))} (mS : MeasurableSet S) (hInv : kpzRankedParabolicShift b ⁻¹' S = S)
    (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    ∃ U : Set (OYSpatialTopBlockExterior m a T), MeasurableSet U ∧
      oySpatialTopBlockExterior m a T ⁻¹' U =ᵐ[μ.toMeasure] S := by
  let E := oySpatialTopBlockExterior m a T
  let P := kpzRankedParabolicShift b
  have hInv' (j : ℕ) : P^[j] ⁻¹' S = S := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ,preimage_comp,ih,hInv]
  have hApprox (n : ℕ) : ∃ U : Set (OYSpatialTopBlockExterior m a T),
      MeasurableSet U ∧ μ.toMeasure ((E ⁻¹' U) ∆ S) < (1/2:ℝ≥0∞)^n := by
    obtain ⟨I,B,mB,hMass⟩ := exists_rankedPath_approx_by_finiteEvaluations μ mS
      (pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num : (1/2:ℝ≥0∞) ≠ 0)))
    let F (f : Paths) (i : I) := f i.val.1 i.val.2
    have mF : Measurable F := Measurable.of_eval fun i ↦
      (ContinuousMap.measurable_eval i.val.2).comp (measurable_pi_apply i.val.1)
    have hOut : ∀ᶠ j : ℕ in atTop, ∀ i : I, i.val.2+(j:ℝ)*b ∈ OYSpatialOutsideTime a T :=
      eventually_all.mpr (fun i ↦ eventually_shift_time_outside hb a T i.val.2)
    obtain ⟨j,hj⟩ := hOut.exists
    let Q (e : OYSpatialTopBlockExterior m a T) (i : I) :=
      kpzExteriorEval m a T i.val.1 ⟨i.val.2+(j:ℝ)*b,hj i⟩ e+
        (i.val.2+(j:ℝ)*b)^2-i.val.2^2
    have mQ : Measurable Q := Measurable.of_eval fun i ↦
      ((measurable_kpzExteriorEval m a T i.val.1 _).add_const _).sub_const _
    have hQ : Q ∘ E = F ∘ P^[j] := by
      funext f i
      rw [show P^[j] = kpzRankedParabolicShift ((j:ℝ)*b) from kpzRankedParabolicShift_iterate b j]
      change kpzExteriorEval m a T i.val.1 _ (E f)+_ - _ = _
      rw [kpzExteriorEval_exterior]
      rfl
    refine ⟨Q ⁻¹' B,mQ mB,?_⟩
    rw [← preimage_comp,hQ,preimage_comp,← hInv' j,← preimage_symmDiff,
      (hPres.iterate j).measure_preimage ((mF mB).symmDiff mS).nullMeasurableSet]
    exact hMass
  choose U mU hU using hApprox
  let V := ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), U n
  have mV : MeasurableSet V := MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ mU n
  have hSum : (∑' n, μ.toMeasure ((E ⁻¹' U n) ∆ S)) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric]; norm_num) (tsum_le_tsum fun n ↦ (hU n).le)
  refine ⟨V,mV,?_⟩
  filter_upwards [ae_eventually_notMem hSum] with f hf
  change E f ∈ V ↔ f ∈ S
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  have hI (n : ℕ) (hn : N ≤ n) : E f ∈ U n ↔ f ∈ S := by
    have h := hN n hn
    change f ∉ ((E ⁻¹' U n) ∆ S) at h
    by_cases hp : E f ∈ U n <;> by_cases hs : f ∈ S <;>
      simp_all [symmDiff_def,mem_preimage]
  constructor
  · intro h
    simp only [V,mem_iUnion,mem_iInter] at h
    obtain ⟨M,hM⟩ := h
    exact (hI (max N M) (le_max_left ..)).mp (hM _ (le_max_right ..))
  · intro h
    simp only [V,mem_iUnion,mem_iInter]
    exact ⟨N,fun n hn ↦ (hI n hn).mpr h⟩

end HalfSpaceKPZ.Polymer
