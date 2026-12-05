module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Total variation after imposing additional constraints -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- For probability measures we use the supremum over measurable events,
equivalently half of Mathlib's total variation norm. -/
theorem etvDist_le_two_mul_of_event_comparison {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ≥0∞}
    (h₁ : ∀ s, MeasurableSet s → μ s ≤ ν s+ε)
    (h₂ : ∀ s, MeasurableSet s → ν s ≤ μ s+ε) :
    etvDist μ ν ≤ 2*ε := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.etvDist_eq,two_mul]
  apply add_le_add
  · exact tsub_le_iff_right.mpr (by simpa only [add_comm] using h₂ s hs.measurableSet)
  · exact tsub_le_iff_right.mpr (by simpa only [add_comm] using h₁ sᶜ hs.measurableSet.compl)

/-- Conditioning a probability law on an acceptance event changes any
measurable event probability by at most the rejection probability. -/
theorem measure_cond_event_comparison {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω} (mA : MeasurableSet A)
    (hA : μ A ≠ 0) (S : Set Ω) :
    μ S ≤ μ[S | A]+μ Aᶜ ∧ μ[S | A] ≤ μ S+μ Aᶜ := by
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure hA
  have hA₁ : μ A ≤ 1 := prob_le_one
  have hS₁ : μ[S | A] ≤ 1 := prob_le_one
  have hS₂ : μ[S | Aᶜ] ≤ 1 := by
    by_cases h : μ Aᶜ = 0
    · rw [cond_apply mA.compl,measure_inter_null_of_null_left _ h,mul_zero]
      exact zero_le
    · let : IsProbabilityMeasure μ[|Aᶜ] := cond_isProbabilityMeasure h
      exact prob_le_one
  have hTotal : μ[S | A]*μ A + μ[S | Aᶜ]*μ Aᶜ = μ S :=
    cond_add_cond_compl_eq mA μ
  constructor
  · rw [← hTotal]
    exact add_le_add (by simpa only [mul_one] using (show μ[S | A]*μ A ≤ μ[S | A]*1 by gcongr))
      (by simpa only [one_mul] using (show μ[S | Aᶜ]*μ Aᶜ ≤ 1*μ Aᶜ by gcongr))
  · calc
      _ = μ[S | A]*1 := (mul_one _).symm
      _ = μ[S | A]*μ A+μ[S | A]*μ Aᶜ := by
        rw [← mul_add,measure_add_measure_compl mA,measure_univ]
      _ ≤ μ S+μ Aᶜ := add_le_add
        (hTotal ▸ le_self_add)
        (by simpa only [one_mul] using (show μ[S | A]*μ Aᶜ ≤ 1*μ Aᶜ by gcongr))

/-- Exact total variation of nested conditioning (DV equation (64)).
The factor two is the normalization of Mathlib's `etvDist`. -/
theorem etvDist_cond_eq_two_mul_rejection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω} (mA : MeasurableSet A)
    (hA : μ A ≠ 0) :
    etvDist μ μ[|A] = 2*μ Aᶜ := by
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure hA
  have hHahn : IsHahnDecomposition μ μ[|A] A := by
    refine ⟨mA,Measure.le_iff.mpr (fun S mS ↦ ?_),Measure.le_iff.mpr (fun S mS ↦ ?_)⟩
    · rw [Measure.restrict_apply mS,Measure.restrict_apply mS,cond_apply mA,
        Set.inter_comm A (S ∩ A),Set.inter_assoc,Set.inter_self]
      have hInv : 1 ≤ (μ A)⁻¹ := by simpa only [inv_one] using ENNReal.inv_le_inv.mpr (prob_le_one (μ := μ) (s := A))
      calc
        _ = 1*μ (S ∩ A) := (one_mul _).symm
        _ ≤ _ := by gcongr
    · rw [Measure.restrict_apply mS,cond_apply mA,Set.inter_comm,Set.inter_assoc,
        Set.compl_inter_self,Set.inter_empty,measure_empty,mul_zero]
      exact zero_le
  rw [hHahn.etvDist_eq,cond_apply_self hA (measure_ne_top _ _),cond_apply mA,
    Set.inter_compl_self,measure_empty,mul_zero,tsub_zero,← prob_compl_eq_one_sub mA,two_mul]

/-- If one conditional law imposes additional constraints on another,
averaging over their common exterior law and observing a measurable
function costs at most the average rejection probability. -/
theorem etvDist_map_compProd_le_two_mul_rejection
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    {A : Set (X × Y)} (mA : MeasurableSet A)
    (hL : ∀ᵐ x ∂ν, K x (Prod.mk x ⁻¹' A) ≠ 0 ∧ L x = (K x)[|Prod.mk x ⁻¹' A])
    (f : X × Y → Z) (mf : Measurable f) :
    etvDist ((ν ⊗ₘ K).map f) ((ν ⊗ₘ L).map f) ≤ 2*(ν ⊗ₘ K) Aᶜ := by
  have : IsProbabilityMeasure ((ν ⊗ₘ K).map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((ν ⊗ₘ L).map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have h (S : Set Z) (mS : MeasurableSet S) :
      ((ν ⊗ₘ K).map f) S ≤ ((ν ⊗ₘ L).map f) S+(ν ⊗ₘ K) Aᶜ ∧
      ((ν ⊗ₘ L).map f) S ≤ ((ν ⊗ₘ K).map f) S+(ν ⊗ₘ K) Aᶜ := by
    let P := f ⁻¹' S
    have mP : MeasurableSet P := mf mS
    have mReject : Measurable (fun x ↦ K x (Prod.mk x ⁻¹' Aᶜ)) :=
      Kernel.measurable_kernel_prodMk_left mA.compl
    have hPoint : ∀ᵐ x ∂ν, K x (Prod.mk x ⁻¹' P) ≤ L x (Prod.mk x ⁻¹' P)+K x (Prod.mk x ⁻¹' Aᶜ) ∧
        L x (Prod.mk x ⁻¹' P) ≤ K x (Prod.mk x ⁻¹' P)+K x (Prod.mk x ⁻¹' Aᶜ) := by
      filter_upwards [hL] with x hx
      rw [hx.2]
      exact measure_cond_event_comparison (K x) (measurable_prodMk_left mA) hx.1 (Prod.mk x ⁻¹' P)
    rw [Measure.map_apply mf mS,Measure.map_apply mf mS,
      Measure.compProd_apply mP,Measure.compProd_apply mP,Measure.compProd_apply mA.compl]
    constructor
    · rw [← lintegral_add_right _ mReject]
      exact lintegral_mono_ae (hPoint.mono fun _ hx ↦ hx.1)
    · rw [← lintegral_add_right _ mReject]
      exact lintegral_mono_ae (hPoint.mono fun _ hx ↦ hx.2)
  exact etvDist_le_two_mul_of_event_comparison _ _ (fun s ms ↦ (h s ms).1) (fun s ms ↦ (h s ms).2)

/-- If two kernels have the same readout off an exceptional set of
exterior parameters, the discrepancy costs at most the mass of that set. -/
theorem etvDist_map_compProd_le_two_mul_exception
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure X) [IsProbabilityMeasure ν] (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    {E : Set X} (mE : MeasurableSet E) (f : Y → Z) (mf : Measurable f)
    (h : ∀ᵐ x ∂ν, x ∉ E → (K x).map f = (L x).map f) :
    etvDist ((ν ⊗ₘ K).map (f ∘ Prod.snd)) ((ν ⊗ₘ L).map (f ∘ Prod.snd)) ≤ 2*ν E := by
  have mg : Measurable (f ∘ (Prod.snd : X × Y → Y)) := mf.comp measurable_snd
  have : IsProbabilityMeasure ((ν ⊗ₘ K).map (f ∘ Prod.snd)) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((ν ⊗ₘ L).map (f ∘ Prod.snd)) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  let e : X → ℝ≥0∞ := E.indicator (fun _ ↦ 1)
  have me : Measurable e := measurable_const.indicator mE
  have he : ∫⁻ x, e x ∂ν = ν E := lintegral_indicator_one mE
  have hEvent (S : Set Z) (mS : MeasurableSet S) :
      ((ν ⊗ₘ K).map (f ∘ Prod.snd)) S ≤ ((ν ⊗ₘ L).map (f ∘ Prod.snd)) S+ν E ∧
      ((ν ⊗ₘ L).map (f ∘ Prod.snd)) S ≤ ((ν ⊗ₘ K).map (f ∘ Prod.snd)) S+ν E := by
    have hPoint : ∀ᵐ x ∂ν, K x (f ⁻¹' S) ≤ L x (f ⁻¹' S)+e x ∧
        L x (f ⁻¹' S) ≤ K x (f ⁻¹' S)+e x := by
      filter_upwards [h] with x hx
      by_cases hxe : x ∈ E
      · rw [show e x = 1 from indicator_of_mem hxe _]
        exact ⟨prob_le_one.trans le_add_self,prob_le_one.trans le_add_self⟩
      · have hEq := congrArg (fun μ : Measure Z ↦ μ S) (hx hxe)
        simp only [Measure.map_apply mf mS] at hEq
        rw [hEq]
        exact ⟨le_self_add,le_self_add⟩
    rw [Measure.map_apply mg mS,Measure.map_apply mg mS,Measure.compProd_apply (mg mS),
      Measure.compProd_apply (mg mS),← he,← lintegral_add_right _ me,
      ← lintegral_add_right _ me]
    exact ⟨lintegral_mono_ae (hPoint.mono fun _ hx ↦ hx.1),
      lintegral_mono_ae (hPoint.mono fun _ hx ↦ hx.2)⟩
  exact etvDist_le_two_mul_of_event_comparison _ _ (fun s ms ↦ (hEvent s ms).1)
    (fun s ms ↦ (hEvent s ms).2)

/-- Condition a reference kernel on a measurable event depending on
the parameter and output. At zero acceptance mass use the reference
kernel, as for the hard Brownian bridge kernel. -/
@[expose] def conditionKernelOnEvent {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (A : Set (X × Y)) (mA : MeasurableSet A) :
    Kernel X Y where
  toFun x := if K x (Prod.mk x ⁻¹' A) = 0 then K x else (K x)[|Prod.mk x ⁻¹' A]
  measurable' := by
    apply Measure.measurable_measure.mpr
    intro S mS
    have hm : Measurable (fun x ↦ K x (Prod.mk x ⁻¹' A)) := Kernel.measurable_kernel_prodMk_left mA
    have hms : Measurable (fun x ↦ K x (Prod.mk x ⁻¹' (A ∩ Prod.snd ⁻¹' S))) :=
      Kernel.measurable_kernel_prodMk_left (mA.inter (measurable_snd mS))
    have he (x : X) :
        (if K x (Prod.mk x ⁻¹' A) = 0 then K x else (K x)[|Prod.mk x ⁻¹' A]) S =
          if K x (Prod.mk x ⁻¹' A) = 0 then K x S
            else (K x (Prod.mk x ⁻¹' A))⁻¹*K x (Prod.mk x ⁻¹' (A ∩ Prod.snd ⁻¹' S)) := by
      split_ifs
      · rfl
      · rw [cond_apply (measurable_prodMk_left mA),preimage_inter,preimage_preimage]
        rfl
    simp_rw [he]
    exact Measurable.ite (hm (measurableSet_singleton _)) (Kernel.measurable_coe K mS) (hm.inv.mul hms)

theorem conditionKernelOnEvent_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] {A : Set (X × Y)} (mA : MeasurableSet A) (x : X)
    (h : K x (Prod.mk x ⁻¹' A) ≠ 0) :
    conditionKernelOnEvent K A mA x = (K x)[|Prod.mk x ⁻¹' A] := ite_eq_right h

instance {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] {A : Set (X × Y)} (mA : MeasurableSet A) :
    IsMarkovKernel (conditionKernelOnEvent K A mA) := by
  constructor
  intro x
  change IsProbabilityMeasure (if K x (Prod.mk x ⁻¹' A) = 0 then K x else (K x)[|Prod.mk x ⁻¹' A])
  split
  · infer_instance
  · rename_i h
    exact cond_isProbabilityMeasure h

/-- Imposing two acceptance events on a kernel is the same as imposing
their intersection, at parameters with positive joint acceptance. -/
theorem conditionKernelOnEvent_apply_inter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] {A B : Set (X × Y)} (mA : MeasurableSet A)
    (mB : MeasurableSet B) (x : X) (h : K x (Prod.mk x ⁻¹' (A ∩ B)) ≠ 0) :
    conditionKernelOnEvent K (A ∩ B) (mA.inter mB) x =
      (conditionKernelOnEvent K A mA x)[|Prod.mk x ⁻¹' B] := by
  have ha : K x (Prod.mk x ⁻¹' A) ≠ 0 :=
    (measure_pos_of_superset (preimage_mono inter_subset_left) h).ne'
  rw [conditionKernelOnEvent_apply K (mA.inter mB) x h,conditionKernelOnEvent_apply K mA x ha,
    cond_cond_eq_cond_inter (measurable_prodMk_left mA) (measurable_prodMk_left mB),preimage_inter]

/-- After restricting a measure-kernel product to a measurable event,
conditioning on the first coordinate gives the accepted section of the kernel. -/
theorem compProd_restrict_eq_fst_compProd_condition {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X) [IsFiniteMeasure ν]
    (K : Kernel X Y) [IsMarkovKernel K] {A : Set (X × Y)} (mA : MeasurableSet A) :
    (ν ⊗ₘ K).restrict A = ((ν ⊗ₘ K).restrict A).fst ⊗ₘ conditionKernelOnEvent K A mA := by
  let w (x : X) := K x (Prod.mk x ⁻¹' A)
  have mw : Measurable w := Kernel.measurable_kernel_prodMk_left mA
  have hBound : ν.withDensity w ≤ ν := by
    simpa using (withDensity_mono (μ := ν) (g := fun _ ↦ 1)
      (Eventually.of_forall fun _ ↦ prob_le_one) : ν.withDensity w ≤ ν.withDensity (fun _ ↦ 1))
  have : IsFiniteMeasure (ν.withDensity w) := ⟨(hBound univ).trans_lt (measure_lt_top ν univ)⟩
  have hFull : (ν ⊗ₘ K).restrict A = ν.withDensity w ⊗ₘ conditionKernelOnEvent K A mA := by
    ext S mS
    rw [Measure.restrict_apply mS,Measure.compProd_apply (mS.inter mA),Measure.compProd_apply mS,
      lintegral_withDensity_eq_lintegral_mul _ mw (Kernel.measurable_kernel_prodMk_left mS)]
    apply lintegral_congr fun x ↦ ?_
    let Aₓ := Prod.mk x ⁻¹' A
    let Sₓ := Prod.mk x ⁻¹' S
    change K x (Sₓ ∩ Aₓ) = w x * conditionKernelOnEvent K A mA x Sₓ
    by_cases hx : w x = 0
    · rw [hx,zero_mul]
      exact measure_mono_null inter_subset_right hx
    · rw [conditionKernelOnEvent_apply K mA x hx,cond_apply (measurable_prodMk_left mA),
        ← mul_assoc,ENNReal.mul_inv_cancel hx (measure_ne_top _ _),one_mul,inter_comm Sₓ Aₓ]
  have hFst := congrArg Measure.fst hFull
  rw [Measure.fst_compProd] at hFst
  simpa only [hFst] using hFull

/-- Normalizing the accepted joint law preserves its conditional sections. -/
theorem compProd_cond_eq_fst_compProd_condition {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X) [IsFiniteMeasure ν]
    (K : Kernel X Y) [IsMarkovKernel K] {A : Set (X × Y)} (mA : MeasurableSet A) :
    (ν ⊗ₘ K)[|A] = ((ν ⊗ₘ K)[|A]).fst ⊗ₘ conditionKernelOnEvent K A mA := by
  change ((ν ⊗ₘ K) A)⁻¹ • (ν ⊗ₘ K).restrict A =
    (((ν ⊗ₘ K) A)⁻¹ • (ν ⊗ₘ K).restrict A).fst ⊗ₘ conditionKernelOnEvent K A mA
  rw [Measure.fst,Measure.map_smul _ measurable_fst.aemeasurable,← Measure.fst,Measure.compProd_smul_left]
  exact congrArg (((ν ⊗ₘ K) A)⁻¹ • ·) (compProd_restrict_eq_fst_compProd_condition ν K mA)

/-- After conditioning independent coordinates on separate constraints,
the marginal of the first coordinate depends only on its own constraint.
The formulation allows a measurable change to coordinates before splitting. -/
theorem map_cond_prod_readout {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Ω} {μX : Measure X} {μY : Measure Y}
    [IsProbabilityMeasure μY] (e : Ω → X × Y) (me : Measurable e)
    (he : μ.map e = μX.prod μY) {A : Set X} {B : Set Y}
    (mA : MeasurableSet A) (mB : MeasurableSet B) (hB : μY B ≠ 0)
    (f : X → Z) (mf : Measurable f) :
    (μ[|e ⁻¹' (A ×ˢ B)]).map (f ∘ Prod.fst ∘ e) = (μX[|A]).map f := by
  ext S mS
  rw [Measure.map_apply (mf.comp (measurable_fst.comp me)) mS,Measure.map_apply mf mS,
    cond_apply (me (mA.prod mB)),cond_apply mA]
  have hRect (U : Set X) (mU : MeasurableSet U) :
      μ (e ⁻¹' (U ×ˢ B)) = μX U*μY B := by
    rw [← Measure.map_apply me (mU.prod mB),he,Measure.prod_prod]
  have hSet : e ⁻¹' (A ×ˢ B) ∩ (f ∘ Prod.fst ∘ e) ⁻¹' S =
      e ⁻¹' ((A ∩ f ⁻¹' S) ×ˢ B) := by
    ext p
    change (((e p).1 ∈ A ∧ (e p).2 ∈ B) ∧ f (e p).1 ∈ S) ↔
      (((e p).1 ∈ A ∧ f (e p).1 ∈ S) ∧ (e p).2 ∈ B)
    tauto
  rw [hSet,hRect A mA,hRect (A ∩ f ⁻¹' S) (mA.inter (mf mS)),
    ENNReal.mul_inv (Or.inr (measure_ne_top μY B)) (Or.inr hB)]
  calc
    _ = ((μY B)⁻¹*μY B)*((μX A)⁻¹*μX (A ∩ f ⁻¹' S)) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hB (measure_ne_top _ _),one_mul]

end HalfSpaceKPZ
