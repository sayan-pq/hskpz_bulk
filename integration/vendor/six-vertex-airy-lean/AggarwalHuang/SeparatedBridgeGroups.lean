import AggarwalHuang.BridgeUnitTransforms
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Decoupling groups of free Brownian bridges at large separation

Two independent groups conditioned on ordering separately remain
ordered after a sufficiently large relative translation. The
unnormalized ordered-bridge integrals then converge to the product of
the two ordered restrictions.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal BigOperators

noncomputable section

/-- The strict ordering event for free bridge paths. -/
abbrev freeBridgeOrdered (n : ℕ) : Set (BridgeFamily n) :=
  unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)

theorem mem_freeBridgeOrdered {n : ℕ} {p : BridgeFamily n} :
    p ∈ freeBridgeOrdered n ↔ ∀ t (i j : Fin n), i < j → p j t < p i t := by
  simp only [freeBridgeOrdered,unitBridgeAvoidanceEvent,mem_setOf_eq]
  simp

theorem measurableSet_freeBridgeOrdered (n : ℕ) : MeasurableSet (freeBridgeOrdered n) :=
  measurableSet_unitBridgeAvoidanceEvent continuous_const continuous_const

/-- Joining an upper group and a lower group with their original index order. -/
def appendBridgeFamilies {n m : ℕ} (p : BridgeFamily n × BridgeFamily m) : BridgeFamily (n+m) :=
  Fin.addCases p.1 p.2

theorem continuous_appendBridgeFamilies (n m : ℕ) :
    Continuous (appendBridgeFamilies (n := n) (m := m)) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i => simpa [appendBridgeFamilies, Function.comp_def] using! (continuous_apply i).comp continuous_fst
  | right j => simpa [appendBridgeFamilies, Function.comp_def] using! (continuous_apply j).comp continuous_snd

theorem independentUnitBridges_append_map {n m : ℕ} (a b : Fin n → ℝ) (c d : Fin m → ℝ) :
    ((independentUnitBridges a b).prod (independentUnitBridges c d)).map appendBridgeFamilies =
      independentUnitBridges (Fin.addCases a c) (Fin.addCases b d) := by
  let e := finSumFinEquiv (m := n) (n := m)
  let μ (i : Fin (n+m)) := brownianUnitBridgeFromTo (Fin.addCases (m := n) (n := m) a c i)
    (Fin.addCases (m := n) (n := m) b d i)
  have hReindex := measurePreserving_piCongrLeft μ e
  have hSplit := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin n ⊕ Fin m => UnitPath)
    (fun i : Fin n ⊕ Fin m => μ (e i))
  have hBack := hReindex.comp hSplit.symm
  have h₁ : (fun i : Fin n => μ (e (Sum.inl i))) = fun i => brownianUnitBridgeFromTo (a i) (b i) := by
    funext i
    simp [e,μ]
  have h₂ : (fun i : Fin m => μ (e (Sum.inr i))) = fun i => brownianUnitBridgeFromTo (c i) (d i) := by
    funext i
    simp [e,μ]
  have hh := hBack.map_eq
  change Measure.map _ ((Measure.pi (fun i : Fin n => μ (e (Sum.inl i)))).prod
    (Measure.pi (fun i : Fin m => μ (e (Sum.inr i))))) = Measure.pi μ at hh
  rw [h₁,h₂] at hh
  unfold independentUnitBridges
  convert hh using 2
  funext p i
  induction i using Fin.addCases with
  | left i =>
    simpa [e,appendBridgeFamilies, Function.comp_def] using!
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => UnitPath) e
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitPath)).symm p) (Sum.inl i)).symm
  | right j =>
    simpa [e,appendBridgeFamilies, Function.comp_def] using!
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => UnitPath) e
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitPath)).symm p) (Sum.inr j)).symm

/-- Translating all paths in a group by the same height. -/
def translateBridgeGroup {n : ℕ} (d : ℝ) (p : BridgeFamily n) :=
  unitBlockChordShift (unitChord d d) p

theorem translateBridgeGroup_apply {n : ℕ} (d : ℝ) (p : BridgeFamily n) (i : Fin n) (t : UnitTime) :
    translateBridgeGroup d p i t = p i t+d := by
  unfold translateBridgeGroup unitBlockChordShift
  rw [ContinuousMap.add_apply,unitChord_apply]
  ring

theorem continuous_translateBridgeGroup {n : ℕ} (d : ℝ) :
    Continuous (translateBridgeGroup (n := n) d) :=
  continuous_unitBlockChordShift _

theorem independentUnitBridges_translate_group {n : ℕ} (a b : Fin n → ℝ) (d : ℝ) :
    (independentUnitBridges a b).map (translateBridgeGroup d) =
      independentUnitBridges (fun i => a i+d) (fun i => b i+d) :=
  independentUnitBridges_map_chordShift _ _ _ _

private theorem mem_freeBridgeOrdered_append {n m : ℕ} {p : BridgeFamily n} {q : BridgeFamily m} :
    appendBridgeFamilies (p,q) ∈ freeBridgeOrdered (n+m) ↔
      p ∈ freeBridgeOrdered n ∧ q ∈ freeBridgeOrdered m ∧
      ∀ t (i : Fin n) (j : Fin m), q j t < p i t := by
  simp only [mem_freeBridgeOrdered]
  constructor
  · intro h
    refine ⟨fun t i j hij => ?_,fun t i j hij => ?_,fun t i j => ?_⟩
    · have hv := h t (Fin.castAdd m i) (Fin.castAdd m j)
        (show Fin.castAdd m i < Fin.castAdd m j from hij)
      simpa [appendBridgeFamilies] using hv
    · have hv := h t (Fin.natAdd n i) (Fin.natAdd n j)
        (show Fin.natAdd n i < Fin.natAdd n j from Nat.add_lt_add_left hij n)
      simpa [appendBridgeFamilies] using hv
    · have hv := h t (Fin.castAdd m i) (Fin.natAdd n j)
        (show Fin.castAdd m i < Fin.natAdd n j from i.isLt.trans_le (Nat.le_add_right n j.val))
      simpa [appendBridgeFamilies] using hv
  · rintro ⟨hP,hQ,hCross⟩ t i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simpa [appendBridgeFamilies] using hP t i j (show i < j from hij)
      | right j => simpa [appendBridgeFamilies] using hCross t i j
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have h : n+i.val < j.val := hij
        omega
      | right j =>
        have h : n+i.val < n+j.val := hij
        simpa [appendBridgeFamilies] using hQ t i j (Nat.lt_of_add_lt_add_left h)

/-- Separate the two groups by a relative translation of size `R`. -/
def separatedBridgeGroupsEvent (n m : ℕ) (R : ℝ) : Set (BridgeFamily n × BridgeFamily m) :=
  (fun p => appendBridgeFamilies (translateBridgeGroup R p.1,p.2)) ⁻¹' freeBridgeOrdered (n+m)

theorem mem_separatedBridgeGroupsEvent {n m : ℕ} {R : ℝ} {p : BridgeFamily n × BridgeFamily m} :
    p ∈ separatedBridgeGroupsEvent n m R ↔
      p.1 ∈ freeBridgeOrdered n ∧ p.2 ∈ freeBridgeOrdered m ∧
      ∀ t (i : Fin n) (j : Fin m), p.2 j t < p.1 i t + R := by
  change appendBridgeFamilies (translateBridgeGroup R p.1,p.2) ∈ freeBridgeOrdered (n+m) ↔ _
  rw [mem_freeBridgeOrdered_append]
  simp only [mem_freeBridgeOrdered,translateBridgeGroup_apply,add_lt_add_iff_right]

theorem measurableSet_separatedBridgeGroupsEvent (n m : ℕ) (R : ℝ) :
    MeasurableSet (separatedBridgeGroupsEvent n m R) :=
  (measurableSet_freeBridgeOrdered _).preimage
    ((continuous_appendBridgeFamilies n m).comp
      (((continuous_translateBridgeGroup R).comp continuous_fst).prodMk continuous_snd)).measurable

theorem separatedBridgeGroupsEvent_mono (n m : ℕ) : Monotone (separatedBridgeGroupsEvent n m) :=
  fun _ _ h _ hp =>
    let hv := mem_separatedBridgeGroupsEvent.mp hp
    mem_separatedBridgeGroupsEvent.mpr ⟨hv.1,hv.2.1,fun t i j =>
      (hv.2.2 t i j).trans_le (add_le_add_right h _)⟩

theorem iUnion_separatedBridgeGroupsEvent (n m : ℕ) :
    (⋃ R : ℕ, separatedBridgeGroupsEvent n m (R:ℝ)) =
      freeBridgeOrdered n ×ˢ freeBridgeOrdered m := by
  ext p
  constructor
  · intro hp
    obtain ⟨R,hR⟩ := mem_iUnion.mp hp
    exact ⟨(mem_separatedBridgeGroupsEvent.mp hR).1,(mem_separatedBridgeGroupsEvent.mp hR).2.1⟩
  · intro hp
    obtain ⟨R,hR⟩ := exists_nat_gt
      ((∑ i : Fin n, ‖p.1 i‖)+(∑ j : Fin m, ‖p.2 j‖))
    refine mem_iUnion.mpr ⟨R,mem_separatedBridgeGroupsEvent.mpr ⟨hp.1,hp.2,?_⟩⟩
    intro t i j
    have hI := Finset.single_le_sum (f := fun i : Fin n => ‖p.1 i‖)
      (fun z _ => norm_nonneg _) (Finset.mem_univ i)
    have hJ := Finset.single_le_sum (f := fun j : Fin m => ‖p.2 j‖)
      (fun z _ => norm_nonneg _) (Finset.mem_univ j)
    have hP := (abs_le.mp (ContinuousMap.norm_coe_le_norm (p.1 i) t)).1
    have hQ := (abs_le.mp (ContinuousMap.norm_coe_le_norm (p.2 j) t)).2
    linarith only [hI,hJ,hP,hQ,hR]

/-- The integrals keep only the two separate ordering events in the
limit of infinite separation. -/
theorem tendsto_integral_separatedBridgeGroups
    {n m : ℕ} {μ : Measure (BridgeFamily n × BridgeFamily m)}
    {F : BridgeFamily n × BridgeFamily m → ℝ} (hF : Integrable F μ) :
    Tendsto (fun R : ℕ => ∫ p in separatedBridgeGroupsEvent n m (R:ℝ), F p ∂μ)
      atTop (𝓝 (∫ p in freeBridgeOrdered n ×ˢ freeBridgeOrdered m, F p ∂μ)) := by
  rw [← iUnion_separatedBridgeGroupsEvent]
  exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_separatedBridgeGroupsEvent _ _ _)
    (fun _ _ h => separatedBridgeGroupsEvent_mono _ _ (by exact_mod_cast h)) hF.integrableOn

/-- An upper group translated by `d₁` and a lower group translated by `d₂`. -/
def appendShiftedBridgeFamilies {n m : ℕ} (d₁ d₂ : ℝ)
    (p : BridgeFamily n × BridgeFamily m) : BridgeFamily (n+m) :=
  appendBridgeFamilies (translateBridgeGroup d₁ p.1,translateBridgeGroup d₂ p.2)

theorem continuous_appendShiftedBridgeFamilies (n m : ℕ) (d₁ d₂ : ℝ) :
    Continuous (appendShiftedBridgeFamilies (n := n) (m := m) d₁ d₂) :=
  (continuous_appendBridgeFamilies n m).comp
    (((continuous_translateBridgeGroup d₁).comp continuous_fst).prodMk
      ((continuous_translateBridgeGroup d₂).comp continuous_snd))

theorem independentUnitBridges_appendShifted_map {n m : ℕ}
    (a b : Fin n → ℝ) (c d : Fin m → ℝ) (d₁ d₂ : ℝ) :
    ((independentUnitBridges a b).prod (independentUnitBridges c d)).map
        (appendShiftedBridgeFamilies d₁ d₂) =
      independentUnitBridges
        (Fin.addCases (fun i => a i+d₁) (fun i => c i+d₂))
        (Fin.addCases (fun i => b i+d₁) (fun i => d i+d₂)) := by
  have h₁ : Measurable (translateBridgeGroup (n := n) d₁) :=
    (continuous_translateBridgeGroup _).measurable
  have h₂ : Measurable (translateBridgeGroup (n := m) d₂) :=
    (continuous_translateBridgeGroup _).measurable
  unfold appendShiftedBridgeFamilies
  change Measure.map (appendBridgeFamilies ∘ Prod.map (translateBridgeGroup d₁) (translateBridgeGroup d₂))
    ((independentUnitBridges a b).prod (independentUnitBridges c d)) = _
  rw [← Measure.map_map (continuous_appendBridgeFamilies n m).measurable (h₁.prodMap h₂),
    ← Measure.map_prod_map _ _ h₁ h₂,independentUnitBridges_translate_group,
    independentUnitBridges_translate_group,independentUnitBridges_append_map]

theorem appendShiftedBridgeFamilies_preimage_freeBridgeOrdered (n m : ℕ) (d₁ d₂ : ℝ) :
    appendShiftedBridgeFamilies (n := n) (m := m) d₁ d₂ ⁻¹' freeBridgeOrdered (n+m) =
      separatedBridgeGroupsEvent n m (d₁-d₂) := by
  ext p
  change appendBridgeFamilies (translateBridgeGroup d₁ p.1,translateBridgeGroup d₂ p.2) ∈
    freeBridgeOrdered (n+m) ↔ _
  rw [mem_freeBridgeOrdered_append,mem_separatedBridgeGroupsEvent]
  simp only [mem_freeBridgeOrdered,translateBridgeGroup_apply,add_lt_add_iff_right]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => by
      constructor <;> intro hh <;> linarith only [hh]

/-- Keep the upper group's paths while the lower group moves to negative infinity. -/
theorem tendsto_freeBridgeOrdered_append_prefix
    {n m : ℕ} (a b : Fin n → ℝ) (c d : Fin m → ℝ)
    (F : BridgeFamily n → ℝ) (hF : Measurable F) (hFI : ∀ p, F p ∈ Icc 0 1) :
    Tendsto (fun R : ℕ =>
      ∫ p in freeBridgeOrdered (n+m), F (fun i => p (Fin.castAdd m i)) ∂
        independentUnitBridges
          (Fin.addCases a (fun i => c i-(R:ℝ)))
          (Fin.addCases b (fun i => d i-(R:ℝ)))) atTop
      (𝓝 ((∫ p in freeBridgeOrdered n, F p ∂independentUnitBridges a b) *
        (∫ _ in freeBridgeOrdered m, (1:ℝ) ∂independentUnitBridges c d))) := by
  let μ := independentUnitBridges a b
  let ν := independentUnitBridges c d
  let Φ (p : BridgeFamily n × BridgeFamily m) := F p.1
  have hΦ : Integrable Φ (μ.prod ν) :=
    (integrable_const (1:ℝ)).mono' (hF.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by simpa [Φ,Real.norm_of_nonneg (hFI p.1).1] using (hFI p.1).2)
  have hT := tendsto_integral_separatedBridgeGroups hΦ
  have hLim : (∫ p in freeBridgeOrdered n ×ˢ freeBridgeOrdered m, Φ p ∂μ.prod ν) =
      (∫ p in freeBridgeOrdered n, F p ∂μ)*(∫ _ in freeBridgeOrdered m, (1:ℝ) ∂ν) := by
    simpa only [Φ,mul_one] using
      (setIntegral_prod_mul (μ := μ) (ν := ν) F (fun _ => (1:ℝ)) (freeBridgeOrdered n) (freeBridgeOrdered m))
  rw [hLim] at hT
  convert hT using 1
  funext R
  have hMp := independentUnitBridges_appendShifted_map a b c d 0 (-(R:ℝ))
  simp only [add_zero,← sub_eq_add_neg] at hMp
  rw [← hMp]
  have hObs : Measurable (fun p : BridgeFamily (n+m) => F (fun i : Fin n => p (Fin.castAdd m i))) :=
    hF.comp (Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd m i))
  rw [setIntegral_map (measurableSet_freeBridgeOrdered _) hObs.aestronglyMeasurable
      (continuous_appendShiftedBridgeFamilies _ _ _ _).measurable.aemeasurable,
    appendShiftedBridgeFamilies_preimage_freeBridgeOrdered,sub_neg_eq_add,zero_add]
  apply setIntegral_congr_fun (measurableSet_separatedBridgeGroupsEvent _ _ _)
  intro p _
  apply congrArg F
  funext i
  ext t
  simp [appendShiftedBridgeFamilies,appendBridgeFamilies,translateBridgeGroup_apply]

/-- Keep the lower group's paths while the upper group moves to positive infinity. -/
theorem tendsto_freeBridgeOrdered_append_suffix
    {n m : ℕ} (a b : Fin n → ℝ) (c d : Fin m → ℝ)
    (F : BridgeFamily m → ℝ) (hF : Measurable F) (hFI : ∀ p, F p ∈ Icc 0 1) :
    Tendsto (fun R : ℕ =>
      ∫ p in freeBridgeOrdered (n+m), F (fun j => p (Fin.natAdd n j)) ∂
        independentUnitBridges
          (Fin.addCases (fun i => a i+(R:ℝ)) c)
          (Fin.addCases (fun i => b i+(R:ℝ)) d)) atTop
      (𝓝 ((∫ _ in freeBridgeOrdered n, (1:ℝ) ∂independentUnitBridges a b) *
        (∫ p in freeBridgeOrdered m, F p ∂independentUnitBridges c d))) := by
  let μ := independentUnitBridges a b
  let ν := independentUnitBridges c d
  let Φ (p : BridgeFamily n × BridgeFamily m) := F p.2
  have hΦ : Integrable Φ (μ.prod ν) :=
    (integrable_const (1:ℝ)).mono' (hF.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => by simpa [Φ,Real.norm_of_nonneg (hFI p.2).1] using (hFI p.2).2)
  have hT := tendsto_integral_separatedBridgeGroups hΦ
  have hLim : (∫ p in freeBridgeOrdered n ×ˢ freeBridgeOrdered m, Φ p ∂μ.prod ν) =
      (∫ _ in freeBridgeOrdered n, (1:ℝ) ∂μ)*(∫ p in freeBridgeOrdered m, F p ∂ν) := by
    simpa only [Φ,one_mul] using
      (setIntegral_prod_mul (μ := μ) (ν := ν) (fun _ => (1:ℝ)) F (freeBridgeOrdered n) (freeBridgeOrdered m))
  rw [hLim] at hT
  convert hT using 1
  funext R
  have hMp := independentUnitBridges_appendShifted_map a b c d (R:ℝ) 0
  simp only [add_zero] at hMp
  rw [← hMp]
  have hObs : Measurable (fun p : BridgeFamily (n+m) => F (fun j : Fin m => p (Fin.natAdd n j))) :=
    hF.comp (Measurable.of_eval fun j => measurable_pi_apply (Fin.natAdd n j))
  rw [setIntegral_map (measurableSet_freeBridgeOrdered _) hObs.aestronglyMeasurable
      (continuous_appendShiftedBridgeFamilies _ _ _ _).measurable.aemeasurable,
    appendShiftedBridgeFamilies_preimage_freeBridgeOrdered,sub_zero]
  apply setIntegral_congr_fun (measurableSet_separatedBridgeGroupsEvent _ _ _)
  intro p _
  apply congrArg F
  funext i
  ext t
  simp [appendShiftedBridgeFamilies,appendBridgeFamilies,translateBridgeGroup_apply]

end

end AggarwalHuang
