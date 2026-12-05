module

public import HalfSpaceKPZ.Polymer.AiryTopLineGapLimits
public import HalfSpaceKPZ.Polymer.FiniteRealOrthantLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Data.Fin.Tuple.Sort

/-! # Finite-dimensional Airy top-line probability laws -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

private def hermiteTopLineApproximation {k : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (n : ℕ) : ProbabilityMeasure (Fin (k+1) → ℝ) :=
  ⟨hermiteSoftEdgeMaximaLaw n t ht, isProbabilityMeasure_hermiteSoftEdgeMaximaLaw n t ht⟩

private theorem isTight_hermiteTopLineApproximation {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) :
    IsTightMeasureSet (range (fun n ↦ (hermiteTopLineApproximation t ht n : Measure (Fin (k+1) → ℝ)))) := by
  classical
  let μ (n : ℕ) := (hermiteTopLineApproximation t ht n : Measure (Fin (k+1) → ℝ))
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt (μ := μ)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨0,fun _ _ ↦ he ▸ le_top⟩
  let δ : ℝ := ε.toReal / (2*((k:ℝ)+2))
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' he) (by positivity)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((tendsto_extendedAiryGapFunction_const_atTop t).eventually_const_lt
    (show 1-δ < 1 by linarith))
  obtain ⟨A,hA⟩ := eventually_atBot.mp (tendsto_airyFredholmFunction_atBot.eventually_lt_const hδ)
  let b : Fin (k+1) → ℝ := fun _ ↦ B
  let a (i : Fin (k+1)) := Function.update b i A
  have hB' : ∀ᶠ n in atTop, 1-δ < (μ n).real (Iic b) :=
    (tendsto_hermiteSoftEdgeMaximaLaw_real_Iic t ht b).eventually_const_lt (hB _ le_rfl)
  have hA' : ∀ᶠ n in atTop, ∀ i, (μ n).real (Iic (a i)) < δ := by
    apply eventually_all.mpr
    intro i
    apply (tendsto_hermiteSoftEdgeMaximaLaw_real_Iic t ht (a i)).eventually_lt_const
    have h := extendedAiryGapFunction_le_oneLabel ht (a i) i
    rw [show a i i = A from Function.update_self i A b] at h
    exact h.trans_lt (hA A le_rfl)
  refine ⟨max |A| |B|, fun r hr ↦ ?_⟩
  have hr₀ : 0 ≤ r := (abs_nonneg A).trans ((le_max_left _ _).trans hr)
  let E : Set (Fin (k+1) → ℝ) := {x | r < ‖x‖}
  have hSub : E ⊆ (Iic b)ᶜ ∪ ⋃ i, Iic (a i) := by
    intro x hx
    by_cases hb : x ∈ Iic b
    · apply Or.inr
      by_contra h
      have hn : ‖x‖ ≤ r := (pi_norm_le_iff_of_nonneg hr₀).2 fun i ↦ by
        have hAi : A ≤ x i := by
          by_contra! hi
          apply h (mem_iUnion.mpr ⟨i,?_⟩)
          intro j
          by_cases hj : j = i
          · subst j
            simpa [a] using hi.le
          · simpa [a,Function.update_of_ne hj] using hb j
        have hBi : x i ≤ B := hb i
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨(neg_le_neg ((le_max_left _ _).trans hr)).trans
          ((neg_abs_le A).trans hAi),hBi.trans ((le_abs_self B).trans
          ((le_max_right _ _).trans hr))⟩
      exact (not_lt_of_ge hn) hx
    · exact Or.inl hb
  have hlim : ∀ᶠ n in atTop, μ n E ≤ ε := by
    filter_upwards [hB',hA'] with n hn ha
    have hbound := (measureReal_mono (μ := μ n) hSub).trans
      ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_iUnion_fintype_le _) _))
    rw [measureReal_compl (measurableSet_realPi_Iic b),probReal_univ] at hbound
    have hsum : (∑ i : Fin (k+1), (μ n).real (Iic (a i))) ≤ ((k:ℝ)+1)*δ := by
      calc
        _ ≤ ∑ _i : Fin (k+1), δ := Finset.sum_le_sum (fun i _ ↦ (ha i).le)
        _ = _ := by simp [Nat.cast_add]
    have hs : (μ n).real E ≤ ((k:ℝ)+2)*δ := by linarith
    have hsε : ((k:ℝ)+2)*δ ≤ ε.toReal := by
      have heq : ((k:ℝ)+2)*δ = ε.toReal/2 := by
        dsimp [δ]
        field_simp
      rw [heq]
      linarith [ENNReal.toReal_nonneg (a := ε)]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).1 (hs.trans hsε)
  exact (limsup_le_limsup hlim).trans_eq (limsup_const ε)

private theorem orthant_cdf_of_weak_cluster {k ι : Type*} [Fintype k]
    {l : Filter ι} [l.NeBot] {μs : ι → ProbabilityMeasure (k → ℝ)}
    {μ : ProbabilityMeasure (k → ℝ)} {F : (k → ℝ) → ℝ}
    (hF : Continuous F) (hweak : Tendsto μs l (𝓝 μ))
    (hcdf : ∀ b, Tendsto (fun n ↦ (μs n : Measure (k → ℝ)).real (Iic b)) l (𝓝 (F b)))
    (b : k → ℝ) : (μ : Measure (k → ℝ)).real (Iic b) = F b := by
  have hn (c : k → ℝ) : 0 ≤ F c :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hcdf c) fun _ ↦ ENNReal.toReal_nonneg
  have hmass (c : k → ℝ) :
      Tendsto (fun n ↦ (μs n : Measure (k → ℝ)) (Iic c)) l (𝓝 (ENNReal.ofReal (F c))) := by
    have h := (ENNReal.continuous_ofReal.tendsto (F c)).comp (hcdf c)
    refine h.congr fun n ↦ ?_
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hClosed : IsClosed (Iic b) := isClosed_Iic
  have hlo := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak hClosed
  rw [(hmass b).limsup_eq] at hlo
  have hlower : F b ≤ (μ : Measure (k → ℝ)).real (Iic b) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hlo
    simpa only [ENNReal.toReal_ofReal (hn b),Measure.real] using h
  have hupper (r : ℝ) (hr : 0 < r) : (μ : Measure (k → ℝ)).real (Iic b) ≤ F (fun i ↦ b i+r) := by
    let c (i : k) := b i+r
    let U : Set (k → ℝ) := ⋂ i, {x | x i < c i}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
    have hleft : Iic b ⊆ U := fun x hx ↦ mem_iInter.mpr fun i ↦
      (hx i).trans_lt (lt_add_of_pos_right _ hr)
    have hright : U ⊆ Iic c := fun x hx i ↦ (mem_iInter.mp hx i).le
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hU
    have hple := liminf_le_liminf (f := l) (Eventually.of_forall (fun n ↦
      measure_mono (μ := (μs n : Measure (k → ℝ))) hright))
    rw [(hmass c).liminf_eq] at hple
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (μ := (μ : Measure (k → ℝ))) hleft).trans (hp.trans hple))
    simpa only [ENNReal.toReal_ofReal (hn c),Measure.real,c] using h
  apply le_antisymm _ hlower
  have hLim : Tendsto (fun r : ℝ ↦ F (fun i ↦ b i+r)) (𝓝[>] 0) (𝓝 (F b)) := by
    have hV : Continuous (fun r : ℝ ↦ fun i ↦ b i+r) := continuous_pi fun _ ↦ continuous_const.add continuous_id
    have h₀ : Tendsto (F ∘ (fun r : ℝ ↦ fun i ↦ b i+r)) (𝓝 (0:ℝ))
        (𝓝 (F (fun i ↦ b i+0))) := (hF.comp hV).continuousAt.tendsto
    simpa only [Function.comp_def,add_zero] using
      h₀.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    (eventually_mem_nhdsWithin.mono fun r hr ↦ hupper r hr)

private theorem isCompact_hermiteTopLineApproximation_closure {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) : IsCompact (closure (range (hermiteTopLineApproximation t ht))) := by
  let P := hermiteTopLineApproximation t ht
  apply isCompact_closure_of_isTightMeasureSet
  have hs : {p : Measure (Fin (k+1) → ℝ) | ∃ q ∈ range P, (q : Measure (Fin (k+1) → ℝ)) = p} =
      range (fun n ↦ (P n : Measure (Fin (k+1) → ℝ))) := by
    ext p
    constructor
    · rintro ⟨q, ⟨i, rfl⟩, hp⟩
      exact ⟨i, hp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨P i, mem_range_self i, rfl⟩
  rw [hs]
  exact isTight_hermiteTopLineApproximation t ht

private theorem exists_airyTopLineFiniteLaw_strictMono {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) : ∃ μ : ProbabilityMeasure (Fin (k+1) → ℝ),
    ∀ b, (μ : Measure (Fin (k+1) → ℝ)).real (Iic b) = extendedAiryGapFunction t b := by
  let P := hermiteTopLineApproximation t ht
  have hc := isCompact_hermiteTopLineApproximation_closure t ht
  obtain ⟨U,hU⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  have hmem : Filter.map P (U : Filter ℕ) ≤ 𝓟 (range P) :=
    le_principal_iff.mpr (mem_map.2 (Eventually.of_forall fun i ↦ mem_range_self i))
  obtain ⟨ν,_,hν : Tendsto P _ _⟩ := hc.ultrafilter_le_nhds (U.map P)
    (hmem.trans (monotone_principal subset_closure))
  exact ⟨ν,orthant_cdf_of_weak_cluster (continuous_extendedAiryGapFunction t) hν
    (fun b ↦ (tendsto_hermiteSoftEdgeMaximaLaw_real_Iic t ht b).mono_left hU)⟩

/-- The extended Airy Fredholm series gives the lower-orthant probabilities
of a probability law at any finite tuple of distinct times. -/
theorem exists_airyTopLineFiniteLaw {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) :
    ∃ μ : ProbabilityMeasure (Fin k → ℝ),
      ∀ b, (μ : Measure (Fin k → ℝ)).real (Iic b) = extendedAiryGapFunction t b := by
  cases k with
  | zero =>
    let z : Fin 0 → ℝ := Fin.elim0
    refine ⟨⟨Measure.dirac z,inferInstance⟩,fun b ↦ ?_⟩
    have h : Iic b = univ := eq_univ_of_forall fun x i ↦ Fin.elim0 i
    simp [h]
  | succ k =>
    let σ := Tuple.sort t
    have hs : StrictMono (t ∘ σ) := (Tuple.monotone_sort t).strictMono_of_injective
      (ht.comp σ.injective)
    obtain ⟨μ,hμ⟩ := exists_airyTopLineFiniteLaw_strictMono (t ∘ σ) hs
    let f (x : Fin (k+1) → ℝ) (i : Fin (k+1)) := x (σ.symm i)
    have mf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    refine ⟨μ.map f, fun b ↦ ?_⟩
    have hp : f ⁻¹' Iic b = Iic (b ∘ σ) := by
      ext x
      change (∀ i, x (σ.symm i) ≤ b i) ↔ ∀ i, x i ≤ b (σ i)
      exact ⟨fun h i ↦ by simpa only [Equiv.symm_apply_apply] using h (σ i),
        fun h i ↦ by simpa only [Equiv.apply_symm_apply] using h (σ.symm i)⟩
    rw [Measure.real,ProbabilityMeasure.map_apply' μ mf.aemeasurable (measurableSet_realPi_Iic b),
      hp,← Measure.real,hμ]
    have he := extendedAiryGapFunction_reindex t b σ.toEmbedding
    rwa [show range σ.toEmbedding = univ from range_eq_univ.mpr σ.surjective,
      preimage_univ,Measure.restrict_univ] at he

/-- The finite-dimensional law of the Airy top line at distinct times. -/
def airyTopLineFiniteLaw {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) :
    ProbabilityMeasure (Fin k → ℝ) :=
  (exists_airyTopLineFiniteLaw t ht).choose

/-- The multitime extended Airy Fredholm series is the CDF of the Airy top line. -/
theorem airyTopLineFiniteLaw_real_Iic {k : ℕ} (t b : Fin k → ℝ) (ht : Function.Injective t) :
    (airyTopLineFiniteLaw t ht : Measure (Fin k → ℝ)).real (Iic b) =
      extendedAiryGapFunction t b :=
  (exists_airyTopLineFiniteLaw t ht).choose_spec b

/-- Omitting any labels from the Airy top-line vector gives its law at the
selected time tuple. -/
theorem airyTopLineFiniteLaw_map_embed {j k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t)
    (e : Fin j ↪ Fin k) :
    (airyTopLineFiniteLaw t ht).map (fun x : Fin k → ℝ ↦ x ∘ e) =
      airyTopLineFiniteLaw (t ∘ e) (ht.comp e.injective) := by
  classical
  let μ := airyTopLineFiniteLaw t ht
  let f (x : Fin k → ℝ) : Fin j → ℝ := x ∘ e
  have mf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  change μ.map f = _
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_realPi_eq_of_real_Iic
  intro c
  let b (i : Fin k) : ℝ := if h : i ∈ range e then c (e.injective.invOfMemRange ⟨i,h⟩) else 0
  have hb (i : Fin j) : b (e i) = c i := by simp [b]
  let S (n : ℕ) := Iic (airyRaiseOmittedThresholds b e (n:ℝ))
  have hS : Monotone S := by
    intro n m hnm x hx i
    have hxi := hx i
    by_cases hi : i ∈ range e
    · simpa [airyRaiseOmittedThresholds,hi] using hxi
    · apply hxi.trans
      simpa only [airyRaiseOmittedThresholds,ite_eq_right hi] using
        (max_le_max (le_refl (b i)) (Nat.cast_le.mpr hnm))
  have hU : (⋃ n, S n) = f ⁻¹' Iic c := by
    ext x
    change x ∈ ⋃ n, S n ↔ ∀ i, x (e i) ≤ c i
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩ i
      simpa [airyRaiseOmittedThresholds, hb] using hn (e i)
    · intro hx
      obtain ⟨R,hR⟩ := Finite.bddAbove_range x
      obtain ⟨n,hn⟩ := exists_nat_ge R
      refine ⟨n,fun i ↦ ?_⟩
      by_cases hi : i ∈ range e
      · obtain ⟨r,rfl⟩ := hi
        simpa [airyRaiseOmittedThresholds,hb] using hx r
      · exact ((hR (mem_range_self i)).trans hn).trans (by simp [airyRaiseOmittedThresholds,hi])
  have hM := tendsto_measure_iUnion_atTop (μ := (μ : Measure (Fin k → ℝ))) hS
  rw [hU] at hM
  have hLim : Tendsto (fun n ↦ (μ : Measure (Fin k → ℝ)).real (S n)) atTop
      (𝓝 ((μ : Measure (Fin k → ℝ)).real (f ⁻¹' Iic c))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hM
  have hF : Tendsto (fun n : ℕ ↦ (μ : Measure (Fin k → ℝ)).real (S n)) atTop
      (𝓝 (extendedAiryGapFunction (t ∘ e) c)) := by
    have he : b ∘ e = c := funext hb
    rw [← he]
    refine ((tendsto_extendedAiryGapFunction_raiseOmitted t b e).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n ↦ ?_
    exact (airyTopLineFiniteLaw_real_Iic t _ ht).symm
  rw [Measure.real,ProbabilityMeasure.map_apply' μ mf.aemeasurable (measurableSet_realPi_Iic c),
    ← Measure.real,airyTopLineFiniteLaw_real_Iic]
  exact tendsto_nhds_unique hLim hF

/-- The scaled Hermite maxima laws converge weakly to the genuine Airy
top-line law at each strictly increasing time tuple. -/
theorem tendsto_hermiteSoftEdgeMaximaLaw_airyTopLineFiniteLaw {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) :
    Tendsto (β := ProbabilityMeasure (Fin (k+1) → ℝ)) (fun n ↦ (⟨hermiteSoftEdgeMaximaLaw n t ht,
      isProbabilityMeasure_hermiteSoftEdgeMaximaLaw n t ht⟩ :
        ProbabilityMeasure (Fin (k+1) → ℝ))) atTop (𝓝 (airyTopLineFiniteLaw t ht.injective)) := by
  let P := hermiteTopLineApproximation t ht
  change Tendsto P atTop (𝓝 (airyTopLineFiniteLaw t ht.injective))
  have hc := isCompact_hermiteTopLineApproximation_closure t ht
  refine (Filter.tendsto_iff_ultrafilter _ _ _).mpr fun U hU ↦ ?_
  have hmem : Filter.map P (U : Filter ℕ) ≤ 𝓟 (range P) :=
    le_principal_iff.mpr (mem_map.2 (Eventually.of_forall fun i ↦ mem_range_self i))
  obtain ⟨ν,_,hν : Tendsto P _ _⟩ := hc.ultrafilter_le_nhds (U.map P)
    (hmem.trans (monotone_principal subset_closure))
  have hEq : ν = airyTopLineFiniteLaw t ht.injective := by
    apply ProbabilityMeasure.toMeasure_injective
    apply measure_realPi_eq_of_real_Iic
    intro b
    rw [airyTopLineFiniteLaw_real_Iic]
    exact orthant_cdf_of_weak_cluster (continuous_extendedAiryGapFunction t) hν
      (fun c ↦ (tendsto_hermiteSoftEdgeMaximaLaw_real_Iic t ht c).mono_left hU) b
  exact hEq ▸ hν

end HalfSpaceKPZ.Polymer
