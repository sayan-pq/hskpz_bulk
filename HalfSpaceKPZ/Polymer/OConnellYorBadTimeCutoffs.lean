module

public import HalfSpaceKPZ.Polymer.OConnellYorBadTimeProducts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field

/-! # Shrinking bad-time regions for a two-half bridge bound -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Endpoint and midpoint neighborhoods that can be bounded from one cut. -/
@[expose] def oyBadOverlapSingles (T δ : ℝ) : Set ℝ :=
  Icc 0 δ ∪ Icc (T-δ) T ∪ Icc (T/2-δ) (T/2+δ)

/-- Close ordered cut pairs within either half of the bridge. -/
@[expose] def oyBadOverlapPairs (T δ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧ (p.2 ≤ T/2 ∨ T/2 ≤ p.1) ∧ p.2-p.1 ≤ δ}

theorem measurableSet_oyBadOverlapSingles (T δ : ℝ) : MeasurableSet (oyBadOverlapSingles T δ) :=
  (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc

theorem measurableSet_oyBadOverlapPairs (T δ : ℝ) : MeasurableSet (oyBadOverlapPairs T δ) := by
  unfold oyBadOverlapPairs
  exact (measurableSet_lt measurable_fst measurable_snd).inter
    (((measurableSet_le measurable_snd measurable_const).union
      (measurableSet_le measurable_const measurable_fst)).inter
        (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const))

theorem monotone_oyBadOverlapSingles (T : ℝ) : Monotone (oyBadOverlapSingles T) := by
  intro a b hab
  unfold oyBadOverlapSingles
  exact union_subset_union (union_subset_union
    (Icc_subset_Icc le_rfl hab) (Icc_subset_Icc (by linarith) le_rfl))
    (Icc_subset_Icc (by linarith) (by linarith))

theorem monotone_oyBadOverlapPairs (T : ℝ) : Monotone (oyBadOverlapPairs T) := by
  intro a b hab p hp
  exact ⟨hp.1,hp.2.1,hp.2.2.trans hab⟩

/-- A positive sequence of time cutoffs decreasing to zero. -/
@[expose] def oyOverlapTimeCutoff (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

private theorem shrink_pos (n : ℕ) : 0 < oyOverlapTimeCutoff n := by unfold oyOverlapTimeCutoff; positivity

private theorem antitone_shrink : Antitone oyOverlapTimeCutoff := by
  intro i j hij
  unfold oyOverlapTimeCutoff
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

private theorem tendsto_shrink : Tendsto oyOverlapTimeCutoff atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private theorem iInter_oyBadOverlapSingles_null (T : ℝ) :
    volume (⋂ n, oyBadOverlapSingles T (oyOverlapTimeCutoff n)) = 0 := by
  apply measure_mono_null (t := ({0} ∪ {T} ∪ {T/2} : Set ℝ)) ?_
  exact measure_union_null (measure_union_null (measure_singleton _) (measure_singleton _)) (measure_singleton _)
  intro x hx
  by_contra hn
  have hx₀ : x ≠ 0 := fun h ↦ hn (Or.inl (Or.inl h))
  have hxT : x ≠ T := fun h ↦ hn (Or.inl (Or.inr h))
  have hxM : x ≠ T/2 := fun h ↦ hn (Or.inr h)
  have hN : ∀ᶠ n in atTop, oyOverlapTimeCutoff n < |x| ∧ oyOverlapTimeCutoff n < |T-x| ∧ oyOverlapTimeCutoff n < |x-T/2| :=
    (tendsto_shrink.eventually_lt_const (abs_pos.mpr hx₀)).and
      ((tendsto_shrink.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr hxT.symm))).and
        (tendsto_shrink.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr hxM))))
  obtain ⟨n,h₀,hT,hM⟩ := hN.exists
  have hx' := mem_iInter.mp hx n
  rcases hx' with (h|h)|h
  · rw [abs_of_nonneg h.1] at h₀
    exact (not_lt_of_ge h.2) h₀
  · rw [abs_of_nonneg (sub_nonneg.mpr h.2)] at hT
    linarith [h.1]
  · have hLe : |x-T/2| ≤ oyOverlapTimeCutoff n := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    exact hLe.not_gt hM

private theorem iInter_oyBadOverlapPairs_eq_empty (T : ℝ) :
    (⋂ n, oyBadOverlapPairs T (oyOverlapTimeCutoff n)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hPos : 0 < p.2-p.1 := sub_pos.mpr (mem_iInter.mp hp 0).1
  obtain ⟨n,hn⟩ := (tendsto_shrink.eventually_lt_const hPos).exists
  exact (mem_iInter.mp hp n).2.2.not_gt hn

/-- Any integrable one-cut density envelope has vanishing mass on the
endpoint and midpoint neighborhoods. -/
theorem tendsto_setIntegral_oyBadOverlapSingles (T : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ ↦ ∫ u in oyBadOverlapSingles T (oyOverlapTimeCutoff n), f u) atTop (𝓝 0) := by
  have h := Antitone.tendsto_setIntegral (fun n ↦ measurableSet_oyBadOverlapSingles T (oyOverlapTimeCutoff n))
    ((monotone_oyBadOverlapSingles T).comp_antitone antitone_shrink) hf.integrableOn
  simpa only [setIntegral_measure_zero f (iInter_oyBadOverlapSingles_null T)] using h

/-- Any integrable same-half two-cut density envelope has vanishing mass on
close ordered pairs. -/
theorem tendsto_setIntegral_oyBadOverlapPairs (T : ℝ) {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ ↦ ∫ p in oyBadOverlapPairs T (oyOverlapTimeCutoff n), f p) atTop (𝓝 0) := by
  have h := Antitone.tendsto_setIntegral (fun n ↦ measurableSet_oyBadOverlapPairs T (oyOverlapTimeCutoff n))
    ((monotone_oyBadOverlapPairs T).comp_antitone antitone_shrink) hf.integrableOn
  simpa only [iInter_oyBadOverlapPairs_eq_empty, setIntegral_empty] using h

/-- A common deterministic cutoff makes both integrated exceptional density
envelopes as small as desired. -/
theorem exists_small_oyBadOverlapCutoff (T : ℝ) {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ (∫ u in oyBadOverlapSingles T δ, f u) < η ∧
      (∫ p in oyBadOverlapPairs T δ, g p) < η := by
  obtain ⟨n,h₁,h₂⟩ := ((tendsto_setIntegral_oyBadOverlapSingles T hf).eventually_lt_const hη |>.and
    ((tendsto_setIntegral_oyBadOverlapPairs T hg).eventually_lt_const hη)).exists
  exact ⟨oyOverlapTimeCutoff n,shrink_pos n,h₁,h₂⟩

end HalfSpaceKPZ.Polymer
