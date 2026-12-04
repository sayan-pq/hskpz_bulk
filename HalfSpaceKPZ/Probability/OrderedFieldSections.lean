module

public import HalfSpaceKPZ.Probability.SHEUniqueness
public import HalfSpaceKPZ.Probability.L2Sections
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FunProp

/-! # Earlier-time sections of adapted Wiener coefficients -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

private def joinLast {n : ℕ} (q : SpaceTime × (Fin n → SpaceTime)) : Fin (n+1) → SpaceTime :=
  Fin.snoc q.2 q.1

private theorem measurable_joinLast (n : ℕ) :
    Measurable (joinLast : SpaceTime × (Fin n → SpaceTime) → Fin (n+1) → SpaceTime) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [joinLast, Fin.snoc_last] using measurable_fst
  · simp only [joinLast, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_snd

private theorem measurePreserving_joinLast (n : ℕ) :
    MeasurePreserving (joinLast : SpaceTime × (Fin n → SpaceTime) → Fin (n+1) → SpaceTime)
      ((volume : Measure SpaceTime).prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ SpaceTime) (Fin.last n)
  have hE : ⇑e = fun z ↦ (z (Fin.last n),Fin.init z) := by
    funext z
    apply Prod.ext
    · rfl
    · funext i
      change z ((Fin.last n).succAbove i) = z i.castSucc
      rw [Fin.succAbove_last_apply]
  have he : MeasurePreserving e volume ((volume : Measure SpaceTime).prod volume) :=
    hE.symm ▸ measurePreserving_splitLast n
  have hJ : ⇑e.symm = (joinLast : SpaceTime × (Fin n → SpaceTime) → Fin (n+1) → SpaceTime) := by
    funext q
    apply e.injective
    rw [e.apply_symm_apply,hE]
    simp only [joinLast, Fin.snoc_last, Fin.init_snoc]
  exact hJ ▸ he.symm e

private def orderedLastRep {n : ℕ} (F : OrderedWienerTests (n+1))
    (q : SpaceTime × (Fin n → SpaceTime)) : ℝ :=
  (orderedSimplex (n+1)).indicator (⇑F.val) (joinLast q)

private theorem measurable_orderedLastRep {n : ℕ} (F : OrderedWienerTests (n+1)) :
    Measurable (orderedLastRep F) :=
  ((Lp.stronglyMeasurable F.val).measurable.indicator (measurableSet_orderedSimplex (n+1))).comp
    (measurable_joinLast n)

private theorem ae_orderedLastRep {n : ℕ} (F : OrderedWienerTests (n+1)) :
    orderedLastRep F =ᵐ[(volume : Measure SpaceTime).prod volume] F.val ∘ joinLast := by
  apply (measurePreserving_joinLast n).quasiMeasurePreserving.ae_eq_comp
  have hF := (ae_restrict_iff' (measurableSet_orderedSimplex (n+1)).compl).mp
    ((mem_supportedL2_iff volume).mp F.property)
  filter_upwards [hF] with z hz
  by_cases h : z ∈ orderedSimplex (n+1)
  · exact indicator_of_mem h _
  · simpa only [indicator_of_notMem h, Pi.zero_apply] using (hz h).symm

private theorem memLp_orderedLastRep {n : ℕ} (F : OrderedWienerTests (n+1)) :
    MemLp (orderedLastRep F) 2 ((volume : Measure SpaceTime).prod volume) :=
  (memLp_congr_ae (ae_orderedLastRep F)).mpr
    ((Lp.memLp F.val).comp_measurePreserving (measurePreserving_joinLast n))

private theorem l2Section_orderedLastRep_mem {n : ℕ} (F : OrderedWienerTests (n+1)) (w : SpaceTime) :
    l2Section volume (orderedLastRep F) w ∈ OrderedWienerTests n := by
  by_cases h : MemLp (fun z ↦ orderedLastRep F (w,z)) 2 volume
  · apply (mem_supportedL2_iff volume).mpr
    apply (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mpr
    filter_upwards [coeFn_l2Section h] with z hz hnot
    rw [hz]
    apply indicator_of_notMem
    intro hs
    apply hnot
    intro i j hij
    simpa only [joinLast, Fin.snoc_castSucc] using
      hs (show i.castSucc < j.castSucc from Fin.castSucc_lt_castSucc_iff.mpr hij)
  · rw [l2Section,dite_eq_right h]
    exact Submodule.zero_mem _

/-- An adapted coefficient, viewed as a measurable family of ordered tests
indexed by the final space-time insertion. -/
def orderedLastSlice {n : ℕ} (F : OrderedWienerTests (n+1)) (w : SpaceTime) :
    OrderedWienerTests n :=
  ⟨l2Section volume (orderedLastRep F) w,l2Section_orderedLastRep_mem F w⟩

theorem stronglyMeasurable_orderedLastSlice {n : ℕ} (F : OrderedWienerTests (n+1)) :
    StronglyMeasurable (orderedLastSlice F) := by
  let U := OrderedWienerTests n
  have he : (fun w ↦ U.orthogonalProjectionOnto (l2Section volume (orderedLastRep F) w)) =
      orderedLastSlice F := funext fun w ↦ U.orthogonalProjectionOnto_mem_subspace_eq_self (orderedLastSlice F w)
  exact he ▸ U.orthogonalProjectionOnto.continuous.comp_stronglyMeasurable
    (stronglyMeasurable_l2Section (measurable_orderedLastRep F))

/-- The deterministic L² isometry underlying the random-field Itô isometry. -/
theorem integrable_and_integral_norm_sq_orderedLastSlice {n : ℕ} (F : OrderedWienerTests (n+1)) :
    Integrable (fun w ↦ ‖orderedLastSlice F w‖^2) ∧
      (∫ w, ‖orderedLastSlice F w‖^2) = ‖F‖^2 := by
  obtain ⟨hI,hE⟩ := integrable_and_integral_norm_sq_l2Section
    (measurable_orderedLastRep F) (memLp_orderedLastRep F)
  refine ⟨hI,hE.trans ?_⟩
  rw [integral_congr_ae ((ae_orderedLastRep F).mono fun q h ↦ congrArg (·^2) h)]
  change (∫ q, F.val (joinLast q) ^ 2 ∂(volume : Measure SpaceTime).prod volume) = _
  rw [← integral_map (measurable_joinLast n).aemeasurable
    ((Lp.stronglyMeasurable F.val).measurable.pow_const 2).aestronglyMeasurable,
    (measurePreserving_joinLast n).map_eq]
  exact (norm_sq_L2_eq_integral_sq F.val).symm

/-- The earlier-time sections agree with any jointly measurable
representative of the deterministic coefficient. -/
theorem ae_coeFn_orderedLastSlice {n : ℕ} (F : OrderedWienerTests (n+1))
    {g : (Fin (n+1) → SpaceTime) → ℝ} (hFg : ⇑F.val =ᵐ[volume] g) :
    ∀ᵐ w ∂(volume : Measure SpaceTime),
      ⇑(orderedLastSlice F w).val =ᵐ[volume] fun z ↦ g (Fin.snoc z w) := by
  have hEq := (ae_orderedLastRep F).trans ((measurePreserving_joinLast n).quasiMeasurePreserving.ae_eq_comp hFg)
  filter_upwards [ae_memLp_sections (measurable_orderedLastRep F) (memLp_orderedLastRep F),
    Measure.ae_ae_eq_curry_of_prod hEq] with w hI hw
  exact (coeFn_l2Section hI).trans hw

end HalfSpaceKPZ
