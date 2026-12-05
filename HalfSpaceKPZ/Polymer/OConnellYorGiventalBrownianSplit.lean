module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalCausalReadout
public import HalfSpaceKPZ.Probability.BrownianInteriorRecentering
import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedLaw
import Mathlib.Probability.Independence.InfinitePi

/-! # Independent Brownian input for one Givental insertion -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The positive-time Brownian branch stopped at the current time. -/
@[expose] def oyGiventalFreshPast (a : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(ℝ,ℝ) where
  toFun s := p (min a s.toNNReal)-p 0
  continuous_toFun := (p.continuous.comp (continuous_const.min continuous_real_toNNReal)).sub
    continuous_const

theorem measurable_oyGiventalFreshPast (a : ℝ≥0) : Measurable (oyGiventalFreshPast a) :=
  ContinuousMap.measurable_iff_eval.mpr fun s ↦
    (ContinuousMap.measurable_eval (min a s.toNNReal)).sub (ContinuousMap.measurable_eval 0)

private theorem continuousMap_comap_evalFun :
    (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap
      ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) = (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
  change MeasurableSpace.comap ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) MeasurableSpace.pi =
    ContinuousMap.measurableSpace
  rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup,ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.comap_comp,Function.comp_def]

private theorem indepFun_oyGiventalFreshPast_future (a : ℝ≥0) :
    IndepFun (oyGiventalFreshPast a) (shiftedBrownianPath a) brownianPathLaw := by
  let B := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  let L (s : ℝ) : Iic a := ⟨min a s.toNNReal,min_le_left _ _⟩
  let Z : Iic a := ⟨0,show (0:ℝ≥0) ≤ a from bot_le⟩
  let T : (Iic a → ℝ) → (ℝ → ℝ) := fun p s ↦ p (L s)-p Z
  have mT : Measurable T := Measurable.of_eval fun s ↦
    (measurable_pi_apply (L s)).sub (measurable_pi_apply Z)
  have h := ((B.indepFun_shift a).comp measurable_id mT).symm
  change IndepFun (((⇑) : C(ℝ,ℝ) → (ℝ → ℝ)) ∘ oyGiventalFreshPast a)
    (((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) ∘ shiftedBrownianPath a) brownianPathLaw at h
  have hc : (inferInstance : MeasurableSpace (ℝ → ℝ)).comap
      ((⇑) : C(ℝ,ℝ) → (ℝ → ℝ)) = (inferInstance : MeasurableSpace C(ℝ,ℝ)) := by
    change MeasurableSpace.comap ((⇑) : C(ℝ,ℝ) → (ℝ → ℝ)) MeasurableSpace.pi =
      ContinuousMap.measurableSpace
    rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup,ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.comap_comp,Function.comp_def]
  unfold IndepFun Kernel.IndepFun at h ⊢
  rwa [← MeasurableSpace.comap_comp,← MeasurableSpace.comap_comp,hc,continuousMap_comap_evalFun] at h

/-- The stopped input and its translated future have exactly the
product of the stopped marginal and an independent Brownian path. -/
theorem map_oyGiventalFreshPast_future (a : ℝ≥0) :
    brownianPathLaw.map (fun p ↦ (oyGiventalFreshPast a p,shiftedBrownianPath a p)) =
      (brownianPathLaw.map (oyGiventalFreshPast a)).prod brownianPathLaw := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_oyGiventalFreshPast a).aemeasurable
    (measurable_shiftedBrownianPath a).aemeasurable).mp (indepFun_oyGiventalFreshPast_future a)
  rwa [(hasLaw_shiftedBrownianPath a).map_eq] at h

/-- The first Brownian line is independent of the entire lower input
array, with that array indexed starting from zero. -/
theorem map_oyBrownianSample_head_tail :
    oyBrownianLaw.map (fun ω : OYBrownianSample ↦ (ω 0,fun j ↦ ω (j+1))) =
      brownianPathPairLaw.prod oyBrownianLaw := by
  let S : Set ℕ := {0}
  let T : Set ℕ := Ioi 0
  have hST : Disjoint S T := by simp [S,T,disjoint_singleton_left]
  have hInd : iIndepFun (fun j (ω : OYBrownianSample) ↦ ω j) oyBrownianLaw :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  let F (p : S → BrownianPathPair) := p ⟨0,rfl⟩
  let G (p : T → BrownianPathPair) (j : ℕ) := p ⟨j+1,Nat.zero_lt_succ j⟩
  have h := (hInd.indepFun_set S T hST (fun j ↦ measurable_pi_apply j)).comp
    (show Measurable F from measurable_pi_apply _)
    (show Measurable G from Measurable.of_eval (fun _ ↦ measurable_pi_apply _))
  change IndepFun (fun ω : OYBrownianSample ↦ ω 0) (fun ω : OYBrownianSample ↦ fun j ↦ ω (j+1))
    oyBrownianLaw at h
  have hTail : MeasurePreserving (fun ω : OYBrownianSample ↦ fun j ↦ ω (j+1)) oyBrownianLaw oyBrownianLaw := by
    simpa only [Nat.add_comm 1] using measurePreserving_oyBrownianSample_shift 1
  have he := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    hTail.measurable.aemeasurable).mp h
  rw [hTail.map_eq] at he
  exact he.trans (congrArg (fun m : Measure BrownianPathPair ↦ m.prod oyBrownianLaw)
    (Measure.infinitePi_map_eval (fun _ : ℕ ↦ brownianPathPairLaw) 0))

/-- The raw lower environment, stopped entering path, and entering
future factor into the lower law and the two independent branches. -/
theorem map_oyBrownianSample_givental_inputs (a : ℝ≥0) :
    oyBrownianLaw.map (fun ω : OYBrownianSample ↦
      (fun j ↦ ω (j+1),oyGiventalFreshPast a (ω 0).1,shiftedBrownianPath a (ω 0).1)) =
      oyBrownianLaw.prod ((brownianPathLaw.map (oyGiventalFreshPast a)).prod brownianPathLaw) := by
  let F (p : C(ℝ≥0,ℝ)) := (oyGiventalFreshPast a p,shiftedBrownianPath a p)
  have mF : Measurable F := (measurable_oyGiventalFreshPast a).prodMk (measurable_shiftedBrownianPath a)
  have m₁ : Measurable (fun ω : OYBrownianSample ↦ (ω 0,fun j ↦ ω (j+1))) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval (fun _ ↦ measurable_pi_apply _))
  let G : BrownianPathPair × OYBrownianSample → (C(ℝ,ℝ) × C(ℝ≥0,ℝ)) × OYBrownianSample :=
    Prod.map (F ∘ Prod.fst) id
  have m₂ : Measurable G :=
    (mF.comp measurable_fst).prodMap measurable_id
  change oyBrownianLaw.map (Prod.swap ∘ G ∘ (fun ω : OYBrownianSample ↦ (ω 0,fun j ↦ ω (j+1)))) = _
  rw [← Measure.map_map measurable_swap (m₂.comp m₁),← Measure.map_map m₂ m₁,
    map_oyBrownianSample_head_tail,show G = Prod.map (F ∘ Prod.fst) id from rfl,
    ← Measure.map_prod_map _ _ (mF.comp measurable_fst) measurable_id,
    Measure.map_id,← Measure.map_map mF measurable_fst,brownianPathPairLaw,
    (measurePreserving_fst (μ := brownianPathLaw) (ν := brownianPathLaw)).map_eq,
    map_oyGiventalFreshPast_future,Measure.prod_swap]

/-- Past observations of the entering path can use the stopped
positive branch, including its centering at zero. -/
theorem oyGiventalFreshPast_eq_twoSided (a : ℝ≥0) (p : BrownianPathPair) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) a) : oyGiventalFreshPast a p.1 t = twoSidedBrownianPath p t := by
  have h := twoSidedBrownianPath_nonneg p t.toNNReal
  rw [Real.coe_toNNReal _ ht.1] at h
  change p.1 (min a t.toNNReal)-p.1 0 = _
  rw [h,min_eq_right ((Real.toNNReal_mono ht.2).trans_eq Real.toNNReal_coe)]

/-- The entering future is the exact raw increment used by the
positive-time deterministic insertion restart. -/
theorem shiftedBrownianPath_eq_twoSided_sub (a : ℝ≥0) (p : BrownianPathPair) (t : ℝ≥0) :
    shiftedBrownianPath a p.1 t = twoSidedBrownianPath p ((a:ℝ)+t)-twoSidedBrownianPath p a := by
  rw [← NNReal.coe_add,twoSidedBrownianPath_nonneg,twoSidedBrownianPath_nonneg]
  change p.1 (a+t)-p.1 a = _
  ring

end HalfSpaceKPZ.Polymer
