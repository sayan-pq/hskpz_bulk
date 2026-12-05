module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridInduction
import HalfSpaceKPZ.Probability.PrefixProductLaws

/-! # Propagation of finite upper-history branching -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- One actual upper observation and the lower row at the same time. -/
@[expose] def ActualOYGiventalBranchAtTime (n : ℕ) (s : Ioi (0:ℝ)) : Prop :=
    oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedUpper n s.val ω,oyGiventalObservedLower n s.val ω)) =
      (oyBrownianLaw.map (oyGiventalObservedUpper n s.val)).compProd (oyGiventalRankHiddenKernel n)

/-- Branching conditional on all observed upper rows in this table. -/
@[expose] def ActualOYGiventalFilterAtGrid (n : ℕ) {k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ)) : Prop :=
    oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedTable n t ω,oyGiventalObservedLower n (t (Fin.last k)).val ω)) =
      (oyBrownianLaw.map (oyGiventalObservedTable n t)).compProd
        ((oyGiventalRankHiddenKernel n).comap (fun p ↦ p (Fin.last k)) (measurable_pi_apply _))

private theorem oyGiventalGrid_filter_single (n : ℕ) (t : Fin 1 → Ioi (0:ℝ))
    (h : ActualOYGiventalBranchAtTime n (t 0)) : ActualOYGiventalFilterAtGrid n t := by
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let r (x : X) (_ : Fin 1) := x
  let B := oyGiventalRankHiddenKernel n
  let U := oyGiventalObservedUpper n (t 0).val
  let L := oyGiventalObservedLower n (t 0).val
  let μ := oyBrownianLaw.map U
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsFiniteMeasure μ := oyBrownianLaw.isFiniteMeasure_map _
  have mr : Measurable r := Measurable.of_eval fun _ ↦ measurable_id
  have mU := measurable_oyGiventalObservedUpper n (t 0).property
  have mL := measurable_oyGiventalObservedLower n (t 0).property
  have htable : oyGiventalObservedTable n t = r ∘ U := by
    funext ω i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  have hh := map_compProd_keep_interior_of_factor μ mr B
    (B.comap (fun p : Fin 1 → X ↦ p (Fin.last 0)) (measurable_pi_apply _)) (fun x ↦ rfl)
  change oyBrownianLaw.map (fun ω ↦ (U ω,L ω)) = μ.compProd B at h
  have mF : Measurable (fun p : X × Y ↦ (r p.1,p.2)) := (mr.comp measurable_fst).prodMk measurable_snd
  have mJ : Measurable (fun ω ↦ (U ω,L ω)) := mU.prodMk mL
  rw [← h,Measure.map_map mF mJ] at hh
  change (oyBrownianLaw.map (fun ω ↦ ((r ∘ U) ω,L ω))) = _ at hh
  rw [← htable] at hh
  unfold μ at hh
  rw [Measure.map_map mr mU,← htable] at hh
  exact hh

theorem oyGiventalGrid_filter_and_extend {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hM : OYGiventalMixedStepLaw n P) (hR : ActualOYGiventalGridRestartAtRank n P)
    {k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ)) (ht : StrictMono t)
    (u : Ioi (0:ℝ)) (hu : t (Fin.last k) < u) (hF : ActualOYGiventalFilterAtGrid n t) :
    ActualOYGiventalFilterAtGrid n (Fin.snoc t u) ∧
      (oyBrownianLaw.map (oyGiventalObservedTable n (Fin.snoc t u))) =
        ((oyBrownianLaw.map (oyGiventalObservedTable n t)).compProd
          ((oyGiventalUpperTransition n (u.val-(t (Fin.last k)).val).toNNReal).comap
            (fun p ↦ p (Fin.last k)) (measurable_pi_apply _))).map (fun p ↦ Fin.snoc p.1 p.2) := by
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let H := Fin (k+1) → X
  let T := (u.val-(t (Fin.last k)).val).toNNReal
  let M := oyGiventalUpperTransition n T
  let B := oyGiventalRankHiddenKernel n
  let η := (oyBrownianLaw.map (oyGiventalObservedTable n t)).compProd
    (M.comap (fun p : H ↦ p (Fin.last k)) (measurable_pi_apply _))
  let v := Fin.snoc (α := fun _ ↦ Ioi (0:ℝ)) t u
  let snoc (p : H × X) := Fin.snoc (α := fun _ ↦ X) p.1 p.2
  let J (ω : OYBrownianSample) := (oyGiventalObservedTable n v ω,oyGiventalObservedLower n u.val ω)
  let K := B.comap (fun p : Fin (k+2) → X ↦ p (Fin.last (k+1))) (measurable_pi_apply _)
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hu)
  let _ : IsMarkovKernel M := isMarkovKernel_oyGiventalUpperTransition_of_mixedStep hM hT
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (B.comap _ _))
  let _ : IsFiniteMeasure (oyBrownianLaw.map (oyGiventalObservedTable n t)) := oyBrownianLaw.isFiniteMeasure_map _
  let _ : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (_ ⊗ₘ _))
  let _ : IsFiniteMeasure (η.map snoc) := η.isFiniteMeasure_map _
  have mJ : Measurable J := (measurable_oyGiventalObservedTable n v).prodMk
    (measurable_oyGiventalObservedLower n u.property)
  have hStep : oyBrownianLaw.map J = (η.map snoc).compProd K :=
    oyGiventalGrid_filter_step hM hR t ht u hu hF
  have hUpper := congrArg Measure.fst hStep
  rw [Measure.fst_compProd] at hUpper
  change (oyBrownianLaw.map J).map Prod.fst = _ at hUpper
  rw [Measure.map_map measurable_fst mJ] at hUpper
  change oyBrownianLaw.map (oyGiventalObservedTable n v) = η.map snoc at hUpper
  refine ⟨?_,hUpper⟩
  unfold ActualOYGiventalFilterAtGrid
  rw [hUpper]
  change oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedTable n v ω,
    oyGiventalObservedLower n (v (Fin.last (k+1))).val ω)) = (η.map snoc).compProd K
  simpa only [v,Fin.snoc_last] using hStep

/-- From one earlier branch and the transition, every positive
single-time law branches and has a Lebesgue density. -/
theorem actualOYGiventalBranchAtTime_of_early {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hM : OYGiventalMixedStepLaw n P) (hR : ActualOYGiventalGridRestartAtRank n P)
    (hE : ActualOYGiventalEarlyBranchAtRank n) (u : Ioi (0:ℝ)) :
    ActualOYGiventalBranchAtTime n u ∧ oyBrownianLaw.map (oyGiventalObservedUpper n u.val) ≪ volume := by
  obtain ⟨a,ha⟩ := hE u.val u.property
  let s : Ioi (0:ℝ) := ⟨a.val,a.property.1⟩
  let t (_ : Fin 1) := s
  let v := Fin.snoc (α := fun _ ↦ Ioi (0:ℝ)) t u
  let X := Fin (n+2) → ℝ
  let H := Fin 1 → X
  let B := oyGiventalRankHiddenKernel n
  let T := (u.val-s.val).toNNReal
  let M := oyGiventalUpperTransition n T
  let ν := oyBrownianLaw.map (oyGiventalObservedTable n t)
  let η := ν.compProd (M.comap (fun p : H ↦ p 0) (measurable_pi_apply _))
  let A := oyGiventalObservedTable n v
  let e (p : Fin 2 → X) := p (Fin.last 1)
  let K := B.comap e (measurable_pi_apply _)
  let snoc (p : H × X) := Fin.snoc (α := fun _ ↦ X) p.1 p.2
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr a.property.2)
  let _ : IsMarkovKernel M := isMarkovKernel_oyGiventalUpperTransition_of_mixedStep hM hT
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (B.comap _ _))
  let _ : IsFiniteMeasure ν := oyBrownianLaw.isFiniteMeasure_map _
  let _ : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (_ ⊗ₘ _))
  let _ : IsFiniteMeasure (oyBrownianLaw.map A) := oyBrownianLaw.isFiniteMeasure_map _
  have ht : StrictMono t := fun i j hij ↦ by
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    exact False.elim (hij.ne (hi.trans hj.symm))
  obtain ⟨hF,hU⟩ := oyGiventalGrid_filter_and_extend hM hR t ht u a.property.2
    (oyGiventalGrid_filter_single n t ha)
  change oyBrownianLaw.map A = η.map snoc at hU
  let W := oyGiventalObservedLower n u.val
  let Q (p : (Fin 2 → X) × (Fin (n+1) → ℝ)) := (e p.1,p.2)
  let U := oyGiventalObservedUpper n u.val
  have mA : Measurable A := measurable_oyGiventalObservedTable n v
  have mW : Measurable W := measurable_oyGiventalObservedLower n u.property
  have me : Measurable e := measurable_pi_apply _
  have mQ : Measurable Q := (me.comp measurable_fst).prodMk measurable_snd
  have hRead : e ∘ A = U := by
    funext ω
    simp only [Function.comp_apply,e,A,v,oyGiventalObservedTable,Fin.snoc_last,U]
  have hf : oyBrownianLaw.map (fun ω ↦ (A ω,W ω)) = (oyBrownianLaw.map A).compProd K := by
    change ActualOYGiventalFilterAtGrid n v at hF
    simpa only [ActualOYGiventalFilterAtGrid,A,W,K,e,v,Fin.snoc_last] using hF
  have hMap := map_compProd_keep_interior_of_factor (oyBrownianLaw.map A) me K B (fun p ↦ rfl)
  rw [← hf,Measure.map_map mQ (mA.prodMk mW),Measure.map_map me mA,hRead] at hMap
  refine ⟨hMap,?_⟩
  have mSnoc : Measurable snoc := by
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · change Measurable (Prod.snd : H × X → X)
      exact measurable_snd
    · have hi : (fun p : H × X ↦ snoc p i.castSucc) = (fun h : H ↦ h i) ∘ Prod.fst := by
        funext p
        exact Fin.snoc_castSucc _ _ _
      rw [hi]
      exact (measurable_pi_apply i).comp measurable_fst
  have hMarginal : oyBrownianLaw.map U = η.map Prod.snd := by
    rw [← hRead,← Measure.map_map me mA,hU,Measure.map_map me mSnoc]
    rfl
  rw [hMarginal]
  refine Measure.AbsolutelyContinuous.mk fun S mS hS ↦ ?_
  rw [Measure.map_apply measurable_snd mS]
  rw [show Prod.snd ⁻¹' S = (univ : Set H) ×ˢ S by ext p; simp]
  unfold η
  rw [Measure.compProd_apply_prod MeasurableSet.univ mS]
  have hZero (p : H) : (M.comap (fun p : H ↦ p 0) (measurable_pi_apply _)) p S = 0 := by
    rw [Kernel.comap_apply]
    rw [show M (p 0) = _ from oyGiventalUpperTransition_apply n hT _]
    exact (withDensity_absolutelyContinuous _ _) hS
  simp_rw [hZero,lintegral_zero]

/-- Exact induction from the single-time branching entrance to the
joint law of any finite upper grid and its current lower row. -/
theorem actualOYGiventalFilterAtGrid_of_early {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hM : OYGiventalMixedStepLaw n P) (hR : ActualOYGiventalGridRestartAtRank n P)
    (hE : ActualOYGiventalEarlyBranchAtRank n) (k : ℕ) (t : Fin (k+1) → Ioi (0:ℝ)) (ht : StrictMono t) :
    ActualOYGiventalFilterAtGrid n t := by
  induction k with
  | zero => exact oyGiventalGrid_filter_single n t (actualOYGiventalBranchAtTime_of_early hM hR hE (t 0)).1
  | succ k ih =>
    let t₀ (j : Fin (k+1)) := t j.castSucc
    let u := t (Fin.last (k+1))
    have hu : t₀ (Fin.last k) < u := ht (Fin.castSucc_lt_last (Fin.last k))
    have hMono : StrictMono t₀ := ht.comp Fin.strictMono_castSucc
    have hEq : Fin.snoc t₀ u = t := Fin.snoc_init_self t
    rw [← hEq]
    exact (oyGiventalGrid_filter_and_extend hM hR t₀ hMono u hu (ih t₀ hMono)).1

end HalfSpaceKPZ.Polymer
