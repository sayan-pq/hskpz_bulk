module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridFilter
import HalfSpaceKPZ.Probability.PrefixProductLaws
import Mathlib.Data.Finset.Sort

/-! # Finite grids determine the full observed-history filter -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

universe u

private theorem measure_eq_of_map_finite_history {I : Type*} {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure ((I → X) × Y)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ S : Finset I, μ.map (fun p ↦ (S.restrict p.1,p.2)) = ν.map (fun p ↦ (S.restrict p.1,p.2))) : μ = ν := by
  classical
  let D : Option I → Type u | none => Y | some _ => X
  let _ : ∀ i, MeasurableSpace (D i) := fun i ↦ by cases i <;> exact inferInstance
  let e : (∀ i, D i) ≃ᵐ (I → X) × Y := MeasurableEquiv.piOptionEquivProd D
  apply e.symm.map_measurableEquiv_injective
  let P := μ.map e.symm
  let Q := ν.map e.symm
  have hProj (S : Finset (Option I)) : P.map S.restrict = Q.map S.restrict := by
    let T := S.biUnion (fun i ↦ i.elim ∅ fun a ↦ {a})
    have hT (i : I) (hi : some i ∈ S) : i ∈ T :=
      Finset.mem_biUnion.mpr ⟨some i,hi,Finset.mem_singleton_self _⟩
    let F (p : (T → X) × Y) (i : S) : D i.val :=
      match i with
      | ⟨none,_⟩ => p.2
      | ⟨some j,hj⟩ => p.1 ⟨j,hT j hj⟩
    have mF : Measurable F := Measurable.of_eval fun i ↦ by
      obtain ⟨i,hi⟩ := i
      cases i with
      | none => exact measurable_snd
      | some j =>
        change Measurable ((fun z : T → X ↦ z ⟨j,hT j hi⟩) ∘ (Prod.fst : (T → X) × Y → T → X))
        exact (measurable_pi_apply (⟨j,hT j hi⟩ : T)).comp measurable_fst
    let V (p : (I → X) × Y) := (T.restrict p.1,p.2)
    have mV : Measurable V := (T.measurable_restrict.comp measurable_fst).prodMk measurable_snd
    have hF : S.restrict ∘ e.symm = F ∘ V := by
      funext p i
      obtain ⟨i,hi⟩ := i
      cases i <;> rfl
    change (μ.map e.symm).map S.restrict = (ν.map e.symm).map S.restrict
    rw [Measure.map_map S.measurable_restrict e.symm.measurable,
      Measure.map_map S.measurable_restrict e.symm.measurable,hF,
      ← Measure.map_map mF mV,← Measure.map_map mF mV,h T]
  let M (S : Finset (Option I)) := P.map S.restrict
  have (S : Finset (Option I)) : IsFiniteMeasure (M S) := P.isFiniteMeasure_map _
  have hP : IsProjectiveLimit P M := fun _ ↦ rfl
  have hQ : IsProjectiveLimit Q M := fun S ↦ (hProj S).symm
  exact hP.unique hQ

/-- The single-time early branching premise and the local stochastic
restart and intertwining give the complete observed-history filter. -/
theorem actualOYRankedGiventalFilterAtRank_of_early {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hM : OYGiventalMixedStepLaw n P) (hR : ActualOYGiventalGridRestartAtRank n P)
    (hE : ActualOYGiventalEarlyBranchAtRank n) : ActualOYRankedGiventalFilterAtRank n := by
  intro t ht
  classical
  let I := Ioc (0:ℝ) t
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let T : I := ⟨t,ht,le_rfl⟩
  let A := oyGiventalObservedPast n (t := t)
  let YT := oyGiventalObservedLower n t
  let μ := oyBrownianLaw.map (fun ω ↦ (A ω,YT ω))
  let B := oyGiventalRankHiddenKernel n
  let K := B.comap (fun p : I → X ↦ p T) (measurable_pi_apply _)
  let μA := oyBrownianLaw.map A
  let ν := μA.compProd K
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (B.comap _ _))
  let _ : IsFiniteMeasure μ := oyBrownianLaw.isFiniteMeasure_map _
  let _ : IsFiniteMeasure μA := oyBrownianLaw.isFiniteMeasure_map _
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μA ⊗ₘ K))
  have mA : Measurable A := Measurable.of_eval fun s ↦ measurable_oyGiventalObservedUpper n s.property.1
  have mY : Measurable YT := measurable_oyGiventalObservedLower n ht
  change μ = ν
  apply measure_eq_of_map_finite_history
  intro S
  let U := insert T S
  have hT : T ∈ U := Finset.mem_insert_self _ _
  let k := U.card-1
  have hCard : U.card = k+1 := by dsimp [k]; have := Finset.card_pos.mpr ⟨T,hT⟩; omega
  let E : Fin (k+1) ≃o U := U.orderIsoOfFin hCard
  let g (j : Fin (k+1)) : Ioi (0:ℝ) := ⟨(E j).val.val,(E j).val.property.1⟩
  have hg : StrictMono g := E.strictMono
  have hLast : (E (Fin.last k)).val = T := by
    let j := E.symm ⟨T,hT⟩
    have hj : E j = ⟨T,hT⟩ := E.apply_symm_apply _
    apply Subtype.ext
    have hle : (T:ℝ) ≤ (E (Fin.last k)).val.val := by
      have h := E.monotone (Fin.le_last j)
      rw [hj] at h
      exact h
    exact le_antisymm (E (Fin.last k)).val.property.2 hle
  have hEnd : (g (Fin.last k)).val = t := congrArg (fun p : I ↦ p.val) hLast
  let G (p : I → X) (j : Fin (k+1)) := p (E j).val
  let F (p : (I → X) × Y) := (G p.1,p.2)
  let J := oyGiventalObservedTable n g
  let B' := B.comap (fun p : Fin (k+1) → X ↦ p (Fin.last k)) (measurable_pi_apply _)
  let _ : IsMarkovKernel B' := inferInstanceAs (IsMarkovKernel (B.comap _ _))
  have mG : Measurable G := Measurable.of_eval fun j ↦ measurable_pi_apply ((E j).val)
  have mF : Measurable F := (mG.comp measurable_fst).prodMk measurable_snd
  have hRead : G ∘ A = J := rfl
  have hGrid : μ.map F = (oyBrownianLaw.map J).compProd B' := by
    unfold μ
    rw [Measure.map_map mF (mA.prodMk mY)]
    change oyBrownianLaw.map (fun ω ↦ (J ω,YT ω)) = _
    have h := actualOYGiventalFilterAtGrid_of_early hM hR hE k g hg
    simpa only [ActualOYGiventalFilterAtGrid,hEnd,B',B,J] using h
  have hPred : ν.map F = (oyBrownianLaw.map J).compProd B' := by
    have h := map_compProd_keep_interior_of_factor μA mG K B' (fun p ↦ by
      rw [Kernel.comap_apply,Kernel.comap_apply]
      change B (p T) = B (p (E (Fin.last k)).val)
      rw [hLast])
    change ν.map F = (μA.map G).compProd B' at h
    simpa only [μA,Measure.map_map mG mA,hRead] using h
  let index (p : S) : Fin (k+1) := E.symm ⟨p.val,Finset.mem_insert_of_mem p.property⟩
  let Z (p : (Fin (k+1) → X) × Y) := (fun q : S ↦ p.1 (index q),p.2)
  have mZ : Measurable Z := (Measurable.of_eval fun j ↦ (measurable_pi_apply (index j)).comp measurable_fst).prodMk
    measurable_snd
  have hZ : Z ∘ F = fun p : (I → X) × Y ↦ (S.restrict p.1,p.2) := by
    funext p
    apply Prod.ext
    · funext j
      change p.1 (E (index j)).val = p.1 j.val
      unfold index
      rw [E.apply_symm_apply]
    · rfl
  rw [← hZ,← Measure.map_map mZ mF,← Measure.map_map mZ mF,hGrid,hPred]

/-- Any conditional law given the full history also gives the
single-time entrance identity. -/
theorem ActualOYRankedGiventalFilterAtRank.to_earlyBranch {n : ℕ}
    (h : ActualOYRankedGiventalFilterAtRank n) : ActualOYGiventalEarlyBranchAtRank n := by
  intro a ha
  let s : Ioo (0:ℝ) a := ⟨a/2,by constructor <;> linarith⟩
  refine ⟨s,?_⟩
  let I := Ioc (0:ℝ) s.val
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let A := oyGiventalObservedPast n (t := s.val)
  let Q := oyGiventalObservedLower n s.val
  let e (p : I → X) := p ⟨s.val,s.property.1,le_rfl⟩
  let B := oyGiventalRankHiddenKernel n
  let K := B.comap e (measurable_pi_apply _)
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (B.comap _ _))
  have mA : Measurable A := Measurable.of_eval fun t ↦ measurable_oyGiventalObservedUpper n t.property.1
  have mQ : Measurable Q := measurable_oyGiventalObservedLower n s.property.1
  have me : Measurable e := measurable_pi_apply _
  let T (p : (I → X) × Y) := (e p.1,p.2)
  have mT : Measurable T := (me.comp measurable_fst).prodMk measurable_snd
  have hF := h s.val s.property.1
  change oyBrownianLaw.map (fun ω ↦ (A ω,Q ω)) = (oyBrownianLaw.map A).compProd K at hF
  have hMap := congrArg (fun m ↦ m.map T) hF
  rw [Measure.map_map mT (mA.prodMk mQ),map_compProd_keep_interior_of_factor
    (oyBrownianLaw.map A) me K B (fun p ↦ Kernel.comap_apply _ _ _),
    Measure.map_map me mA] at hMap
  exact hMap

end HalfSpaceKPZ.Polymer
