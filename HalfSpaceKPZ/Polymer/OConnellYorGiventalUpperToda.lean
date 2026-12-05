module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridFilter
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # The upper Toda density propagated along observed finite grids -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

private theorem oyGiventalUpperGridDensity_snoc (n k : ℕ) (t : Fin (k+1) → Ioi (0:ℝ))
    (u : Ioi (0:ℝ)) (α : (Fin (n+2) → ℝ) → ℝ) (x : Fin (k+1) → (Fin (n+2) → ℝ)) (y : Fin (n+2) → ℝ) :
    brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState α
      (fun j ↦ (Fin.snoc (α := fun _ ↦ Ioi (0:ℝ)) t u j).val) (Fin.snoc x y) =
      brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState α (fun j ↦ (t j).val) x *
        brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState
          (u.val-(t (Fin.last k)).val).toNNReal (x (Fin.last k)) y := by
  unfold brownianTodaHGridDensity
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_last,Fin.snoc_last,← Fin.castSucc_succ,Fin.snoc_castSucc]
  have h0 : (0 : Fin (k+2)) = (0 : Fin (k+1)).castSucc := rfl
  rw [h0,Fin.snoc_castSucc,mul_assoc]

theorem map_oyGiventalUpperGridDensity_snoc {n : ℕ} {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))}
    [IsMarkovKernel P] (hM : OYGiventalMixedStepLaw n P)
    (k : ℕ) (t : Fin (k+1) → Ioi (0:ℝ)) (ht : StrictMono t) (u : Ioi (0:ℝ)) (hu : t (Fin.last k) < u)
    (α : (Fin (n+2) → ℝ) → ℝ) (mα : Measurable α) (hα : ∀ x, 0 ≤ α x) :
    ((volume.withDensity (fun p ↦ ENNReal.ofReal (brownianTodaHGridDensity oyTodaHamiltonian
      oyTodaWhittakerGroundState α (fun j ↦ (t j).val) p))).compProd
        ((oyGiventalUpperTransition n (u.val-(t (Fin.last k)).val).toNNReal).comap
          (fun p ↦ p (Fin.last k)) (measurable_pi_apply _))).map (fun p ↦ Fin.snoc p.1 p.2) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (brownianTodaHGridDensity oyTodaHamiltonian
        oyTodaWhittakerGroundState α (fun j ↦ (Fin.snoc (α := fun _ ↦ Ioi (0:ℝ)) t u j).val) p)) := by
  let X := Fin (n+2) → ℝ
  let H := Fin (k+1) → X
  let T := (u.val-(t (Fin.last k)).val).toNNReal
  let U := oyGiventalUpperTransition n T
  let K := U.comap (fun p : H ↦ p (Fin.last k)) (measurable_pi_apply _)
  let D := brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState α (fun j ↦ (t j).val)
  let g (p : H × X) := ENNReal.ofReal
    (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T (p.1 (Fin.last k)) p.2)
  let E : H × X ≃ᵐ (Fin (k+2) → X) := (MeasurableEquiv.prodComm : H × X ≃ᵐ X × H).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) ↦ X) (Fin.last (k+1))).symm
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hu)
  let _ : IsMarkovKernel U := isMarkovKernel_oyGiventalUpperTransition_of_mixedStep hM hT
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (U.comap _ _))
  have md : Measurable (fun p : H ↦ ENNReal.ofReal (D p)) :=
    (measurable_brownianTodaHGridDensity oyTodaHamiltonian measurable_oyTodaWhittakerGroundState mα
      (fun j ↦ (t j).val) (fun _ _ hij ↦ ht hij)).ennreal_ofReal
  have mZ : Measurable (fun p : H × X ↦ (p.1 (Fin.last k),p.2)) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd
  have mg : Measurable g := ((measurable_oyGiventalUpperTransitionDensity n hT).comp mZ).ennreal_ofReal
  have hK (p : H) : K p = volume.withDensity (fun y ↦ g (p,y)) :=
    (Kernel.comap_apply _ _ _).trans (oyGiventalUpperTransition_apply n hT _)
  have hSplit := withDensity_prod_eq_compProd_of_ae_sections (volume : Measure H) (volume : Measure X)
    (fun p ↦ ENNReal.ofReal (D p)) g md mg K (ae_of_all _ hK)
  have hE (p : H × X) : E p = Fin.snoc p.1 p.2 := by
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) ↦ X) (Fin.last (k+1))).symm
      (p.2,p.1) = _
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_last']
  have hMP : MeasurePreserving E ((volume : Measure H).prod (volume : Measure X)) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+2) ↦ X) (Fin.last (k+1))).symm.comp
      Measure.measurePreserving_swap
  change ((volume.withDensity (fun p : H ↦ ENNReal.ofReal (D p))).compProd K).map
    (fun p : H × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) = _
  rw [← hSplit,show (fun p : H × X ↦ Fin.snoc p.1 p.2) = (E : H × X → (Fin (k+2) → X)) from
    (funext hE).symm]
  change Measure.map E (((volume : Measure H).prod (volume : Measure X)).withDensity
    ((fun p ↦ ENNReal.ofReal (D p)) ∘ Prod.fst * g)) = _
  rw [map_withDensity_eq_of_measurePreserving_equiv E _ _ hMP _ ((md.comp measurable_fst).mul mg)]
  congr 1
  funext p
  let v := E.symm p
  have hv : Fin.snoc v.1 v.2 = p := (hE v).symm.trans (E.apply_symm_apply p)
  change ENNReal.ofReal (D v.1)*g v = _
  conv_rhs => rw [← hv,oyGiventalUpperGridDensity_snoc]
  rw [ENNReal.ofReal_mul (brownianTodaHGridDensity_nonneg oyTodaHamiltonian (fun q ↦ (exp_pos q).le)
    (fun x ↦ oyTodaWhittakerGroundState_pos x) hα (fun j ↦ (t j).val) (fun _ _ hij ↦ ht hij) v.1)]

/-- A positive-time row law with the normalized Whittaker ground state
and an arbitrary starting-time density. -/
@[expose] def OYWhittakerTodaGridLaw (n : ℕ) (ρ : Measure (Fin (n+1) → C(Ioi (0:ℝ),ℝ))) : Prop :=
  ∃ α : ℝ → (Fin (n+1) → ℝ) → ℝ, (∀ a, Measurable (α a)) ∧ (∀ a x, 0 ≤ α a x) ∧
    ∀ (k : ℕ) (t : Fin (k+1) → Ioi (0:ℝ)), StrictMono t →
      ρ.map (oyRankedGridEval t) = volume.withDensity (fun z ↦ ENNReal.ofReal
        (brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState (α (t 0).val)
          (fun j ↦ (t j).val) z))

/-- The actual lower row has the Toda grid densities for the normalized
Whittaker function that also determines the finite-start transitions. -/
@[expose] def ActualOYWhittakerTodaLawAt (n : ℕ) : Prop :=
  OYWhittakerTodaGridLaw n (oyRankedPathLaw n 1)

/-- The narrow-wedge first-time branching law and the local
adjacent-rank transition suffice for every actual upper Whittaker h-grid. -/
theorem actualOYWhittakerTodaLawAt_succ_of_earlyBranch {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hM : OYGiventalMixedStepLaw n P) (hR : ActualOYGiventalGridRestartAtRank n P)
    (hE : ActualOYGiventalEarlyBranchAtRank n) : ActualOYWhittakerTodaLawAt (n+1) := by
  let X := Fin (n+2) → ℝ
  let μ (v : ℝ) := oyBrownianLaw.map (oyGiventalObservedUpper n v)
  let α (v : ℝ) (x : X) := ((μ v).rnDeriv volume x).toReal
  have mα (v : ℝ) : Measurable (α v) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hα (v : ℝ) (x : X) : 0 ≤ α v x := ENNReal.toReal_nonneg
  have hμ (v : Ioi (0:ℝ)) : μ v.val = volume.withDensity (fun x ↦ ENNReal.ofReal (α v.val x)) := by
    have h := (actualOYGiventalBranchAtTime_of_early hM hR hE v).2
    let _ : IsFiniteMeasure (μ v.val) := oyBrownianLaw.isFiniteMeasure_map _
    calc
      _ = volume.withDensity ((μ v.val).rnDeriv volume) := (Measure.withDensity_rnDeriv_eq _ _ h).symm
      _ = _ := by
        apply withDensity_congr_ae
        filter_upwards [Measure.rnDeriv_lt_top (μ v.val) (volume : Measure X)] with x hx
        exact (ENNReal.ofReal_toReal hx.ne).symm
  refine ⟨α,mα,hα,?_⟩
  have hGrid (k : ℕ) (t : Fin (k+1) → Ioi (0:ℝ)) (ht : StrictMono t) :
      oyBrownianLaw.map (oyGiventalObservedTable n t) = volume.withDensity (fun x ↦ ENNReal.ofReal
        (brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState (α (t 0).val)
          (fun j ↦ (t j).val) x)) := by
    induction k with
    | zero =>
      let E := (MeasurableEquiv.funUnique (Fin 1) X).symm
      have hMP : MeasurePreserving E volume volume := (volume_preserving_funUnique (Fin 1) X).symm
      have mU := measurable_oyGiventalObservedUpper n (t 0).property
      have hRead : oyGiventalObservedTable n t = E ∘ oyGiventalObservedUpper n (t 0).val := by
        funext ω i
        rw [Fin.eq_zero i]
        rfl
      rw [hRead,← Measure.map_map E.measurable mU]
      change (μ (t 0).val).map E = _
      rw [hμ (t 0),map_withDensity_eq_of_measurePreserving_equiv E _ _ hMP _ ((mα _).ennreal_ofReal)]
      congr 1
      funext p
      simp only [brownianTodaHGridDensity,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
      rfl
    | succ k ih =>
      let t₀ (j : Fin (k+1)) := t j.castSucc
      let u := t (Fin.last (k+1))
      have hu : t₀ (Fin.last k) < u := ht (Fin.castSucc_lt_last (Fin.last k))
      have hMono : StrictMono t₀ := ht.comp Fin.strictMono_castSucc
      have hEq : Fin.snoc t₀ u = t := Fin.snoc_init_self t
      have hF := actualOYGiventalFilterAtGrid_of_early hM hR hE k t₀ hMono
      have hStep := (oyGiventalGrid_filter_and_extend hM hR t₀ hMono u hu hF).2
      rw [ih t₀ hMono] at hStep
      rw [← hEq,hStep,map_oyGiventalUpperGridDensity_snoc hM k t₀ hMono u hu _ (mα _) (hα _)]
      rfl
  intro k t ht
  have mB : Measurable oyBrownianLines :=
    Measurable.of_eval fun i ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply i)
  rw [oyRankedPathLaw,Measure.map_map (measurable_oyRankedGridEval t) ((measurable_oyRankedPath (n+1) 1).comp mB)]
  exact hGrid k t ht

/-- The exact Whittaker dynamics give the ordinary Toda h-transform. -/
theorem ActualOYWhittakerTodaLawAt.to_hTransform {n : ℕ} (h : ActualOYWhittakerTodaLawAt n) :
    ActualOYRankedTodaHTransformLawAt n := by
  obtain ⟨α,mα,hα,h⟩ := h
  exact ⟨oyTodaWhittakerGroundState,α,measurable_oyTodaWhittakerGroundState,
    oyTodaWhittakerGroundState_pos,mα,hα,h⟩

/-- A convenient upper h-transform conclusion from the same two-row inputs. -/
theorem actualOYRankedTodaHTransformLawAt_succ_of_earlyBranch {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hM : OYGiventalMixedStepLaw n P) (hR : ActualOYGiventalGridRestartAtRank n P)
    (hE : ActualOYGiventalEarlyBranchAtRank n) : ActualOYRankedTodaHTransformLawAt (n+1) :=
  (actualOYWhittakerTodaLawAt_succ_of_earlyBranch hM hR hE).to_hTransform

end HalfSpaceKPZ.Polymer
