module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridStep
import HalfSpaceKPZ.Probability.PrefixProductLaws
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # From a single branching observation to full ranked finite grids -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The extension of one branched state by the restarted two-row
transition, with the old hidden state discarded. -/
@[expose] def oyGiventalMixedStep (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) (T : ℝ≥0) :
    Kernel (Fin (n+2) → ℝ) (OYGiventalRows n) :=
  ((oyGiventalRankHiddenKernel n).compProd (oyGiventalEndpointStep n P T)).map Prod.snd

/-- The local adjacent-rank semigroup intertwining used by grid
induction. Only the chosen lower path kernel and rank enter. -/
@[expose] def OYGiventalMixedStepLaw (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) : Prop :=
  ∀ (T : ℝ≥0), 0 < T → ∀ x : Fin (n+2) → ℝ,
    oyGiventalMixedStep n P T x = (oyGiventalUpperTransition n T x).compProd (oyGiventalRankHiddenKernel n)

/-- Apply the mixed transition by sampling the lower path and then
reading the two terminal rows of the geometric insertion. -/
theorem oyGiventalMixedStep_apply_eq_map (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P]
    (T : ℝ≥0) (x : Fin (n+2) → ℝ) :
    oyGiventalMixedStep n P T x =
      (((oyGiventalRankHiddenKernel n x).compProd P).snd.prod brownianPathLaw).map
        (oyGiventalFiniteInsertionEndpoint n T x) := by
  let B := oyGiventalRankHiddenKernel n
  let M := oyGiventalEndpointStep n P T
  let A := oyGiventalFiniteInsertionEndpoint n T x
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel M := isMarkovKernel_oyGiventalEndpointStep n P T
  have mA : Measurable A := measurable_oyGiventalInsertionEndpoint n T x
  ext S mS
  change ((B.compProd M).map Prod.snd) x S = _
  rw [Kernel.map_apply' _ measurable_snd _ mS,Kernel.compProd_apply (measurable_snd mS),
    Measure.map_apply mA mS,Measure.prod_apply (mA mS)]
  let g (p : Fin (n+1) → C(ℝ,ℝ)) := brownianPathLaw (Prod.mk p ⁻¹' (A ⁻¹' S))
  have mg : Measurable g := (Kernel.measurable_kernel_prodMk_left (κ := Kernel.const _ brownianPathLaw)
    (mA mS))
  change (∫⁻ y, M (x,y) S ∂B x) = ∫⁻ p, g p ∂((B x).compProd P).snd
  rw [Measure.snd,lintegral_map mg measurable_snd]
  have m : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → C(ℝ,ℝ)) ↦ g p.2) :=
    mg.comp measurable_snd
  rw [Measure.lintegral_compProd m]
  apply lintegral_congr fun y ↦ ?_
  rw [oyGiventalEndpointStep_apply,Measure.map_apply mA mS,Measure.prod_apply (mA mS)]

theorem isMarkovKernel_oyGiventalUpperTransition_of_mixedStep {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (h : OYGiventalMixedStepLaw n P) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (oyGiventalUpperTransition n T) := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ := isMarkovKernel_oyGiventalEndpointStep n P T
  let _ : IsMarkovKernel (oyGiventalMixedStep n P T) := by
    unfold oyGiventalMixedStep
    exact Kernel.IsMarkovKernel.map _ measurable_snd
  constructor
  intro x
  constructor
  let _ : SFinite (oyGiventalUpperTransition n T x) := by
    rw [oyGiventalUpperTransition_apply n hT]
    infer_instance
  have h' := congrArg (fun μ : Measure (OYGiventalRows n) ↦ μ univ) (h T hT x)
  rw [Measure.compProd_apply_univ,measure_univ] at h'
  exact h'.symm

theorem map_observe_compProd_compProd {H X Y : Type*}
    [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure H) [IsFiniteMeasure μ] {r : H → X} (mr : Measurable r)
    (B : Kernel X Y) (M : Kernel (X × Y) (X × Y)) (T : Kernel X X)
    [IsMarkovKernel B] [IsMarkovKernel M] [IsMarkovKernel T]
    (h : ∀ x, ((B.compProd M).map Prod.snd) x = (T x).compProd B) :
    ((μ.compProd (B.comap r mr)).compProd
      (M.comap (fun p ↦ (r p.1,p.2)) ((mr.comp measurable_fst).prodMk measurable_snd))).map
        (fun p : (H × Y) × (X × Y) ↦ ((p.1.1,p.2.1),p.2.2)) =
      (μ.compProd (T.comap r mr)).compProd (B.comap Prod.snd measurable_snd) := by
  let V := (B.comap r mr).compProd
    (M.comap (fun p : H × Y ↦ (r p.1,p.2)) ((mr.comp measurable_fst).prodMk measurable_snd))
  let W := (T.comap r mr).compProd (B.comap (Prod.snd : H × X → X) measurable_snd)
  let A : (H × Y) × (X × Y) ≃ᵐ H × Y × (X × Y) := MeasurableEquiv.prodAssoc
  let E : (H × X) × Y ≃ᵐ H × X × Y := MeasurableEquiv.prodAssoc
  have hKernel : V.map Prod.snd = W := by
    ext a S mS
    rw [Kernel.map_apply' _ measurable_snd _ mS]
    have h₁ : V a (Prod.snd ⁻¹' S) = (B.compProd M) (r a) (Prod.snd ⁻¹' S) := by
      unfold V
      rw [Kernel.compProd_apply (measurable_snd mS),Kernel.compProd_apply (measurable_snd mS),Kernel.comap_apply]
      simp only [Kernel.comap_apply]
    have h₂ : W a S = ((T (r a)).compProd B) S := by
      unfold W
      rw [Kernel.compProd_apply mS,Measure.compProd_apply mS,Kernel.comap_apply]
      simp only [Kernel.comap_apply]
    rw [h₁,h₂,← Kernel.map_apply' _ measurable_snd _ mS,h (r a)]
  have hA : (μ.compProd (B.comap r mr) ⊗ₘ
      M.comap (fun p : H × Y ↦ (r p.1,p.2)) ((mr.comp measurable_fst).prodMk measurable_snd)).map A =
        μ.compProd V := Measure.compProd_assoc'
  have hE : ((μ.compProd (T.comap r mr)).compProd (B.comap (Prod.snd : H × X → X) measurable_snd)).map E =
      μ.compProd W := Measure.compProd_assoc'
  have hMap := Measure.compProd_map (μ := μ) (κ := V) (f := Prod.snd) measurable_snd
  rw [hKernel,← hE,← hA,Measure.map_map (measurable_id.prodMap measurable_snd) A.measurable] at hMap
  have hMap' := congrArg (fun η : Measure (H × X × Y) ↦ η.map E.symm) hMap
  rw [Measure.map_map E.symm.measurable ((measurable_id.prodMap measurable_snd).comp A.measurable),
    Measure.map_map E.symm.measurable E.measurable] at hMap'
  have hF : (E.symm ∘ ((Prod.map id Prod.snd) ∘ A)) = fun p ↦ ((p.1.1,p.2.1),p.2.2) := rfl
  rw [hF,MeasurableEquiv.symm_comp_self,Measure.map_id] at hMap'
  exact hMap'.symm

/-- Extend a filtered observation table by one genuine time step. -/
theorem oyGiventalGrid_filter_step {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hM : OYGiventalMixedStepLaw n P) (hR : ActualOYGiventalGridRestartAtRank n P)
    {k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ)) (ht : StrictMono t)
    (u : Ioi (0:ℝ)) (hu : t (Fin.last k) < u)
    (hFilter : oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedTable n t ω,
        oyGiventalObservedLower n (t (Fin.last k)).val ω)) =
      (oyBrownianLaw.map (oyGiventalObservedTable n t)).compProd
        ((oyGiventalRankHiddenKernel n).comap (fun p ↦ p (Fin.last k)) (measurable_pi_apply _))) :
    let v := Fin.snoc t u
    let T := (u.val-(t (Fin.last k)).val).toNNReal
    let η := (oyBrownianLaw.map (oyGiventalObservedTable n t)).compProd
      ((oyGiventalUpperTransition n T).comap (fun p ↦ p (Fin.last k)) (measurable_pi_apply _))
    oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedTable n v ω,oyGiventalObservedLower n u.val ω)) =
      (η.map (fun p ↦ Fin.snoc p.1 p.2)).compProd
        ((oyGiventalRankHiddenKernel n).comap (fun p ↦ p (Fin.last (k+1))) (measurable_pi_apply _)) := by
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let H := Fin (k+1) → X
  let B := oyGiventalRankHiddenKernel n
  let T := (u.val-(t (Fin.last k)).val).toNNReal
  let M := oyGiventalEndpointStep n P T
  let U := oyGiventalUpperTransition n T
  let r (p : H) := p (Fin.last k)
  let snoc (p : H × X) := Fin.snoc (α := fun _ ↦ X) p.1 p.2
  let η := (oyBrownianLaw.map (oyGiventalObservedTable n t)).compProd
    (U.comap r (measurable_pi_apply _))
  let R (ω : OYBrownianSample) := (oyGiventalObservedTable n t ω,oyGiventalObservedLower n (t (Fin.last k)).val ω)
  let S (ω : OYBrownianSample) := (oyGiventalObservedUpper n u.val ω,oyGiventalObservedLower n u.val ω)
  let F (p : (H × Y) × (X × Y)) := ((p.1.1,p.2.1),p.2.2)
  let G (p : (H × X) × Y) := (snoc p.1,p.2)
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hu)
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel M := isMarkovKernel_oyGiventalEndpointStep n P T
  let _ : IsMarkovKernel U := isMarkovKernel_oyGiventalUpperTransition_of_mixedStep hM hT
  let _ : IsFiniteMeasure (oyBrownianLaw.map (oyGiventalObservedTable n t)) := oyBrownianLaw.isFiniteMeasure_map _
  have msnoc : Measurable snoc := by
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa only [snoc,Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : H × X → X))
    · have hi : (fun p : H × X ↦ snoc p i.castSucc) = (fun z : H ↦ z i) ∘ Prod.fst := by
        funext p
        exact Fin.snoc_castSucc _ _ _
      rw [hi]
      exact (measurable_pi_apply i).comp measurable_fst
  have mF : Measurable F := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have mG : Measurable G := (msnoc.comp measurable_fst).prodMk measurable_snd
  have mR : Measurable R := (measurable_oyGiventalObservedTable n t).prodMk
    (measurable_oyGiventalObservedLower n (t (Fin.last k)).property)
  have mS : Measurable S := (measurable_oyGiventalObservedUpper n u.property).prodMk
    (measurable_oyGiventalObservedLower n u.property)
  have hRead : G ∘ F ∘ (fun ω ↦ (R ω,S ω)) = fun ω ↦
      (oyGiventalObservedTable n (Fin.snoc t u) ω,oyGiventalObservedLower n u.val ω) := by
    funext ω
    apply Prod.ext
    · funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Function.comp_apply,G,F,snoc,R,S,oyGiventalObservedTable,Fin.snoc_last]
      · simp only [Function.comp_apply,G,F,snoc,R,S,oyGiventalObservedTable,Fin.snoc_castSucc]
    · rfl
  have hFold := map_observe_compProd_compProd (oyBrownianLaw.map (oyGiventalObservedTable n t))
    (r := r) (measurable_pi_apply _) B M U (hM T hT)
  have hStep := hR k t ht u hu
  change oyBrownianLaw.map (fun ω ↦ (R ω,S ω)) = (oyBrownianLaw.map R).compProd
    (M.comap (fun p : H × Y ↦ (r p.1,p.2))
      (((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd)) at hStep
  change oyBrownianLaw.map R = _ at hFilter
  rw [hFilter] at hStep
  have hProj : (η.compProd (B.comap (Prod.snd : H × X → X) measurable_snd)).map G =
      (η.map snoc).compProd ((B.comap (fun p ↦ p (Fin.last (k+1))) (measurable_pi_apply _))) := by
    apply map_compProd_keep_interior_of_factor η msnoc
    intro p
    rw [Kernel.comap_apply,Kernel.comap_apply]
    simp only [snoc,Fin.snoc_last]
  change oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedTable n (Fin.snoc t u) ω,
    oyGiventalObservedLower n u.val ω)) = (η.map snoc).compProd
      (B.comap (fun p ↦ p (Fin.last (k+1))) (measurable_pi_apply _))
  rw [← hRead,← Measure.map_map mG (mF.comp (mR.prodMk mS)),← Measure.map_map mF (mR.prodMk mS),
    hStep,hFold,hProj]

end HalfSpaceKPZ.Polymer
