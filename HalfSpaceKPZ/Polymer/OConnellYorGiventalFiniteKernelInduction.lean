module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteKernelRestart
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit
import HalfSpaceKPZ.Probability.PrefixProductLaws

/-! # Close the induction for finite-start Toda kernels -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem measurable_upperEntrance (n : ℕ) {T : ℝ≥0} (hT : 0 < T) (x : Fin (n+2) → ℝ) :
    Measurable (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T x) := by
  let f (p : (Fin (n+2) → ℝ) × (Fin (n+2) → ℝ)) :=
    brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T p.1 p.2
  have mf : Measurable f := measurable_oyGiventalUpperTransitionDensity n hT
  change Measurable (f ∘ Prod.mk x)
  exact mf.comp measurable_prodMk_left

private theorem map_oyGiventalFiniteObserved_snoc {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hP : OYFiniteStartTodaLaw n P) (hClamp : P.map oyGiventalClampFuture = P) (hM : OYGiventalMixedStepLaw n P)
    (x : Fin (n+2) → ℝ) {k : ℕ} (t : Fin (k+1) → ℝ≥0) (ht : StrictMono t)
    (ha : 0 < t (Fin.last k)) {u : ℝ≥0} (hu : t (Fin.last k) < u)
    (μ : Measure (Fin (k+1) → Fin (n+2) → ℝ)) [IsFiniteMeasure μ]
    (h : (oyGiventalFiniteDriverLaw n P x).map (oyGiventalFiniteObserved n x t) =
      μ.compProd ((oyGiventalRankHiddenKernel n).comap (fun z ↦ z (Fin.last k)) (measurable_pi_apply _))) :
    (oyGiventalFiniteDriverLaw n P x).map (oyGiventalFiniteObserved n x (Fin.snoc t u)) =
      (((μ.compProd ((oyGiventalUpperTransition n (u-t (Fin.last k))).comap
        (fun z ↦ z (Fin.last k)) (measurable_pi_apply _))).map (fun q ↦ Fin.snoc q.1 q.2))).compProd
        ((oyGiventalRankHiddenKernel n).comap (fun z ↦ z (Fin.last (k+1))) (measurable_pi_apply _)) := by
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let H := Fin (k+1) → X
  let B := oyGiventalRankHiddenKernel n
  let T := u-t (Fin.last k)
  let M := oyGiventalEndpointStep n P T
  let U := oyGiventalUpperTransition n T
  let r (p : H) := p (Fin.last k)
  let snoc (p : H × X) := Fin.snoc (α := fun _ ↦ X) p.1 p.2
  let η := μ.compProd (U.comap r (measurable_pi_apply _))
  let ρ := oyGiventalFiniteDriverLaw n P x
  let R := oyGiventalFiniteObserved n x t
  let S := oyGiventalFiniteInsertionEndpoint n u x
  let F (p : (H × Y) × (X × Y)) := ((p.1.1,p.2.1),p.2.2)
  let G (p : (H × X) × Y) := (snoc p.1,p.2)
  have hT : 0 < T := tsub_pos_of_lt hu
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel M := isMarkovKernel_oyGiventalEndpointStep n P T
  let _ : IsMarkovKernel U := isMarkovKernel_oyGiventalUpperTransition_of_mixedStep hM hT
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
  have mR := measurable_oyGiventalFiniteObserved n x t
  have mS : Measurable S := measurable_oyGiventalInsertionEndpoint n u x
  have hRead : G ∘ F ∘ (fun p ↦ (R p,S p)) = oyGiventalFiniteObserved n x (Fin.snoc t u) := by
    funext p
    apply Prod.ext
    · funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Function.comp_apply,G,F,snoc,R,S,oyGiventalFiniteObserved,Fin.snoc_last]
        rfl
      · simp only [Function.comp_apply,G,F,snoc,R,S,oyGiventalFiniteObserved,Fin.snoc_castSucc]
    · simp only [Function.comp_apply,G,F,S,oyGiventalFiniteObserved,Fin.snoc_last]
      rfl
  have hFold := map_observe_compProd_compProd μ (r := r) (measurable_pi_apply _) B M U (hM T hT)
  have hStep := oyGiventalFiniteDriverLaw_restart hP hClamp x t ht ha hu
  change ρ.map (fun p ↦ (R p,S p)) = (ρ.map R).compProd
    (M.comap (fun p : H × Y ↦ (r p.1,p.2)) (((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk
      measurable_snd)) at hStep
  change ρ.map R = _ at h
  rw [h] at hStep
  have hProj : (η.compProd (B.comap (Prod.snd : H × X → X) measurable_snd)).map G =
      (η.map snoc).compProd ((B.comap (fun p ↦ p (Fin.last (k+1))) (measurable_pi_apply _))) := by
    apply map_compProd_keep_interior_of_factor η msnoc
    intro p
    rw [Kernel.comap_apply,Kernel.comap_apply]
    simp only [snoc,Fin.snoc_last]
  change ρ.map (oyGiventalFiniteObserved n x (Fin.snoc t u)) = (η.map snoc).compProd
    (B.comap (fun p ↦ p (Fin.last (k+1))) (measurable_pi_apply _))
  rw [← hRead,← Measure.map_map mG (mF.comp (mR.prodMk mS)),← Measure.map_map mF (mR.prodMk mS),
    hStep,hFold,hProj]

set_option maxHeartbeats 850000 in
private theorem finiteUpperJointGrid {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hP : OYFiniteStartTodaLaw n P) (hClamp : P.map oyGiventalClampFuture = P) (hM : OYGiventalMixedStepLaw n P)
    (x : Fin (n+2) → ℝ) (k : ℕ) (t : Fin (k+1) → ℝ≥0) (h₀ : 0 < t 0) (ht : StrictMono t) :
    (oyGiventalFiniteDriverLaw n P x).map (oyGiventalFiniteObserved n x t) =
      (volume.withDensity (fun z ↦ ENNReal.ofReal (brownianTodaHGridDensity oyTodaHamiltonian
        oyTodaWhittakerGroundState (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) x)
        (fun j ↦ (t j:ℝ)) z))).compProd ((oyGiventalRankHiddenKernel n).comap
          (fun z ↦ z (Fin.last k)) (measurable_pi_apply _)) := by
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let B := oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  induction k with
  | zero =>
    let E := (MeasurableEquiv.funUnique (Fin 1) X).symm
    let F (p : X × Y) := (E p.1,p.2)
    let S := oyGiventalFiniteInsertionEndpoint n (t 0) x
    have mF : Measurable F := (E.measurable.comp measurable_fst).prodMk measurable_snd
    have mS : Measurable S := measurable_oyGiventalInsertionEndpoint n (t 0) x
    have hRead : oyGiventalFiniteObserved n x t = F ∘ S := by
      funext p
      apply Prod.ext
      · funext j
        rw [Fin.eq_zero j]
        rfl
      · rfl
    rw [hRead,← Measure.map_map mF mS,oyGiventalFiniteDriverLaw,
      ← oyGiventalMixedStep_apply_eq_map n P (t 0) x,hM (t 0) h₀ x]
    let U := oyGiventalUpperTransition n (t 0)
    let _ : IsMarkovKernel U := isMarkovKernel_oyGiventalUpperTransition_of_mixedStep hM h₀
    have hMap := map_compProd_keep_interior_of_factor (U x) E.measurable B
      (B.comap (fun z : Fin 1 → X ↦ z (Fin.last 0)) (measurable_pi_apply _))
      (fun p ↦ by rw [Kernel.comap_apply]; rfl)
    change ((U x).compProd B).map F = _
    rw [hMap]
    congr 1
    have hMP : MeasurePreserving E volume volume := (volume_preserving_funUnique (Fin 1) X).symm
    have mα := measurable_upperEntrance n h₀ x
    rw [oyGiventalUpperTransition_apply n h₀,map_withDensity_eq_of_measurePreserving_equiv E _ _ hMP _ mα.ennreal_ofReal]
    congr 1
    funext p
    simp only [brownianTodaHGridDensity,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    rfl
  | succ k ih =>
    let t₀ (j : Fin (k+1)) := t j.castSucc
    let u := t (Fin.last (k+1))
    have hMono : StrictMono t₀ := ht.comp Fin.strictMono_castSucc
    have h₀' : 0 < t₀ 0 := h₀
    have hEnd : t₀ (Fin.last k) < u := ht (Fin.castSucc_lt_last (Fin.last k))
    have hSnoc : Fin.snoc t₀ u = t := Fin.snoc_init_self t
    let α := brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t₀ 0) x
    let μ := (volume.withDensity fun z ↦ ENNReal.ofReal (brownianTodaHGridDensity oyTodaHamiltonian
      oyTodaWhittakerGroundState α (fun j ↦ (t₀ j:ℝ)) z))
    have hFilter := ih t₀ h₀' hMono
    let _ : IsFiniteMeasure μ := by
      have hProj := congrArg (fun m : Measure ((Fin (k+1) → X) × Y) ↦ m.fst) hFilter
      rw [Measure.fst_compProd] at hProj
      rw [show μ = ((oyGiventalFiniteDriverLaw n P x).map (oyGiventalFiniteObserved n x t₀)).fst from hProj.symm]
      infer_instance
    have hPos (j : Fin (k+1)) : 0 < t₀ j := h₀'.trans_le (hMono.monotone (Fin.zero_le j))
    have hu : 0 < u := (hPos (Fin.last k)).trans hEnd
    have hJoint := map_oyGiventalFiniteObserved_snoc hP hClamp hM x t₀ hMono (hPos (Fin.last k)) hEnd μ hFilter
    let s (j : Fin (k+1)) : Ioi (0:ℝ) := ⟨t₀ j,show (0:ℝ)<(t₀ j:ℝ) from hPos j⟩
    let v : Ioi (0:ℝ) := ⟨u,show (0:ℝ)<(u:ℝ) from hu⟩
    have hs : StrictMono s := fun _ _ hij ↦ hMono hij
    have hv : s (Fin.last k) < v := hEnd
    have mα : Measurable α := measurable_upperEntrance n h₀' x
    have hα (y : X) : 0 ≤ α y := mul_nonneg (div_nonneg (oyTodaWhittakerGroundState_pos _).le
      (oyTodaWhittakerGroundState_pos _).le) (brownianTodaTransitionDensity_pos h₀' _ (fun q ↦ (exp_pos q).le) _ _).le
    have hDiff : (v.val-(s (Fin.last k)).val).toNNReal = u-t₀ (Fin.last k) := by
      rw [← NNReal.coe_sub hEnd.le,Real.toNNReal_coe]
    have hDens := map_oyGiventalUpperGridDensity_snoc hM k s hs v hv α mα hα
    rw [hDiff] at hDens
    rw [← hSnoc,hJoint,hDens]
    congr 2
    funext z
    have hRead (j : Fin (k+2)) : (Fin.snoc (α := fun _ ↦ Ioi (0:ℝ)) s v j).val =
        (Fin.snoc (α := fun _ ↦ ℝ≥0) t₀ u j:ℝ) := by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last,v]
      · simp only [Fin.snoc_castSucc,s]
    simp only [hRead,α,Fin.snoc_apply_zero]

/-- The mixed semigroup and the exact lower finite-start law realize an
upper finite-start Toda kernel, by geometric insertion. -/
theorem oyFiniteStartTodaLaw_succ_of_mixedStep {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hP : OYFiniteStartTodaLaw n P) (hClamp : P.map oyGiventalClampFuture = P) (hM : OYGiventalMixedStepLaw n P) :
    OYFiniteStartTodaLaw (n+1) (oyGiventalFiniteUpperKernel n P) := by
  intro x
  refine ⟨ae_oyGiventalFiniteUpperKernel_start n P x,?_⟩
  intro k t h₀ ht
  let ρ := oyGiventalFiniteDriverLaw n P x
  let E := oyFiniteStartGridEval (n := n+1) t
  let F := oyGiventalFiniteInsertionPath n x
  let R := oyGiventalFiniteObserved n x t
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel n) := isMarkovKernel_oyGiventalRankHiddenKernel n
  have mE := measurable_oyFiniteStartGridEval (n+1) t
  have mF : Measurable F := (measurable_oyGiventalFiniteInsertionPath n).comp measurable_prodMk_left
  have mR := measurable_oyGiventalFiniteObserved n x t
  have h := finiteUpperJointGrid hP hClamp hM x k t h₀ ht
  have hObs := congrArg (fun μ : Measure ((Fin (k+1) → Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)) ↦ μ.fst) h
  rw [Measure.fst_compProd] at hObs
  change (oyGiventalFiniteUpperKernel n P x).map E = _
  rw [oyGiventalFiniteUpperKernel_apply,Measure.map_map mE mF]
  change ρ.map (Prod.fst ∘ R) = _
  rw [← Measure.map_map measurable_fst mR]
  exact hObs

end HalfSpaceKPZ.Polymer
