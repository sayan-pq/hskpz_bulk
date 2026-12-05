module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankKernel
public import HalfSpaceKPZ.Polymer.MatsumotoYorQuasiInvariance
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # The full ranked history filter in two lines -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The history of the upper row up to a positive time. -/
@[expose] def oyGiventalObservedPast (n : ℕ) {t : ℝ} (ω : OYBrownianSample)
    (s : Ioc (0:ℝ) t) (i : Fin (n+2)) : ℝ :=
  oyRankedLogPartition (n+1) 1 (oyBrownianLines ω) i s.val

/-- The current lower row using the same inputs before the last line
has been inserted. -/
@[expose] def oyGiventalObservedLower (n : ℕ) (t : ℝ) (ω : OYBrownianSample) (i : Fin (n+1)) : ℝ :=
  oyRankedLogPartition n 1 (fun j ↦ oyBrownianLines ω (j+1)) i t

/-- Filtering one rank of the actual OY triangle through the full
observable history, with the other lower ranks integrated out. -/
@[expose] def ActualOYRankedGiventalFilterAtRank (n : ℕ) : Prop :=
  ∀ (t : ℝ) (ht : 0 < t),
    let endpoint (p : Ioc (0:ℝ) t → Fin (n+2) → ℝ) := p ⟨t,ht,le_rfl⟩
    oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedPast n ω,oyGiventalObservedLower n t ω)) =
      (oyBrownianLaw.map (oyGiventalObservedPast n)).compProd
        ((oyGiventalRankHiddenKernel n).comap endpoint (measurable_pi_apply _))

theorem map_prod_compProd_of_centered_sections {C D Z X Y : Type*}
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure C) (ν : Measure D) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Kernel D Z) (L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (F : C × D → X) (G : C × Z → Y) (mF : Measurable F) (mG : Measurable G)
    (h : ∀ c d, (K d).map (fun z ↦ G (c,z)) = L (F (c,d))) :
    (μ.prod (ν.compProd K)).map (fun p ↦ (F (p.1,p.2.1),G (p.1,p.2.2))) =
      ((μ.prod ν).map F).compProd L := by
  let H (p : C × (D × Z)) := (F (p.1,p.2.1),G (p.1,p.2.2))
  have mH : Measurable H := (mF.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (mG.comp (measurable_fst.prodMk measurable_snd.snd))
  ext S mS
  have mL : Measurable (fun x ↦ L x (Prod.mk x ⁻¹' S)) := Kernel.measurable_kernel_prodMk_left mS
  change (μ.prod (ν.compProd K)).map H S = _
  rw [Measure.map_apply mH mS,Measure.prod_apply (mH mS),Measure.compProd_apply mS,
    lintegral_map mL mF]
  let f (p : C × D) := L (F p) (Prod.mk (F p) ⁻¹' S)
  have mf : Measurable f := mL.comp mF
  change _ = ∫⁻ p, f p ∂μ.prod ν
  rw [lintegral_prod _ mf.aemeasurable]
  apply lintegral_congr
  intro c
  rw [Measure.compProd_apply (measurable_prodMk_left (mH mS))]
  apply lintegral_congr
  intro d
  have mGc : Measurable (fun z ↦ G (c,z)) := mG.comp measurable_prodMk_left
  change _ = (L (F (c,d))) (Prod.mk (F (c,d)) ⁻¹' S)
  rw [← h c d,Measure.map_apply mGc (measurable_prodMk_left mS)]
  rfl

/-- The visible two-line configuration from its physical centre and
its signed half-gap. -/
@[expose] def oyGiventalTwoLineRow (c x : ℝ) : Fin 2 → ℝ := ![c+x,c-x]

private theorem oyGiventalRankLink_twoLine (c x v : ℝ) :
    oyGiventalRankLink (oyGiventalTwoLineRow c x) (fun _ : Fin 1 ↦ c+v) = oyRankTwoHiddenWeight x v := by
  change exp (-whittakerGiventalLogEnergy (oyGiventalTwoLineRow c x) (fun _ : Fin 1 ↦ c+v)) = _
  unfold whittakerGiventalLogEnergy
  rw [Fin.sum_univ_one]
  change exp (-(exp ((c+v)-(c+x))+exp ((c-x)-(c+v)))) = exp (-(exp (v-x)+exp (-v-x)))
  rw [show (c+v)-(c+x) = v-x by ring,show (c-x)-(c+v) = -v-x by ring]

/-- The two-line Whittaker ground state depends only on its half-gap. -/
theorem oyTodaWhittakerGroundState_twoLineRow (c x : ℝ) :
    oyTodaWhittakerGroundState (oyGiventalTwoLineRow c x) = oyRankTwoHiddenGroundState x := by
  let E := (MeasurableEquiv.addLeft c).trans (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hE : MeasurePreserving E volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm.comp (measurePreserving_add_left (volume : Measure ℝ) c)
  rw [← oyTodaWhittakerGroundState_rankStep (oyGiventalTwoLineRow c x)]
  simp only [oyTodaWhittakerGroundState_rankOne,mul_one]
  rw [← hE.integral_comp E.measurableEmbedding]
  unfold oyRankTwoHiddenGroundState
  apply integral_congr_ae
  exact ae_of_all _ (oyGiventalRankLink_twoLine c x)

/-- The two-line Whittaker branching kernel is the hidden half-gap
kernel shifted by the visible centre. -/
theorem map_oyRankTwoHiddenKernel_eq_givental (c x : ℝ) :
    (oyRankTwoHiddenKernel x).map (fun v (_ : Fin 1) ↦ c+v) =
      oyGiventalRankHiddenKernel 0 (oyGiventalTwoLineRow c x) := by
  let E := (MeasurableEquiv.addLeft c).trans (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hE : MeasurePreserving E volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm.comp (measurePreserving_add_left (volume : Measure ℝ) c)
  have hΨ := oyTodaWhittakerGroundState_twoLineRow c x
  have mG : Measurable oyRankTwoHiddenENNWeight := by
    unfold oyRankTwoHiddenENNWeight oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
    fun_prop
  have hMass : weightedSectionMass volume oyRankTwoHiddenENNWeight x =
      ENNReal.ofReal (oyRankTwoHiddenGroundState x) := by
    unfold weightedSectionMass oyRankTwoHiddenGroundState
    change (∫⁻ y, ENNReal.ofReal (oyRankTwoHiddenWeight x y)) = _
    have hNonneg (v : ℝ) : 0 ≤ oyRankTwoHiddenWeight x v := (exp_pos _).le
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_oyRankTwoHiddenWeight x) (ae_of_all _ hNonneg)).symm
  have m : Measurable (fun v ↦ (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹*oyRankTwoHiddenENNWeight (x,v)) :=
    measurable_const.mul (mG.comp measurable_prodMk_left)
  change (oyRankTwoHiddenKernel x).map E = _
  rw [oyRankTwoHiddenKernel,normalizedWeightedSectionKernel_apply _ mG,hMass,
    map_withDensity_eq_of_measurePreserving_equiv E _ _ hE _ m,oyGiventalRankHiddenKernel_apply,hΨ]
  congr 1
  funext y
  simp only [Function.comp_apply,oyTodaWhittakerGroundState_rankOne,mul_one]
  have hLink : oyGiventalRankLink (oyGiventalTwoLineRow c x) y = oyRankTwoHiddenWeight x (E.symm y) := by
    have hy : (fun _ : Fin 1 ↦ c+E.symm y) = y := E.apply_symm_apply y
    rw [← oyGiventalRankLink_twoLine c x (E.symm y),hy]
  rw [hLink,ENNReal.ofReal_div_of_pos (oyRankTwoHiddenGroundState_pos x),div_eq_mul_inv,mul_comm]
  rfl

theorem measurable_oyRankTwoDriverPaths : Measurable oyRankTwoDriverPaths :=
  (measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference).comp
    ((measurable_fst.comp (measurable_pi_apply 0)).prodMk (measurable_fst.comp (measurable_pi_apply 1)))

/-- In two lines, the normalized Whittaker branching law is the full
ranked-history filter of the actual OY polymer. -/
theorem actualOYRankedGiventalFilter_rankTwo : ActualOYRankedGiventalFilterAtRank 0 := by
  intro t ht
  let S := Ioc (0:ℝ) t
  let C := C(ℝ≥0,ℝ)
  let P (p : C) := (matsumotoYorVisiblePast (t := t) p,p t.toNNReal)
  let F (p : C × (S → ℝ)) (s : S) := oyGiventalTwoLineRow (matsumotoYorHalfPath p.1 s.val.toNNReal) (p.2 s)
  let G (p : C × ℝ) (_ : Fin 1) := matsumotoYorHalfPath p.1 t.toNNReal+p.2
  let Q (p : C × C) := (p.1,P (matsumotoYorHalfPath p.2))
  let H (p : C × ((S → ℝ) × ℝ)) := (F (p.1,p.2.1),G (p.1,p.2.2))
  let e (p : S → ℝ) := p ⟨t,ht,le_rfl⟩
  let E (p : S → Fin 2 → ℝ) := p ⟨t,ht,le_rfl⟩
  let K := oyRankTwoHiddenKernel.comap e (measurable_pi_apply _)
  let L := (oyGiventalRankHiddenKernel 0).comap E (measurable_pi_apply _)
  let ν := matsumotoYorBrownianLaw.map (matsumotoYorVisiblePast (t := t))
  have mP : Measurable P := (measurable_matsumotoYorVisiblePast t).prodMk (ContinuousMap.measurable_eval _)
  have mF : Measurable F := by
    apply Measurable.of_eval
    intro s
    apply Measurable.of_eval
    intro i
    have mC : Measurable (fun p : C × (S → ℝ) ↦ matsumotoYorHalfPath p.1 s.val.toNNReal) :=
      (ContinuousMap.measurable_eval _).comp (measurable_matsumotoYorHalfPath.comp measurable_fst)
    have mX : Measurable (fun p : C × (S → ℝ) ↦ p.2 s) := (measurable_pi_apply s).comp measurable_snd
    fin_cases i
    · exact mC.add mX
    · exact mC.sub mX
  have mG : Measurable G := Measurable.of_eval fun _ ↦
    ((ContinuousMap.measurable_eval _).comp (measurable_matsumotoYorHalfPath.comp measurable_fst)).add measurable_snd
  have mQ : Measurable Q := measurable_fst.prodMk (mP.comp (measurable_matsumotoYorHalfPath.comp measurable_snd))
  have mH : Measurable H := (mF.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (mG.comp (measurable_fst.prodMk measurable_snd.snd))
  have hJoint : (fun ω ↦ (oyGiventalObservedPast 0 (t := t) ω,oyGiventalObservedLower 0 t ω)) =ᵐ[oyBrownianLaw]
      H ∘ Q ∘ oyRankTwoDriverPaths := by
    filter_upwards [ae_matsumotoYorOYDriver_past_eq t ht,ae_oyRankTwoDriverPaths_eq_coordinates] with ω h₁ h₂
    have hHalf (p : C) (s : ℝ≥0) : matsumotoYorHalfPath p s = p s/√2 := by
      simp only [matsumotoYorHalfPath,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    have hCenter (s : ℝ) (hs : 0 ≤ s) :
        (oyBrownianLines ω 0 s+oyBrownianLines ω 1 s)/2 =
          matsumotoYorHalfPath (oyRankTwoDriverPaths ω).1 s.toNNReal := by
      rw [hHalf]
      have h := (h₂ s.toNNReal).1
      rwa [Real.coe_toNNReal s hs] at h
    have hPair : oyRankTwoVisiblePast (t := t) ω = matsumotoYorVisiblePast (matsumotoYorOYDriver ω) :=
      congrArg Prod.fst h₁
    have hHidden : oyRankTwoHiddenCoordinate t ω = matsumotoYorOYDriver ω t.toNNReal := congrArg Prod.snd h₁
    apply Prod.ext
    · funext s i
      have hC := (oyRankedLogPartition_rankTwo_centre_gap (oyBrownianLines ω)
        (twoSidedBrownianPath_zero _) (twoSidedBrownianPath_zero _) s.property.1).1
      rw [hCenter s.val s.property.1.le] at hC
      have hX := congrFun hPair s
      change (oyRankedLogPartition 1 1 (oyBrownianLines ω) 0 s.val-
        oyRankedLogPartition 1 1 (oyBrownianLines ω) 1 s.val)/2 =
          matsumotoYorVisiblePast (matsumotoYorOYDriver ω) s at hX
      fin_cases i
      · change oyRankedLogPartition 1 1 (oyBrownianLines ω) 0 s.val =
          matsumotoYorHalfPath (oyRankTwoDriverPaths ω).1 s.val.toNNReal+
            matsumotoYorVisiblePast (matsumotoYorOYDriver ω) s
        linarith
      · change oyRankedLogPartition 1 1 (oyBrownianLines ω) 1 s.val =
          matsumotoYorHalfPath (oyRankTwoDriverPaths ω).1 s.val.toNNReal-
            matsumotoYorVisiblePast (matsumotoYorOYDriver ω) s
        linarith
    · funext i
      have hi : i = (0:Fin 1) := Fin.eq_zero i
      subst i
      let f' (k : ℕ) := oyBrownianLines ω (k+1)
      change oyRankedLogPartition 0 1 f' 0 t = matsumotoYorHalfPath (oyRankTwoDriverPaths ω).1 t.toNNReal+
        matsumotoYorOYDriver ω t.toNNReal
      have hf : f' 0 0 = 0 := twoSidedBrownianPath_zero _
      rw [oyRankedLogPartition_top 0 1 f' ht.le,oyPartition_zero,log_exp,hf,sub_zero,one_mul,
        ← hCenter t ht.le,← hHidden,oyRankTwoHiddenCoordinate]
      change oyBrownianLines ω 1 t = _
      ring
  have hQ : ((brownianPathLaw.prod brownianPathLaw).map Q) =
      brownianPathLaw.prod (ν.compProd K) := by
    change (brownianPathLaw.prod brownianPathLaw).map (Prod.map id (P ∘ matsumotoYorHalfPath)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (mP.comp measurable_matsumotoYorHalfPath),Measure.map_id,
      ← Measure.map_map mP measurable_matsumotoYorHalfPath,← matsumotoYorBrownianLaw]
    exact congrArg (Measure.prod brownianPathLaw)
      (matsumotoYorFullPastFilterLaw_of_adaptedQuasiInvariance matsumotoYorAdaptedQuasiInvariance t ht)
  let _ := isMarkovKernel_oyRankTwoHiddenKernel
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (oyRankTwoHiddenKernel.comap e _))
  let _ : IsMarkovKernel L := inferInstanceAs (IsMarkovKernel ((oyGiventalRankHiddenKernel 0).comap E _))
  let _ : IsFiniteMeasure ν := matsumotoYorBrownianLaw.isFiniteMeasure_map _
  have hSec (c : C) (d : S → ℝ) : (K d).map (fun z ↦ G (c,z)) = L (F (c,d)) := by
    change ((oyRankTwoHiddenKernel.comap e _) d).map _ = ((oyGiventalRankHiddenKernel 0).comap E _) (F (c,d))
    rw [Kernel.comap_apply,Kernel.comap_apply]
    exact map_oyRankTwoHiddenKernel_eq_givental (matsumotoYorHalfPath c t.toNNReal) (e d)
  have hLaw : oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedPast 0 (t := t) ω,oyGiventalObservedLower 0 t ω)) =
      ((brownianPathLaw.prod ν).map F).compProd L := by
    rw [Measure.map_congr hJoint,← Measure.map_map mH (mQ.comp measurable_oyRankTwoDriverPaths),
      ← Measure.map_map mQ measurable_oyRankTwoDriverPaths,map_oyBrownianLaw_rankTwoDriverPaths,hQ]
    exact map_prod_compProd_of_centered_sections brownianPathLaw ν K L F G mF mG hSec
  have hUpper : oyBrownianLaw.map (oyGiventalObservedPast 0 (t := t)) = (brownianPathLaw.prod ν).map F := by
    have h := congrArg Measure.fst hLaw
    rw [Measure.fst_compProd] at h
    have mJ : AEMeasurable (fun ω ↦ (oyGiventalObservedPast 0 (t := t) ω,oyGiventalObservedLower 0 t ω)) oyBrownianLaw :=
      ((mH.comp (mQ.comp measurable_oyRankTwoDriverPaths)).aemeasurable).congr hJoint.symm
    change (oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedPast 0 (t := t) ω,oyGiventalObservedLower 0 t ω))).map Prod.fst = _ at h
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mJ] at h
    exact h
  rw [hUpper]
  exact hLaw

end HalfSpaceKPZ.Polymer
