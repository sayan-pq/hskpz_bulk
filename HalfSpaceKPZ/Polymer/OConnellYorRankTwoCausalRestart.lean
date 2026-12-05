module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoStoppedFilter
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalCausalRestart

/-! # The actual two-line lower path restarted from a finite state -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Interval

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

private theorem oyRankTwoCarrierEntrance_stop {T U : ℝ≥0} (hU : U ≤ T) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoCarrierEntrance U (matsumotoYorStop T p) = oyRankTwoCarrierEntrance U p := by
  have hAt {t : ℝ≥0} (ht : t ≤ T) : matsumotoYorStop T p t = p t := by
    change p (min t T) = p t
    rw [min_eq_left ht]
  have hI : (∫ s in (0:ℝ)..(U:ℝ), exp (2*(matsumotoYorStop T p s.toNNReal/√2))) =
      ∫ s in (0:ℝ)..(U:ℝ), exp (2*(p s.toNNReal/√2)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le U.coe_nonneg] at hs
    change exp (2*(matsumotoYorStop T p s.toNNReal/√2)) = exp (2*(p s.toNNReal/√2))
    rw [hAt ((Real.toNNReal_mono hs.2).trans (by simpa only [Real.toNNReal_coe] using hU))]
  unfold oyRankTwoCarrierEntrance
  simp only [hI,Real.toNNReal_coe,hAt hU]

private theorem map_brownianPairLaw_stop_shift (T : ℝ≥0) :
    let P := brownianPathLaw
    let stop := Prod.map (matsumotoYorStop T) (matsumotoYorStop T)
    let shift := Prod.map (shiftedBrownianPath T) (shiftedBrownianPath T)
    (P.prod P).map (fun q ↦ (stop q,shift q)) = ((P.prod P).map stop).prod (P.prod P) := by
  intro P stop shift
  let Ω := C(ℝ≥0,ℝ)
  let S := P.map (matsumotoYorStop T)
  let F (p : Ω) := (matsumotoYorStop T p,shiftedBrownianPath T p)
  let J (p : (Ω × Ω) × (Ω × Ω)) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have mF : Measurable F := (measurable_matsumotoYorStop T).prodMk (measurable_shiftedBrownianPath T)
  have hJ : MeasurePreserving J ((S.prod P).prod (S.prod P)) ((S.prod S).prod (P.prod P)) := by
    have hs : MeasurePreserving (Prod.swap : Ω × Ω → Ω × Ω) (P.prod S) (S.prod P) :=
      Measure.measurePreserving_swap
    have h₁ := measurePreserving_prodAssoc S P (S.prod P)
    have h₂ := (MeasurePreserving.id S).prod (measurePreserving_prodAssoc P S P).symm
    have h₃ := (MeasurePreserving.id S).prod (hs.prod (MeasurePreserving.id P))
    have h₄ := (MeasurePreserving.id S).prod (measurePreserving_prodAssoc S P P)
    have h₅ := (measurePreserving_prodAssoc S S (P.prod P)).symm
    exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
  change (P.prod P).map (J ∘ Prod.map F F) = _
  rw [←Measure.map_map hJ.measurable (mF.prodMap mF),←Measure.map_prod_map _ _ mF mF,
    show P.map F = S.prod P from map_brownianPathLaw_stop_shift T, hJ.map_eq,
    show stop = Prod.map (matsumotoYorStop T) (matsumotoYorStop T) from rfl,
    ←Measure.map_prod_map _ _ (measurable_matsumotoYorStop T) (measurable_matsumotoYorStop T)]

private theorem oyRankTwoPast_stop {a : ℝ} (ha : 0 < a) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :
    oyGiventalLowerPast (n := 1) ha
        (oyRankTwoEntrancePaths (matsumotoYorStop a.toNNReal p.1,matsumotoYorStop a.toNNReal p.2)) =
      oyGiventalLowerPast (n := 1) ha (oyRankTwoEntrancePaths p) := by
  funext i
  ext s
  let U := (min a s.val).toNNReal
  have hU : U ≤ a.toNNReal := Real.toNNReal_mono (min_le_left _ _)
  change oyRankTwoRow ((√2)⁻¹*matsumotoYorStop a.toNNReal p.1 U)
      (oyRankTwoCarrierEntrance U (matsumotoYorStop a.toNNReal p.2)).1 i =
    oyRankTwoRow ((√2)⁻¹*p.1 U) (oyRankTwoCarrierEntrance U p.2).1 i
  rw [oyRankTwoCarrierEntrance_stop hU]
  change oyRankTwoRow ((√2)⁻¹*p.1 (min U a.toNNReal)) _ i = _
  rw [min_eq_left hU]

private theorem oyRankTwoEntranceLower_stop (T : ℝ≥0) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :
    oyRankTwoEntranceLower T (matsumotoYorStop T p.1,matsumotoYorStop T p.2) =
      oyRankTwoEntranceLower T p := by
  funext i
  change (√2)⁻¹*p.1 (min T T)+p.2 (min T T)/√2 = _
  rw [min_self]
  rfl

private theorem oyRankTwoEntrance_future {a : ℝ} (ha : 0 < a)
    (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :
    let T := a.toNNReal
    let P := oyRankTwoEntrancePaths p
    let z (i : Fin 2) := oyGiventalLowerPast (n := 1) ha P i ⟨a,ha⟩
    oyGiventalLowerFuture (n := 1) ha P =
      oyRankTwoFinitePathFromRows (z,oyRankTwoEntranceLower T p)
        (shiftedBrownianPath T p.1,shiftedBrownianPath T p.2) := by
  intro T P z
  let c := (√2)⁻¹*p.1 T
  let x := (oyRankTwoCarrierEntrance T p.2).1
  let v := (oyRankTwoCarrierEntrance T p.2).2
  have hA : (T:ℝ) = a := Real.coe_toNNReal _ ha.le
  have hT : 0 < T := Real.toNNReal_pos.mpr ha
  have hZ : z = oyRankTwoRow c x := by
    funext i
    change oyRankTwoRow ((√2)⁻¹*p.1 (min a a).toNNReal)
      (oyRankTwoCarrierEntrance (min a a).toNNReal p.2).1 i = _
    rw [min_self]
  have hC : brownianTodaRankTwoCenter z = c := by
    rw [hZ]
    exact congrArg Prod.fst (oyRankTwoRowEquiv.symm_apply_apply (c,x))
  have hX : brownianTodaRankTwoRelative z = x := by
    rw [hZ]
    exact congrArg Prod.snd (oyRankTwoRowEquiv.symm_apply_apply (c,x))
  have hV : oyRankTwoEntranceLower T p 0-brownianTodaRankTwoCenter z = v := by
    rw [hC]
    change c+p.2 T/√2-c = p.2 (T:ℝ).toNNReal/√2
    rw [Real.toNNReal_coe]
    ring
  funext i
  ext t
  have hTime : (a+max 0 t).toNNReal = T+t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,hA,Real.coe_toNNReal _ (add_nonneg ha.le (le_max_left _ _)),Real.coe_toNNReal']
    simp only [max_comm]
  change oyRankTwoRow ((√2)⁻¹*p.1 (a+max 0 t).toNNReal)
      (oyRankTwoCarrierEntrance (a+max 0 t).toNNReal p.2).1 i =
    oyRankTwoRow (brownianTodaRankTwoCenter z+(√2)⁻¹*shiftedBrownianPath T p.1 t.toNNReal)
      (oyRankTwoCarrierStep t.toNNReal (brownianTodaRankTwoRelative z)
        (oyRankTwoEntranceLower T p 0-brownianTodaRankTwoCenter z) (shiftedBrownianPath T p.2)).1 i
  rw [hTime,oyRankTwoCarrierEntrance_add hT,hV,hC,hX]
  congr 2
  change (√2)⁻¹*p.1 (T+t.toNNReal) = (√2)⁻¹*p.1 T+(√2)⁻¹*(p.1 (T+t.toNNReal)-p.1 T)
  ring

/-- The actual two-line path restarts, conditional on its complete stopped
history, with the finite-start two-line Whittaker carrier. -/
theorem actualOYLowerPathRestart_rankTwo : ActualOYLowerPathRestart 1 oyRankTwoFinitePathKernel := by
  intro a ha
  let T := a.toNNReal
  let B := brownianPathLaw.prod brownianPathLaw
  let Ω := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
  let D := Fin 2 → C(Ioi (0:ℝ),ℝ)
  let Y := Fin 1 → ℝ
  let Q := oyRankTwoEntrancePaths
  let A := oyGiventalLowerPast (n := 1) ha
  let F := oyGiventalLowerFuture (n := 1) ha
  let S := A ∘ Q
  let L := oyRankTwoEntranceLower T
  let J (p : Ω) := (S p,L p)
  let e (p : D) (i : Fin 2) := p i ⟨a,ha⟩
  let R (p : (D × Y) × Ω) := (p.1.1,oyRankTwoFinitePathFromRows (e p.1.1,p.1.2) p.2)
  let stop := Prod.map (matsumotoYorStop T) (matsumotoYorStop T)
  let shift := Prod.map (shiftedBrownianPath T) (shiftedBrownianPath T)
  have mA : Measurable A := measurable_oyGiventalLowerPast 1 ha
  have mF : Measurable F := measurable_oyGiventalLowerFuture 1 ha
  have mQ : Measurable Q := measurable_oyRankTwoEntrancePaths
  have mS : Measurable S := mA.comp mQ
  have mJ : Measurable J := mS.prodMk (measurable_oyRankTwoEntranceLower T)
  have me : Measurable e := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have mR : Measurable R := measurable_fst.fst.prodMk
    (measurable_oyRankTwoFinitePathFromRows.comp
      (((me.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd))
  have mStop : Measurable stop := (measurable_matsumotoYorStop T).prodMap (measurable_matsumotoYorStop T)
  have mShift : Measurable shift := (measurable_shiftedBrownianPath T).prodMap (measurable_shiftedBrownianPath T)
  have hJ (p : Ω) : J (stop p) = J p :=
    Prod.ext (oyRankTwoPast_stop ha p) (oyRankTwoEntranceLower_stop T p)
  have hPair : B.map (fun p ↦ (J p,shift p)) = (B.map J).prod B := by
    have h := congrArg (Measure.map (Prod.map J (id : Ω → Ω))) (map_brownianPairLaw_stop_shift T)
    change (B.map (fun p ↦ (stop p,shift p))).map (Prod.map J id) =
      ((B.map stop).prod B).map (Prod.map J id) at h
    rw [Measure.map_map (mJ.prodMap measurable_id) (mStop.prodMk mShift),
      ←Measure.map_prod_map _ _ mJ measurable_id,Measure.map_id,Measure.map_map mJ mStop] at h
    simpa only [Function.comp_def,Prod.map_apply,id_eq,hJ] using h
  let K := (oyGiventalRankHiddenKernel 0).comap e me
  let P := oyRankTwoFinitePathKernel.comap e me
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  let _ : IsMarkovKernel K := inferInstance
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  let _ : IsMarkovKernel P := inferInstance
  have hFilter : B.map J = (B.map S).compProd K := map_oyRankTwoEntrancePast_hidden ha
  have hRead (p : Ω) : (S p,F (Q p)) = R (J p,shift p) :=
    Prod.ext rfl (oyRankTwoEntrance_future ha p)
  change (oyRankedPathLaw 1 1).map (fun p ↦ (A p,F p)) =
    ((oyRankedPathLaw 1 1).map A).compProd P
  rw [oyRankedPathLaw_rankTwo_eq_entrancePaths,Measure.map_map (mA.prodMk mF) mQ,Measure.map_map mA mQ]
  change B.map (fun p ↦ (S p,F (Q p))) = (B.map S).compProd P
  simp_rw [hRead]
  change B.map (R ∘ fun p ↦ (J p,shift p)) = _
  rw [←Measure.map_map mR (mJ.prodMk mShift),hPair,hFilter]
  apply Measure.ext
  intro u hu
  rw [Measure.map_apply mR hu,Measure.prod_apply (mR hu),Measure.compProd_apply hu]
  let M (p : D × Y) := B (Prod.mk p ⁻¹' (R ⁻¹' u))
  have mM : Measurable M := Kernel.measurable_kernel_prodMk_left
    (κ := Kernel.const (D × Y) B) (mR hu)
  rw [Measure.lintegral_compProd mM]
  apply lintegral_congr
  intro d
  let W (p : Y × Ω) := oyRankTwoFinitePathFromRows (e d,p.1) p.2
  have mW : Measurable W := measurable_oyRankTwoFinitePathFromRows.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have mU : MeasurableSet (Prod.mk d ⁻¹' u) := measurable_prodMk_left hu
  simp only [K,P,Kernel.comap_apply,oyRankTwoFinitePathKernel_apply]
  change (∫⁻ y, M (d,y) ∂oyGiventalRankHiddenKernel 0 (e d)) =
    (((oyGiventalRankHiddenKernel 0 (e d)).prod B).map W) (Prod.mk d ⁻¹' u)
  rw [Measure.map_apply mW mU,Measure.prod_apply (mW mU)]
  rfl

/-- The actual adjacent-row grid restart for three-line insertion,
with the two-line lower row started from its current state. -/
theorem actualOYGiventalGridRestartAtRank_rankThree :
    ActualOYGiventalGridRestartAtRank 1 oyRankTwoFinitePathKernel := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  exact actualOYGiventalGridRestartAtRank_of_lowerPathRestart actualOYLowerPathRestart_rankTwo

end HalfSpaceKPZ.Polymer
