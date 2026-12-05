module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFiniteHiddenFilter
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoRelativeGrid

/-! # All finite-dimensional laws of the finite-start relative carrier -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Initial hidden link and independent fresh Brownian driver. -/
@[expose] def oyRankTwoFiniteRelativeDriverLaw (x : ℝ) : Measure (ℝ × C(ℝ≥0,ℝ)) :=
  (oyRankTwoHiddenKernel x).prod brownianPathLaw

theorem isProbabilityMeasure_oyRankTwoFiniteRelativeDriverLaw (x : ℝ) :
    IsProbabilityMeasure (oyRankTwoFiniteRelativeDriverLaw x) := by
  let _ := isMarkovKernel_oyRankTwoHiddenKernel
  unfold oyRankTwoFiniteRelativeDriverLaw
  infer_instance

/-- The observed half-gap of a finite-start relative carrier. -/
@[expose] def oyRankTwoFiniteRelativeState (x : ℝ) (T : ℝ≥0)
    (p : ℝ × C(ℝ≥0,ℝ)) : ℝ := (oyRankTwoCarrierStep T x p.1 p.2).1

theorem measurable_oyRankTwoFiniteRelativeState (x : ℝ) (T : ℝ≥0) :
    Measurable (oyRankTwoFiniteRelativeState x T) :=
  (measurable_oyRankTwoCarrierStep T x).fst

private theorem map_oyRankTwoFiniteRelativeGrid_hidden (x : ℝ) {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : Monotone t) :
    let T := t (Fin.last k)
    let G (p : ℝ × C(ℝ≥0,ℝ)) j := oyRankTwoFiniteRelativeState x (t j) p
    let μ := oyRankTwoFiniteRelativeDriverLaw x
    μ.map (fun p ↦ (G p,(oyRankTwoCarrierStep T x p.1 p.2).2)) =
      (μ.map G).compProd (oyRankTwoHiddenKernel.comap (fun q ↦ q (Fin.last k)) (measurable_pi_apply _)) := by
  intro T G μ
  let P (z : ℝ × C(ℝ≥0,ℝ)) := matsumotoYorStop T (oyRankTwoFiniteShift x z)
  let F (p : C(ℝ≥0,ℝ)) (j : Fin (k+1)) := x-p (t j)
  have hT : 0 < T := h0.trans_le (ht (Fin.zero_le _))
  have mP : Measurable P := (measurable_matsumotoYorStop T).comp (measurable_oyRankTwoFiniteShift x)
  have mF : Measurable F := Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).const_sub _
  have he : F ∘ P = G := by
    funext p j
    have htj : t j ≤ T := ht (Fin.le_last _)
    change x-(oyRankTwoFiniteShift x p) (min (t j) T) = oyRankTwoFiniteRelativeState x (t j) p
    rw [min_eq_left htj]
    exact (congrArg Prod.fst (oyRankTwoCarrierStep_eq_transport (t j) x p.1 p.2)).symm
  let K := oyRankTwoHiddenKernel.comap (fun q : Fin (k+1) → ℝ ↦ q (Fin.last k)) (measurable_pi_apply _)
  let _ : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  let _ : IsMarkovKernel K := inferInstance
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_oyRankTwoFiniteRelativeDriverLaw x
  have hC : K.comap F mF = oyRankTwoHiddenKernel.comap (fun p : C(ℝ≥0,ℝ) ↦ x-p T)
      ((ContinuousMap.measurable_eval T).const_sub x) := by
    ext1 p
    rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.comap_apply]
  have h := congrArg (Measure.map (Prod.map F (id : ℝ → ℝ))) (map_oyRankTwoFiniteShift_hidden hT x)
  change (μ.map (fun p ↦ (P p,(oyRankTwoCarrierStep T x p.1 p.2).2))).map (Prod.map F id) =
    ((μ.map P).compProd (K.comap F mF)).map (Prod.map F id) at h
  rw [map_compProd_comap_history _ _ _ mF,Measure.map_map mF mP,he,
    Measure.map_map (mF.prodMap measurable_id) (mP.prodMk (measurable_oyRankTwoCarrierStep T x).snd)] at h
  simpa only [Function.comp_def,Prod.map_apply,id_eq,show ∀ p, F (P p) = _ from congrFun he] using h

private theorem map_oyRankTwoFiniteDriver_stop_shift (x : ℝ) (T : ℝ≥0) :
    let μ := oyRankTwoFiniteRelativeDriverLaw x
    let f := Prod.map (id : ℝ → ℝ) (matsumotoYorStop T)
    μ.map (fun p ↦ (f p,shiftedBrownianPath T p.2)) = (μ.map f).prod brownianPathLaw := by
  intro μ f
  let Ω := C(ℝ≥0,ℝ)
  let P := brownianPathLaw
  let V := oyRankTwoHiddenKernel x
  let S := matsumotoYorStop T
  let R := shiftedBrownianPath T
  let F (p : Ω) := (S p,R p)
  let E : (ℝ × Ω) × Ω ≃ᵐ ℝ × Ω × Ω := MeasurableEquiv.prodAssoc
  have mS := measurable_matsumotoYorStop T
  have mR := measurable_shiftedBrownianPath T
  have hE : MeasurePreserving E ((V.prod (P.map S)).prod P) (V.prod ((P.map S).prod P)) :=
    measurePreserving_prodAssoc V (P.map S) P
  let _ : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  change μ.map (E.symm ∘ Prod.map id F) = _
  rw [←Measure.map_map E.symm.measurable (measurable_id.prodMap (mS.prodMk mR))]
  change (((V.prod P).map (Prod.map id F))).map E.symm = _
  rw [←Measure.map_prod_map _ _ measurable_id (mS.prodMk mR),Measure.map_id,
    show P.map F = _ from map_brownianPathLaw_stop_shift T,hE.symm E |>.map_eq]
  change ((V.prod (P.map S)).prod P) = ((V.prod P).map (Prod.map id S)).prod P
  rw [←Measure.map_prod_map _ _ measurable_id mS,Measure.map_id]

theorem map_oyRankTwoFiniteRelativeGrid_next (x : ℝ) {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : Monotone t) {U : ℝ≥0} (hU : 0 < U) :
    let T := t (Fin.last k)
    let G (p : ℝ × C(ℝ≥0,ℝ)) j := oyRankTwoFiniteRelativeState x (t j) p
    let μ := oyRankTwoFiniteRelativeDriverLaw x
    μ.map (fun p ↦ (G p,oyRankTwoFiniteRelativeState x (T+U) p)) =
      (μ.map G).compProd ((oyRankTwoRelativeTodaKernel U).comap
        (fun q ↦ q (Fin.last k)) (measurable_pi_apply _)) := by
  intro T G μ
  let Ω := C(ℝ≥0,ℝ)
  let H := Fin (k+1) → ℝ
  let P := brownianPathLaw
  let J (p : ℝ × Ω) := (G p,(oyRankTwoCarrierStep T x p.1 p.2).2)
  let e (q : H) := q (Fin.last k)
  let A (q : (H × ℝ) × Ω) :=
    (q.1.1,(oyRankTwoCarrierStep U (e q.1.1) q.1.2 q.2).1)
  let S := Prod.map (id : ℝ → ℝ) (matsumotoYorStop T)
  let R (p : ℝ × Ω) := shiftedBrownianPath T p.2
  have mG : Measurable G := Measurable.of_eval fun _ ↦ measurable_oyRankTwoFiniteRelativeState _ _
  have mJ : Measurable J := mG.prodMk (measurable_oyRankTwoCarrierStep T x).snd
  have me : Measurable e := measurable_pi_apply _
  have mA : Measurable A := measurable_fst.fst.prodMk
    ((measurable_oyRankTwoCarrierStep_joint U).comp
      (((me.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)).fst
  have mS : Measurable S := measurable_id.prodMap (measurable_matsumotoYorStop T)
  have mR : Measurable R := (measurable_shiftedBrownianPath T).comp measurable_snd
  have hS (p : ℝ × Ω) : J (S p) = J p := by
    apply Prod.ext
    · funext j
      exact congrArg Prod.fst (oyRankTwoCarrierStep_stop (ht (Fin.le_last j)) x p.1 p.2)
    · change (oyRankTwoCarrierStep T x p.1 (matsumotoYorStop T p.2)).2 =
        (oyRankTwoCarrierStep T x p.1 p.2).2
      exact congrArg Prod.snd (oyRankTwoCarrierStep_stop (le_refl T) x p.1 p.2)
  have hPair : μ.map (fun p ↦ (J p,R p)) = (μ.map J).prod P := by
    have h := congrArg (Measure.map (Prod.map J (id : Ω → Ω))) (map_oyRankTwoFiniteDriver_stop_shift x T)
    change (μ.map (fun p ↦ (S p,R p))).map (Prod.map J id) =
      ((μ.map S).prod P).map (Prod.map J id) at h
    rw [Measure.map_map (mJ.prodMap measurable_id) (mS.prodMk mR),
      ←Measure.map_prod_map _ _ mJ measurable_id,Measure.map_id,Measure.map_map mJ mS] at h
    simpa only [Function.comp_def,Prod.map_apply,id_eq,hS] using h
  have hRead (p : ℝ × Ω) : (G p,oyRankTwoFiniteRelativeState x (T+U) p) = A (J p,R p) :=
    Prod.ext rfl (congrArg Prod.fst (oyRankTwoCarrierStep_add T U x p.1 p.2))
  let K := oyRankTwoHiddenKernel.comap e me
  let C := (oyRankTwoRelativeTodaKernel U).comap e me
  let _ := isMarkovKernel_oyRankTwoHiddenKernel
  let _ := isMarkovKernel_oyRankTwoRelativeTodaKernel hU
  let _ : IsMarkovKernel K := inferInstance
  let _ : IsMarkovKernel C := inferInstance
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_oyRankTwoFiniteRelativeDriverLaw x
  have hFilter : μ.map J = (μ.map G).compProd K := map_oyRankTwoFiniteRelativeGrid_hidden x t h0 ht
  change μ.map (fun p ↦ (G p,oyRankTwoFiniteRelativeState x (T+U) p)) = (μ.map G).compProd C
  simp_rw [hRead]
  change μ.map (A ∘ fun p ↦ (J p,R p)) = _
  rw [←Measure.map_map mA (mJ.prodMk mR),hPair,hFilter]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply mA hs,Measure.prod_apply (mA hs),Measure.compProd_apply hs]
  let D (p : H × ℝ) := P (Prod.mk p ⁻¹' (A ⁻¹' s))
  have mD : Measurable D := Kernel.measurable_kernel_prodMk_left
    (κ := Kernel.const (H × ℝ) P) (mA hs)
  rw [Measure.lintegral_compProd mD]
  apply lintegral_congr
  intro h
  let F (p : ℝ × Ω) := (oyRankTwoCarrierStep U (e h) p.1 p.2).1
  have mF : Measurable F := (measurable_oyRankTwoCarrierStep U (e h)).fst
  have mSec : MeasurableSet (Prod.mk h ⁻¹' s) := measurable_prodMk_left hs
  simp only [K,C,Kernel.comap_apply,←map_oyRankTwoCarrierStep_visible hU (e h)]
  change (∫⁻ y, D (h,y) ∂oyRankTwoHiddenKernel (e h)) =
    (((oyRankTwoHiddenKernel (e h)).prod P).map F) (Prod.mk h ⁻¹' s)
  rw [Measure.map_apply mF mSec,Measure.prod_apply (mF mSec)]
  rfl

/-- Every finite-start relative grid has the product of the exact
Toda ground-state transition densities, including its first step. -/
theorem map_oyRankTwoFiniteRelativeGrid_eq_density (x : ℝ) {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) :
    (oyRankTwoFiniteRelativeDriverLaw x).map (fun p j ↦ oyRankTwoFiniteRelativeState x (t j) p) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (oyRankTwoRelativeHTransition (t 0) x (y 0)*
        ∏ j : Fin k, oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) (y j.castSucc) (y j.succ))) := by
  have mα (T : ℝ≥0) (hT : 0 < T) : Measurable (fun y ↦ oyRankTwoRelativeHTransition T x y) := by
    have m : Measurable (fun y : ℝ ↦ (x,y)) := measurable_const.prodMk measurable_id
    change Measurable ((fun z : ℝ × ℝ ↦ oyRankTwoRelativeHTransition T z.1 z.2) ∘ fun y : ℝ ↦ (x,y))
    exact (measurable_oyRankTwoRelativeHTransition hT).comp m
  refine map_rankTwoTodaGrid_eq_density_of_next (oyRankTwoFiniteRelativeDriverLaw x)
    (oyRankTwoFiniteRelativeState x) (measurable_oyRankTwoFiniteRelativeState x)
    (fun T y ↦ oyRankTwoRelativeHTransition T x y) (fun hT ↦ mα _ hT)
    (fun T y ↦ oyRankTwoRelativeHTransition_nonneg T x y) ?_ ?_ t h0 ht
  · intro T hT
    exact (map_oyRankTwoCarrierStep_visible hT x).trans (oyRankTwoRelativeTodaKernel_apply hT x)
  · intro _ s hS hs _ hU
    exact map_oyRankTwoFiniteRelativeGrid_next x s hS hs hU

end HalfSpaceKPZ.Polymer
