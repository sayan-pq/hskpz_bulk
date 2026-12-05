module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalBrownianSplit
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalLowerPathReadout

/-! # Stochastic OY insertion restart from the lower path law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

theorem map_giventalRestartProduct {C D Z W X Y : Type*}
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace Z]
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure D) (σ : Measure C) (ν : Measure W)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    (K : Kernel D Z) [IsMarkovKernel K] (L : Kernel X Y) [IsMarkovKernel L]
    (F : D × C → X) (G : X × (Z × W) → Y) (mF : Measurable F) (mG : Measurable G)
    (h : ∀ d c, ((K d).prod ν).map (fun zw ↦ G (F (d,c),zw)) = L (F (d,c))) :
    ((μ.compProd K).prod (σ.prod ν)).map
        (fun p ↦ (F (p.1.1,p.2.1),G (F (p.1.1,p.2.1),p.1.2,p.2.2))) =
      ((μ.prod σ).map F).compProd L := by
  let H (p : (D × Z) × (C × W)) := (F (p.1.1,p.2.1),G (F (p.1.1,p.2.1),p.1.2,p.2.2))
  have mR : Measurable (fun p : (D × Z) × (C × W) ↦ F (p.1.1,p.2.1)) :=
    mF.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have mH : Measurable H := mR.prodMk (mG.comp (mR.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
  apply Measure.ext_of_lintegral
  intro f mf
  let v (x : X) (zw : Z × W) := f (x,G (x,zw))
  have mv : Measurable (fun p : X × (Z × W) ↦ v p.1 p.2) := mf.comp (measurable_fst.prodMk mG)
  let b (x : X) := ∫⁻ y, f (x,y) ∂L x
  have mb : Measurable b := mf.lintegral_kernel_prod_right' (κ := L)
  change (∫⁻ p, f p ∂((μ.compProd K).prod (σ.prod ν)).map H) = _
  rw [lintegral_map mf mH,Measure.lintegral_compProd mf]
  change _ = ∫⁻ x, b x ∂(μ.prod σ).map F
  rw [lintegral_map mb mF]
  rw [lintegral_prod (fun p ↦ f (H p)) (mf.comp mH).aemeasurable]
  have mA : Measurable (fun p : D × Z ↦ ∫⁻ q, f (H (p,q)) ∂σ.prod ν) :=
    (mf.comp mH).lintegral_prod_right'
  rw [Measure.lintegral_compProd mA,lintegral_prod (fun p ↦ b (F p)) (mb.comp mF).aemeasurable]
  apply lintegral_congr
  intro d
  have mH' : Measurable (fun p : Z × (C × W) ↦ f (H ((d,p.1),p.2))) :=
    (mf.comp mH).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  change (∫⁻ z, ∫⁻ q, f (H ((d,z),q)) ∂σ.prod ν ∂K d) = _
  have hSwap (z : Z) : (∫⁻ q, f (H ((d,z),q)) ∂σ.prod ν) =
      ∫⁻ c, ∫⁻ w, v (F (d,c)) (z,w) ∂ν ∂σ := by
    exact lintegral_prod _ (mH'.comp measurable_prodMk_left).aemeasurable
  simp_rw [hSwap]
  have mT : Measurable (fun p : Z × C ↦ ∫⁻ w, v (F (d,p.2)) (p.1,w) ∂ν) := by
    exact (mv.comp ((mF.comp (measurable_const.prodMk measurable_fst.snd)).prodMk
      (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap mT.aemeasurable]
  apply lintegral_congr
  intro c
  have mV : Measurable (v (F (d,c))) := mv.comp measurable_prodMk_left
  rw [← lintegral_prod _ mV.aemeasurable]
  change _ = ∫⁻ y, f (F (d,c),y) ∂L (F (d,c))
  rw [← h d c]
  have mf' : Measurable (fun y ↦ f (F (d,c),y)) := mf.comp measurable_prodMk_left
  have mG' : Measurable (fun zw ↦ G (F (d,c),zw)) := mG.comp measurable_prodMk_left
  exact (lintegral_map mf' mG').symm

private theorem oyGiventalFiniteInsertion_eq_of_freshIncrements (n : ℕ) (x : Fin (n+1) → ℝ)
    (y : Fin n → C(ℝ,ℝ)) (w v : C(ℝ,ℝ))
    (h : ∀ t, 0 ≤ t → w t-w 0 = v t-v 0) {t : ℝ} (ht : 0 ≤ t) (i : Fin (n+1)) :
    oyGiventalFiniteInsertion n x y w i t = oyGiventalFiniteInsertion n x y v i t := by
  apply oyGiventalFiniteInsertion_unique n x y v (oyGiventalFiniteInsertion n x y w) _ t ht i
  intro s hs j
  have H := oyGiventalFiniteInsertion_path_eq n x y w hs j
  dsimp only at H ⊢
  refine H.trans ?_
  have hD : Fin.cons (α := fun _ ↦ ℝ) (w s-w 0) (fun k ↦ y k s-y k 0) j =
      Fin.cons (α := fun _ ↦ ℝ) (v s-v 0) (fun k ↦ y k s-y k 0) j := by rw [h s hs]
  have hL (p : C(ℝ,ℝ)) : (Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) p y j) s-
      (Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) p y j) 0 =
      Fin.cons (α := fun _ ↦ ℝ) (p s-p 0) (fun k ↦ y k s-y k 0) j := by
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl
  rw [hL,hL,hD]

set_option maxHeartbeats 2000000 in
/-- The lower rank's own Markov restart gives the actual adjacent-row
restart, even with the full finite upper history retained. -/
theorem actualOYGiventalGridRestartAtRank_of_lowerPathRestart {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hP : ActualOYLowerPathRestart n P) : ActualOYGiventalGridRestartAtRank n P := by
  intro k t ht u hu
  let a := t (Fin.last k)
  let T := (u.val-a.val).toNNReal
  have hT : (T:ℝ) = u.val-a.val := Real.coe_toNNReal _ (sub_nonneg.mpr hu.le)
  let D := Fin (n+1) → C(Ioi (0:ℝ),ℝ)
  let Z := Fin (n+1) → C(ℝ,ℝ)
  let C := C(ℝ,ℝ)
  let W := C(ℝ≥0,ℝ)
  let X := (Fin (k+1) → (Fin (n+2) → ℝ)) × (Fin (n+1) → ℝ)
  let Y : OYBrownianSample → D := oyRankedPath n 1 ∘ oyBrownianLines
  let R (ω : OYBrownianSample) : X := (oyGiventalObservedTable n t ω,oyGiventalObservedLower n a.val ω)
  let S (ω : OYBrownianSample) := (oyGiventalObservedUpper n u.val ω,oyGiventalObservedLower n u.val ω)
  let e (p : D) (i : Fin (n+1)) := p i a
  let F (p : D × C) : X := (fun j ↦ oyGiventalCausalUpper n (p.2,p.1) (t j).val,e p.1)
  let G (p : X × (Z × W)) := oyGiventalFiniteInsertionEndpoint n T (p.1.1 (Fin.last k)) p.2
  let E (p : X) := (p.1 (Fin.last k),p.2)
  have me : Measurable e := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval a).comp (measurable_pi_apply i)
  have mE : Measurable E := ((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd
  let K := P.comap e me
  let L := (oyGiventalEndpointStep n P T).comap E mE
  let μ := (oyRankedPathLaw n 1).map (oyGiventalLowerPast a.property)
  let σ := brownianPathLaw.map (oyGiventalFreshPast a.val.toNNReal)
  let _ : IsMarkovKernel L := by
    let _ := isMarkovKernel_oyGiventalEndpointStep n P T
    exact inferInstanceAs (IsMarkovKernel ((oyGiventalEndpointStep n P T).comap E mE))
  have mY : Measurable Y := (measurable_oyRankedPath n 1).comp
    (Measurable.of_eval fun i ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply i))
  let B (ω : OYBrownianSample) : D × Z :=
    (oyGiventalLowerPast a.property (Y ω),oyGiventalLowerFuture a.property (Y ω))
  have mB : Measurable B := ((measurable_oyGiventalLowerPast n a.property).prodMk
    (measurable_oyGiventalLowerFuture n a.property)).comp mY
  have hB : oyBrownianLaw.map B = μ.compProd K := by
    change oyBrownianLaw.map ((fun p : D ↦ (oyGiventalLowerPast a.property p,
      oyGiventalLowerFuture a.property p)) ∘ Y) = _
    rw [← Measure.map_map ((measurable_oyGiventalLowerPast n a.property).prodMk
      (measurable_oyGiventalLowerFuture n a.property)) mY]
    exact hP a.property
  let I (ω : OYBrownianSample) : OYBrownianSample × (C × W) :=
    (fun j ↦ ω (j+1),oyGiventalFreshPast a.val.toNNReal (ω 0).1,shiftedBrownianPath a.val.toNNReal (ω 0).1)
  have mI : Measurable I := (Measurable.of_eval (fun j ↦ measurable_pi_apply (j+1))).prodMk
    (((measurable_oyGiventalFreshPast a.val.toNNReal).prodMk (measurable_shiftedBrownianPath a.val.toNNReal)).comp
      (measurable_fst.comp (measurable_pi_apply 0)))
  let J : OYBrownianSample → (D × Z) × (C × W) := Prod.map B id ∘ I
  have mBI : Measurable (Prod.map B (id : C × W → C × W)) := mB.prodMap measurable_id
  have mJ : Measurable J := mBI.comp mI
  have hJ : oyBrownianLaw.map J = (μ.compProd K).prod (σ.prod brownianPathLaw) := by
    change oyBrownianLaw.map (Prod.map B id ∘ I) = _
    rw [← Measure.map_map mBI mI,map_oyBrownianSample_givental_inputs,
      ← Measure.map_prod_map _ _ mB measurable_id,Measure.map_id,hB]
  have mF : Measurable F := (Measurable.of_eval fun j ↦
    (measurable_oyGiventalCausalUpper n (t j).val).comp measurable_swap).prodMk (me.comp measurable_fst)
  have mG : Measurable G := by
    let U (p : X × (Z × W)) := (p.1.1 (Fin.last k),p.2)
    have mU : Measurable U := (((measurable_pi_apply (Fin.last k)).comp measurable_fst.fst).prodMk measurable_snd)
    exact (measurable_oyGiventalInsertionEndpoint_joint n T).comp mU
  have hR (ω : OYBrownianSample) : R ω = F ((J ω).1.1,(J ω).2.1) := by
    have ha : (a.val.toNNReal : ℝ) = a.val := Real.coe_toNNReal _ a.property.le
    let f := oyBrownianLines ω
    apply Prod.ext
    · funext j
      have hj : (t j).val ∈ Ioc (0:ℝ) a.val := ⟨(t j).property,ht.monotone (Fin.le_last j)⟩
      funext i
      have hw : Set.EqOn (oyGiventalStoppedInputs n a.property f).1 (J ω).2.1 (Icc 0 a.val) := by
        intro s hs
        change f 0 (min a.val s) = oyGiventalFreshPast a.val.toNNReal (ω 0).1 s
        rw [min_eq_right hs.2,oyGiventalFreshPast_eq_twoSided _ _ ⟨hs.1,ha.symm ▸ hs.2⟩]
        rfl
      have hc := oyGiventalCausalUpper_eq_of_input_congr n (p := oyGiventalStoppedInputs n a.property f)
        (q := ((J ω).2.1,(J ω).1.1)) (show (t j).val ∈ Icc (0:ℝ) a.val from ⟨hj.1.le,hj.2⟩) rfl hw
      exact (oyRankedLogPartition_eq_causalUpper n f (fun l ↦ twoSidedBrownianPath_zero (ω l)) a.property hj i).trans
        (congrFun hc i)
    · funext i
      change oyRankedLogPartition n 1 (fun j ↦ f (j+1)) i a.val =
        oyRankedLogPartition n 1 (fun j ↦ f (j+1)) i (min a.val a.val)
      rw [min_self]
  have hS (ω : OYBrownianSample) : S ω = G (R ω,(J ω).1.2,(J ω).2.2) := by
    let f := oyBrownianLines ω
    let wz := (J ω).2.2.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
    let w := (f 0).comp ⟨fun q ↦ a.val+q,continuous_const.add continuous_id⟩
    let y := oyRankedRestartedRow n (fun j ↦ f (j+1)) a.property
    have ha : (a.val.toNNReal : ℝ) = a.val := Real.coe_toNNReal _ a.property.le
    have hy : (J ω).1.2 = y := rfl
    have hw (s : ℝ) (hs : 0 ≤ s) : wz s = w s-w 0 := by
      change shiftedBrownianPath a.val.toNNReal (ω 0).1 s.toNNReal = f 0 (a.val+s)-f 0 (a.val+0)
      rw [shiftedBrownianPath_eq_twoSided_sub,ha,Real.coe_toNNReal _ hs,add_zero]
      rfl
    have hz : wz 0 = 0 := by rw [hw 0 le_rfl,sub_self]
    have hsum : a.val+(T:ℝ) = u.val := by rw [hT]; ring
    apply Prod.ext
    · funext i
      have hRestart := oyRankedRestartedRow_eq_finiteInsertion n f
        (fun j ↦ twoSidedBrownianPath_zero (ω j)) a.property T T.property i
      have he : (fun j ↦ oyRankedRestartedRow (n+1) f a.property j 0) = (R ω).1 (Fin.last k) := by
        funext j
        exact (oyRankedRestartedRow_apply_of_nonneg (n+1) f a.property j le_rfl).trans
          (by rw [add_zero]; rfl)
      change oyRankedLogPartition (n+1) 1 f i u.val =
        oyGiventalFiniteInsertion (n+1) ((R ω).1 (Fin.last k)) (J ω).1.2 wz i T
      rw [hy,← he]
      calc
        _ = oyRankedRestartedRow (n+1) f a.property i T := by
          exact (congrArg (oyRankedLogPartition (n+1) 1 f i) hsum.symm).trans
            (oyRankedRestartedRow_apply_of_nonneg (n+1) f a.property i T.property).symm
        _ = oyGiventalFiniteInsertion (n+1) (fun j ↦ oyRankedRestartedRow (n+1) f a.property j 0) y w i T := hRestart
        _ = _ := oyGiventalFiniteInsertion_eq_of_freshIncrements (n+1) _ y w wz
          (fun s hs ↦ by rw [hw s hs,hz,sub_zero]) T.property i
    · funext i
      change oyRankedLogPartition n 1 (fun j ↦ f (j+1)) i u.val = ((J ω).1.2 i) T
      rw [hy]
      change _ = oyRankedRestartedRow n (fun j ↦ f (j+1)) a.property i T
      exact (congrArg (oyRankedLogPartition n 1 (fun j ↦ f (j+1)) i) hsum.symm).trans
        (oyRankedRestartedRow_apply_of_nonneg n (fun j ↦ f (j+1)) a.property i T.property).symm
  have hSec (d : D) (c : C) : ((K d).prod brownianPathLaw).map (fun zw ↦ G (F (d,c),zw)) = L (F (d,c)) := by
    rw [show K d = P (e d) from Kernel.comap_apply _ _ _,show L (F (d,c)) =
      oyGiventalEndpointStep n P T (E (F (d,c))) from Kernel.comap_apply _ _ _,oyGiventalEndpointStep_apply]
  let H (p : (D × Z) × (C × W)) := (F (p.1.1,p.2.1),G (F (p.1.1,p.2.1),p.1.2,p.2.2))
  have mR' : Measurable (fun p : (D × Z) × (C × W) ↦ F (p.1.1,p.2.1)) :=
    mF.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have mH : Measurable H := mR'.prodMk (mG.comp (mR'.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
  have hJoint : (fun ω ↦ (R ω,S ω)) = H ∘ J := by
    funext ω
    exact Prod.ext (hR ω) ((hS ω).trans (congrArg (fun b ↦ G (b,(J ω).1.2,(J ω).2.2)) (hR ω)))
  have hMap := map_giventalRestartProduct μ σ brownianPathLaw K L F G mF mG hSec
  have hRlaw : oyBrownianLaw.map R = (μ.prod σ).map F := by
    have hR' : R = F ∘ Prod.map Prod.fst Prod.fst ∘ J := funext hR
    have hm : Measurable (Prod.map (Prod.fst : D × Z → D) (Prod.fst : C × W → C)) :=
      measurable_fst.prodMap measurable_fst
    rw [hR',← Measure.map_map mF (hm.comp mJ),← Measure.map_map hm mJ,hJ,
      ← Measure.map_prod_map _ _ measurable_fst measurable_fst]
    change Measure.map F ((μ.compProd K).fst.prod (σ.prod brownianPathLaw).fst) = _
    rw [Measure.fst_compProd,Measure.fst_prod]
  change oyBrownianLaw.map (fun ω ↦ (R ω,S ω)) = (oyBrownianLaw.map R).compProd L
  rw [hJoint,← Measure.map_map mH mJ,hJ,hRlaw]
  exact hMap

end HalfSpaceKPZ.Polymer
