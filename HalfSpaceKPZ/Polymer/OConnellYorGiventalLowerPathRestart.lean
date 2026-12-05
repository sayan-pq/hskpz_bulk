module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalLowerGridRestart
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalLowerPathReadout
import HalfSpaceKPZ.Probability.PathProductLaws
import HalfSpaceKPZ.Probability.PrefixProductLaws
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # The lower Toda grid laws determine the full lower Markov restart -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

private def packGiventalPath {D : Type*} [TopologicalSpace D] [SecondCountableTopology D]
    [LocallyCompactSpace D] (n : ℕ) : (Fin (n+1) → C(D,ℝ)) ≃ᵐ C(Fin (n+1) × D,ℝ) where
  toFun f := ⟨fun p ↦ f p.1 p.2,
    ((continuous_of_discreteTopology.comp continuous_fst).eval continuous_snd)⟩
  invFun f i := f.comp ⟨fun t ↦ (i,t),continuous_const.prodMk continuous_id⟩
  left_inv _ := funext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
  right_inv _ := ContinuousMap.ext fun _ ↦ rfl
  measurable_toFun := ContinuousMap.measurable_iff_eval.mpr fun z ↦
    (ContinuousMap.measurable_eval z.2).comp (measurable_pi_apply z.1)
  measurable_invFun := Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦
    ContinuousMap.measurable_eval (i,t)

/-- Extend a finite-start future by its value at time zero. -/
@[expose] def oyGiventalClampFuture {n : ℕ} (w : Fin (n+1) → C(ℝ,ℝ)) (i : Fin (n+1)) : C(ℝ,ℝ) :=
  (w i).comp ⟨fun u ↦ max 0 u,continuous_const.max continuous_id⟩

theorem measurable_oyGiventalClampFuture (n : ℕ) : Measurable (oyGiventalClampFuture (n := n)) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)

theorem oyGiventalClampFuture_of_nonneg {n : ℕ} (w : Fin (n+1) → C(ℝ,ℝ))
    (i : Fin (n+1)) {u : ℝ} (hu : 0 ≤ u) : oyGiventalClampFuture w i u = w i u := by
  change w i (max 0 u) = w i u
  rw [max_eq_right hu]

/-- The arbitrary negative-time extension of a finite-start path does
not change the specified Toda law. -/
theorem OYFiniteStartTodaLaw.clampFuture {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} (hP : OYFiniteStartTodaLaw n P) :
    OYFiniteStartTodaLaw n (P.map oyGiventalClampFuture) := by
  intro y
  have mE := measurable_oyGiventalClampFuture n
  rw [Kernel.map_apply _ mE]
  refine ⟨?_,?_⟩
  · have mA : MeasurableSet {w : Fin (n+1) → C(ℝ,ℝ) | ∀ i, w i 0 = y i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
        (show Measurable (fun w : Fin (n+1) → C(ℝ,ℝ) ↦ w i 0) from
          (ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i)) measurable_const
    apply (ae_map_iff mE.aemeasurable mA).mpr
    filter_upwards [(hP y).1] with p hp i
    exact (oyGiventalClampFuture_of_nonneg p i le_rfl).trans (hp i)
  · intro k t ht₀ ht
    change (Measure.map (oyGiventalClampFuture (n := n)) (P y)).map (oyFiniteStartGridEval t) = _
    rw [Measure.map_map (measurable_oyFiniteStartGridEval n t) mE]
    have he : oyFiniteStartGridEval t ∘ oyGiventalClampFuture = oyFiniteStartGridEval (n := n) t := by
      funext p j i
      exact oyGiventalClampFuture_of_nonneg p i (t j).property
    rw [he]
    exact (hP y).2 k t ht₀ ht

set_option maxHeartbeats 1600000 in
/-- The conditional future path of a lower Whittaker row is the
finite-start Whittaker law begun at its last observed point. -/
theorem OYWhittakerTodaGridLaw.to_lowerPathRestart {n : ℕ}
    {ρ : Measure (Fin (n+1) → C(Ioi (0:ℝ),ℝ))} [IsFiniteMeasure ρ] (h : OYWhittakerTodaGridLaw n ρ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] (hP : OYFiniteStartTodaLaw n P) :
    OYLowerPathRestart n ρ (P.map oyGiventalClampFuture) := by
  intro a ha
  classical
  let X := Fin (n+1) → ℝ
  let I := Ioi (0:ℝ)
  let D := Fin (n+1) → C(I,ℝ)
  let Z := Fin (n+1) → C(ℝ,ℝ)
  let a₀ : I := ⟨a,ha⟩
  let e (p : D) (i : Fin (n+1)) := p i a₀
  let L := oyGiventalLowerPast (n := n) ha
  let R := oyGiventalLowerFuture (n := n) ha
  let μ := ρ.map (fun p ↦ (L p,R p))
  let μL := ρ.map L
  have me : Measurable e := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval a₀).comp (measurable_pi_apply i)
  let P' := P.map (oyGiventalClampFuture (n := n))
  let K := P'.comap e me
  let ν := μL.compProd K
  let _ : IsMarkovKernel P' := Kernel.IsMarkovKernel.map _ (measurable_oyGiventalClampFuture n)
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (P'.comap e me))
  let _ : IsFiniteMeasure μ := ρ.isFiniteMeasure_map _
  let _ : IsFiniteMeasure μL := ρ.isFiniteMeasure_map _
  let E : D × Z ≃ᵐ (C(Fin (n+1) × I,ℝ) × C(Fin (n+1) × ℝ,ℝ)) :=
    (packGiventalPath n).prodCongr (packGiventalPath n)
  let _ : IsFiniteMeasure (μ.map E) := μ.isFiniteMeasure_map _
  change μ = ν
  apply MeasurableEmbedding.map_injective E.measurableEmbedding
  apply measure_eq_of_map_finset_pathPairEvaluation_eq
  intro A B
  let sClip (q : Fin (n+1) × I) : I := ⟨min a q.2.val,lt_min ha q.2.property⟩
  let C := insert a₀ (A.image sClip)
  let F := insert (1:ℝ≥0) ((B.filter (fun q ↦ 0 < q.2)).image (fun q ↦ q.2.toNNReal))
  let k := C.card-1
  let l := F.card-1
  have hk : C.card = k+1 := by
    have hk' : 0 < C.card := Finset.card_pos.mpr ⟨a₀,Finset.mem_insert_self _ _⟩
    dsimp [k]
    omega
  have hl : F.card = l+1 := by
    have hl' : 0 < F.card := Finset.card_pos.mpr ⟨1,Finset.mem_insert_self _ _⟩
    dsimp [l]
    omega
  let Ciso : Fin (k+1) ≃o C := C.orderIsoOfFin hk
  let Fiso : Fin (l+1) ≃o F := F.orderIsoOfFin hl
  let s (j : Fin (k+1)) : I := (Ciso j).val
  let t (j : Fin (l+1)) : ℝ≥0 := (Fiso j).val
  have hs : StrictMono s := Ciso.strictMono
  have ht : StrictMono t := Fiso.strictMono
  have hc (x : I) (hx : x ∈ C) : x.val ≤ a := by
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · exact le_rfl
    · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hmem
      exact min_le_left _ _
  have hsEnd : s (Fin.last k) = a₀ := by
    let i := Ciso.symm ⟨a₀,Finset.mem_insert_self _ _⟩
    have hi : s i = a₀ := congrArg Subtype.val (Ciso.apply_symm_apply ⟨a₀,Finset.mem_insert_self _ _⟩)
    apply Subtype.ext
    exact le_antisymm (hc (s (Fin.last k)) (Ciso (Fin.last k)).property) (hi ▸ hs.monotone (Fin.le_last i))
  have hf (r : ℝ≥0) (hr : r ∈ F) : 0 < r := by
    rcases Finset.mem_insert.mp hr with rfl | hmem
    · exact zero_lt_one
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hmem
      exact Real.toNNReal_pos.mpr (Finset.mem_filter.mp hq).2
  have ht₀ : 0 < t 0 := hf (t 0) (Fiso 0).property
  let r (j : Fin (l+1)) : I := ⟨a+(t j:ℝ),add_pos_of_pos_of_nonneg ha (t j).property⟩
  let Aeval := oyRankedGridEval (n := n) s
  let Beval := oyFiniteStartGridEval (n := n) t
  let G (p : D × Z) := (Aeval p.1,Beval p.2)
  let J := (P'.map Beval).comap (fun x : Fin (k+1) → X ↦ x (Fin.last k)) (measurable_pi_apply _)
  have mP := measurable_oyGiventalLowerPast n ha
  have mR := measurable_oyGiventalLowerFuture n ha
  have mA := measurable_oyRankedGridEval (n := n) s
  have mB := measurable_oyFiniteStartGridEval n t
  have mG : Measurable G := (mA.comp measurable_fst).prodMk (mB.comp measurable_snd)
  let _ : IsMarkovKernel (P'.map Beval) := Kernel.IsMarkovKernel.map _ mB
  let _ : IsMarkovKernel (K.map Beval) := Kernel.IsMarkovKernel.map _ mB
  let _ : IsMarkovKernel J := inferInstanceAs (IsMarkovKernel ((P'.map Beval).comap _ _))
  have hA (p : D) : Aeval (L p) = Aeval p := by
    funext j i
    change p i ⟨min a (s j).val,lt_min ha (s j).property⟩ = p i (s j)
    exact congrArg (fun q : I ↦ p i q) (Subtype.ext (min_eq_right (hc (s j) (Ciso j).property)))
  have hB (p : D) : Beval (R p) = oyRankedGridEval r p := by
    funext j i
    change p i ⟨a+max 0 (t j:ℝ),_⟩ = p i (r j)
    exact congrArg (fun q : I ↦ p i q) (Subtype.ext (congrArg (a+·) (max_eq_right (t j).property)))
  have hGrid : μ.map G = (ρ.map Aeval).compProd J := by
    change (ρ.map _).map G = _
    rw [Measure.map_map mG (mP.prodMk mR)]
    have he : G ∘ (fun p ↦ (L p,R p)) = fun p ↦ (Aeval p,oyRankedGridEval r p) :=
      funext fun p ↦ Prod.ext (hA p) (hB p)
    rw [he]
    have hsEnd' : (s (Fin.last k)).val = a := congrArg Subtype.val hsEnd
    simpa only [hsEnd',r,Aeval,Beval,J] using h.split_grid P' hP.clampFuture s hs t ht₀ ht
  have hPred : ν.map G = (ρ.map Aeval).compProd J := by
    have hSec (p : D) : (K.map Beval) p = J (Aeval p) := by
      rw [Kernel.map_apply _ mB,show K p = P' (e p) from Kernel.comap_apply _ _ _,
        show J (Aeval p) = (P'.map Beval) (Aeval p (Fin.last k)) from Kernel.comap_apply _ _ _,
        Kernel.map_apply _ mB]
      show (P' (fun i ↦ p i a₀)).map Beval = (P' (fun i ↦ p i (s (Fin.last k)))).map Beval
      rw [hsEnd]
    have he := map_compProd_keep_interior_of_factor μL mA (K.map Beval) J hSec
    rw [Measure.compProd_map mB] at he
    let D₁ (z : D × (Fin (l+1) → X)) := (Aeval z.1,z.2)
    have mD₁ : Measurable D₁ := (mA.comp measurable_fst).prodMk measurable_snd
    have mD₂ : Measurable (Prod.map (id : D → D) Beval) := measurable_id.prodMap mB
    change ((μL.compProd K).map (Prod.map id Beval)).map D₁ = (μL.map Aeval).compProd J at he
    rw [Measure.map_map mD₁ mD₂] at he
    have he' : μL.map Aeval = ρ.map Aeval := by
      rw [Measure.map_map mA mP]
      exact congrArg (fun p ↦ ρ.map p) (funext hA)
    rw [he'] at he
    exact he
  let ai (q : A) := Ciso.symm ⟨sClip q.val,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ q.property)⟩
  let bi (q : B) (hq : 0 < q.val.2) := Fiso.symm
    ⟨q.val.2.toNNReal,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨q.property,hq⟩))⟩
  have hai (q : A) : s (ai q) = sClip q.val := congrArg Subtype.val (Ciso.apply_symm_apply _)
  have hbi (q : B) (hq : 0 < q.val.2) : t (bi q hq) = q.val.2.toNNReal := congrArg Subtype.val (Fiso.apply_symm_apply _)
  let V (p : (Fin (k+1) → X) × (Fin (l+1) → X)) : (A → ℝ) × (B → ℝ) :=
    (fun q ↦ p.1 (ai q) q.val.1,
      fun q ↦ if hq : 0 < q.val.2 then p.2 (bi q hq) q.val.1 else p.1 (Fin.last k) q.val.1)
  have mV : Measurable V := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun q ↦ (measurable_pi_apply q.val.1).comp
        ((measurable_pi_apply (ai q)).comp measurable_fst)
    · apply Measurable.of_eval
      intro q
      change Measurable (fun p : (Fin (k+1) → X) × (Fin (l+1) → X) ↦
        if hq : 0 < q.val.2 then p.2 (bi q hq) q.val.1 else p.1 (Fin.last k) q.val.1)
      split_ifs
      · exact (measurable_pi_apply q.val.1).comp ((measurable_pi_apply (bi q ‹_›)).comp measurable_snd)
      · exact (measurable_pi_apply q.val.1).comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)
  let H (p : D × Z) : (A → ℝ) × (B → ℝ) := (fun q ↦ p.1 q.val.1 q.val.2,fun q ↦ p.2 q.val.1 q.val.2)
  have mH : Measurable H :=
    (Measurable.of_eval fun q : A ↦ (ContinuousMap.measurable_eval q.val.2).comp
      ((measurable_pi_apply q.val.1).comp measurable_fst)).prodMk
    (Measurable.of_eval fun q : B ↦ (ContinuousMap.measurable_eval q.val.2).comp
      ((measurable_pi_apply q.val.1).comp measurable_snd))
  have hQ (p : D × Z) (hp : ∀ i (s : ℝ), s ≤ 0 → p.2 i s = p.1 i a₀)
      (hstop : ∀ i q, p.1 i q = p.1 i (sClip (i,q))) : H p = V (G p) := by
    apply Prod.ext
    · funext q
      change p.1 q.val.1 q.val.2 = p.1 q.val.1 (s (ai q))
      rw [hai,hstop]
    · funext q
      change p.2 q.val.1 q.val.2 = _
      by_cases ht' : 0 < q.val.2
      · change _ = if hq : 0 < q.val.2 then p.2 q.val.1 (t (bi q hq)) else p.1 q.val.1 (s (Fin.last k))
        rw [dite_eq_left ht',hbi q ht',Real.coe_toNNReal _ ht'.le]
      · change _ = if hq : 0 < q.val.2 then p.2 q.val.1 (t (bi q hq)) else p.1 q.val.1 (s (Fin.last k))
        rw [dite_eq_right ht',hsEnd,hp _ _ (le_of_not_gt ht')]
  have hStop (p : D) (i : Fin (n+1)) (q : I) : L p i q = L p i (sClip (i,q)) := by
    change p i (sClip (i,q)) = p i (sClip (i,sClip (i,q)))
    exact congrArg (fun q : I ↦ p i q) (Subtype.ext (min_eq_right (min_le_left _ _)).symm)
  have hμ : μ.map H = μ.map (V ∘ G) := by
    rw [Measure.map_map mH (mP.prodMk mR),Measure.map_map (mV.comp mG) (mP.prodMk mR)]
    congr 1
    funext p
    exact hQ (L p,R p) (fun i u hu ↦ by
      change p i ⟨a+max 0 u,_⟩ = p i ⟨min a a,_⟩
      exact congrArg (fun q : I ↦ p i q) (Subtype.ext (show a+max 0 u = min a a by
        rw [max_eq_left hu,add_zero,min_self]))) (hStop p)
  have hν : ν.map H = ν.map (V ∘ G) := by
    apply Measure.map_congr
    have mSet : MeasurableSet {p : D × Z | H p = (V ∘ G) p} := measurableSet_eq_fun mH (mV.comp mG)
    change ∀ᵐ p ∂μL.compProd K, H p = (V ∘ G) p
    apply (Measure.ae_compProd_iff mSet).mpr
    change ∀ᵐ p ∂μL, ∀ᵐ q ∂K p, H (p,q) = V (G (p,q))
    have mSec : MeasurableSet {p : D | ∀ᵐ q ∂K p, H (p,q) = V (G (p,q))} := by
      let J₀ (p : D) := K p (Prod.mk p ⁻¹' {q : D × Z | H q = (V ∘ G) q}ᶜ)
      have mJ₀ : Measurable J₀ := Kernel.measurable_kernel_prodMk_left mSet.compl
      have hJ₀ : {p : D | ∀ᵐ q ∂K p, H (p,q) = V (G (p,q))} = {p : D | J₀ p = 0} := by
        ext p
        exact ae_iff
      rw [hJ₀]
      exact measurableSet_eq_fun mJ₀ measurable_const
    rw [ae_map_iff mP.aemeasurable mSec]
    refine ae_of_all _ fun p ↦ ?_
    change ∀ᵐ q ∂K (L p), H (L p,q) = V (G (L p,q))
    rw [show K (L p) = P' (e (L p)) from Kernel.comap_apply _ _ _,
      show P' (e (L p)) = (P (e (L p))).map oyGiventalClampFuture from
        Kernel.map_apply P (measurable_oyGiventalClampFuture n) (e (L p))]
    have mLocal : MeasurableSet {q : Z | H (L p,q) = V (G (L p,q))} := measurable_prodMk_left mSet
    apply (ae_map_iff (measurable_oyGiventalClampFuture n).aemeasurable mLocal).mpr
    filter_upwards [(hP (e (L p))).1] with q hq
    exact hQ (L p,oyGiventalClampFuture q) (fun i u hu ↦ by
      change q i (max 0 u) = e (L p) i
      rw [max_eq_left hu,hq i]) (hStop p)
  have hEmb : (fun p : C(Fin (n+1) × I,ℝ) × C(Fin (n+1) × ℝ,ℝ) ↦ (A.restrict (⇑p.1),B.restrict (⇑p.2))) ∘ E = H := rfl
  have mEval : Measurable (fun p : C(Fin (n+1) × I,ℝ) × C(Fin (n+1) × ℝ,ℝ) ↦ (A.restrict (⇑p.1),B.restrict (⇑p.2))) :=
    (Measurable.of_eval fun q : A ↦ (ContinuousMap.measurable_eval q.val).comp measurable_fst).prodMk
    (Measurable.of_eval fun q : B ↦ (ContinuousMap.measurable_eval q.val).comp measurable_snd)
  rw [Measure.map_map mEval E.measurable,Measure.map_map mEval E.measurable,hEmb,hμ,hν,
    ← Measure.map_map mV mG,← Measure.map_map mV mG,hGrid,hPred]

/-- In particular, the conditional future of the actual lower polymer
has this finite-start path law. -/
theorem actualOYLowerPathRestart_of_whittaker {n : ℕ} (h : ActualOYWhittakerTodaLawAt n)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] (hP : OYFiniteStartTodaLaw n P) :
    ActualOYLowerPathRestart n (P.map oyGiventalClampFuture) :=
  OYWhittakerTodaGridLaw.to_lowerPathRestart h P hP

end HalfSpaceKPZ.Polymer
