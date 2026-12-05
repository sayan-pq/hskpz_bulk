module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteKernel
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteMarkov
import HalfSpaceKPZ.Polymer.OConnellYorGiventalCausalRestart
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Derive the two-row restart of the finite-start upper candidate -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem map_mixture_restart {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) [IsFiniteMeasure μ]
    (P : Kernel A B) [IsMarkovKernel P] (K : Kernel C D) [IsMarkovKernel K]
    (L : B → C) (R : B → D) (mL : Measurable L) (mR : Measurable R)
    (h : ∀ y, (P y).map (fun p ↦ (L p,R p)) = ((P y).map L).compProd K) :
    (P ∘ₘ μ).map (fun p ↦ (L p,R p)) = ((P ∘ₘ μ).map L).compProd K := by
  let _ : IsMarkovKernel (P.map L) := Kernel.IsMarkovKernel.map _ mL
  rw [Measure.map_comp μ P (mL.prodMk mR),Measure.map_comp μ P mL,Measure.compProd_eq_comp_prod,
    Measure.comp_assoc]
  apply Measure.comp_congr
  refine ae_of_all _ fun y ↦ ?_
  rw [Kernel.comp_apply,Kernel.map_apply _ mL,Kernel.map_apply _ (mL.prodMk mR),h y]
  exact Measure.compProd_eq_comp_prod _ K

/-- The lower input path paired with its independent fresh driver. -/
@[expose] def oyGiventalFiniteDriverLaw (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) (x : Fin (n+2) → ℝ) :
    Measure ((Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) :=
  (((oyGiventalRankHiddenKernel n x).compProd P).snd.prod brownianPathLaw)

instance isProbability_oyGiventalFiniteDriverLaw (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] (x : Fin (n+2) → ℝ) :
    IsProbabilityMeasure (oyGiventalFiniteDriverLaw n P x) := by
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel n) := isMarkovKernel_oyGiventalRankHiddenKernel n
  unfold oyGiventalFiniteDriverLaw
  infer_instance

/-- Read an upper observation table and the aligned current lower row. -/
@[expose] def oyGiventalFiniteObserved (n : ℕ) (x : Fin (n+2) → ℝ) {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (p : (Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) :
    (Fin (k+1) → Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) :=
  (fun j i ↦ oyGiventalFiniteInsertionPath n x p i (t j),fun i ↦ p.1 i (t (Fin.last k)))

theorem measurable_oyGiventalFiniteObserved (n : ℕ) (x : Fin (n+2) → ℝ) {k : ℕ} (t : Fin (k+1) → ℝ≥0) :
    Measurable (oyGiventalFiniteObserved n x t) := by
  have mF : Measurable (oyGiventalFiniteInsertionPath n x) :=
    (measurable_oyGiventalFiniteInsertionPath n).comp measurable_prodMk_left
  change Measurable (fun (p : (Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) ↦
    (oyFiniteStartGridEval t (oyGiventalFiniteInsertionPath n x p),fun i ↦ p.1 i (t (Fin.last k))))
  exact ((measurable_oyFiniteStartGridEval (n+1) t).comp mF).prodMk
    (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (t (Fin.last k):ℝ)).comp
      ((measurable_pi_apply i).comp measurable_fst))

set_option maxHeartbeats 900000 in
/-- Given any finite upper history and the current lower row, the
finite-start candidate restarts by the same two-row step as the actual
narrow-wedge process. -/
theorem oyGiventalFiniteDriverLaw_restart {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hP : OYFiniteStartTodaLaw n P) (hClamp : P.map oyGiventalClampFuture = P)
    (x : Fin (n+2) → ℝ) {k : ℕ} (t : Fin (k+1) → ℝ≥0) (ht : StrictMono t)
    (ha : 0 < t (Fin.last k)) {u : ℝ≥0} (hu : t (Fin.last k) < u) :
    let T := u-t (Fin.last k)
    let obs := oyGiventalFiniteObserved n x t
    let E (p : (Fin (k+1) → Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)) := (p.1 (Fin.last k),p.2)
    (oyGiventalFiniteDriverLaw n P x).map (fun p ↦ (obs p,oyGiventalFiniteInsertionEndpoint n u x p)) =
      ((oyGiventalFiniteDriverLaw n P x).map obs).compProd
        ((oyGiventalEndpointStep n P T).comap E
          (((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd)) := by
  let a := t (Fin.last k)
  let T := u-a
  let D := Fin (n+1) → C(ℝ≥0,ℝ)
  let Z := Fin (n+1) → C(ℝ,ℝ)
  let C := C(ℝ,ℝ)
  let W := C(ℝ≥0,ℝ)
  let X := (Fin (k+1) → (Fin (n+2) → ℝ)) × (Fin (n+1) → ℝ)
  let Λ := oyGiventalRankHiddenKernel n x
  let μ := P ∘ₘ Λ
  let L := oyGiventalFinitePast (n := n) a
  let R (p : Z) (i : Fin (n+1)) := oyGiventalShiftDriver a (p i)
  let J (p : Z × W) : (D × Z) × (C × W) :=
    ((L p.1,R p.1),oyGiventalFreshPast a p.2,shiftedBrownianPath a p.2)
  let e (p : D) (i : Fin (n+1)) := p i a
  have me : Measurable e := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval a).comp (measurable_pi_apply i)
  let K := P.comap e me
  let E (p : X) := (p.1 (Fin.last k),p.2)
  have mE : Measurable E := ((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd
  let Q := (oyGiventalEndpointStep n P T).comap E mE
  let F (p : D × C) : X :=
    let y (i : Fin (n+1)) := (p.1 i).comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
    (fun j i ↦ oyGiventalFiniteInsertion (n+1) x y p.2 i (t j),e p.1)
  let G (p : X × (Z × W)) := oyGiventalFiniteInsertionEndpoint n T (p.1.1 (Fin.last k)) p.2
  let obs := oyGiventalFiniteObserved n x t
  let H (p : (D × Z) × (C × W)) := (F (p.1.1,p.2.1),G (F (p.1.1,p.2.1),p.1.2,p.2.2))
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel n) := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (P ∘ₘ Λ))
  let _ : IsMarkovKernel Q := by
    let _ := isMarkovKernel_oyGiventalEndpointStep n P T
    exact inferInstanceAs (IsMarkovKernel ((oyGiventalEndpointStep n P T).comap E mE))
  have mL := measurable_oyGiventalFinitePast n a
  have mR : Measurable R := Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have mJ : Measurable J := ((mL.prodMk mR).prodMap
    ((measurable_oyGiventalFreshPast a).prodMk (measurable_shiftedBrownianPath a)))
  have hLower : μ.map (fun p ↦ (L p,R p)) = (μ.map L).compProd K := by
    apply map_mixture_restart Λ P K L R mL mR
    intro y
    have h := hP.pathRestart y (a := a) ha
    rw [hClamp] at h
    exact h
  have hJ : (oyGiventalFiniteDriverLaw n P x).map J =
      ((μ.map L).compProd K).prod ((brownianPathLaw.map (oyGiventalFreshPast a)).prod brownianPathLaw) := by
    rw [oyGiventalFiniteDriverLaw,Measure.snd_compProd]
    change (μ.prod brownianPathLaw).map (Prod.map (fun p ↦ (L p,R p))
      (fun w ↦ (oyGiventalFreshPast a w,shiftedBrownianPath a w))) = _
    rw [← Measure.map_prod_map _ _ (mL.prodMk mR) ((measurable_oyGiventalFreshPast a).prodMk
      (measurable_shiftedBrownianPath a)),hLower,map_oyGiventalFreshPast_future]
  have mF : Measurable F := by
    let Y (p : D × C) (i : Fin (n+1)) := (p.1 i).comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
    have mY : Measurable Y := Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp _).measurable.comp
      ((measurable_pi_apply i).comp measurable_fst)
    have mU : Measurable (fun p : D × C ↦ oyGiventalFiniteInsertion (n+1) x (Y p) p.2) :=
      (continuous_oyGiventalFiniteInsertion (n+1)).measurable.comp
        (measurable_const.prodMk (mY.prodMk measurable_snd))
    exact ((measurable_oyFiniteStartGridEval (n+1) t).comp mU).prodMk (me.comp measurable_fst)
  have mG : Measurable G := by
    let U (p : X × (Z × W)) := (p.1.1 (Fin.last k),p.2)
    have mU : Measurable U := (((measurable_pi_apply (Fin.last k)).comp measurable_fst.fst).prodMk measurable_snd)
    exact (measurable_oyGiventalInsertionEndpoint_joint n T).comp mU
  have hObs (p : Z × W) : obs p = F ((J p).1.1,(J p).2.1) := by
    let w := p.2.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
    let Y (i : Fin (n+1)) := (L p.1 i).comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
    let v := oyGiventalFreshPast a p.2
    have hy (i : Fin (n+1)) : Set.EqOn (p.1 i) (Y i) (Icc (0:ℝ) a) := by
      intro s hs
      change p.1 i s = p.1 i ((min a s.toNNReal:ℝ≥0):ℝ)
      rw [NNReal.coe_min,Real.coe_toNNReal _ hs.1,min_eq_right hs.2]
    have hw (s : ℝ) (hs : s ∈ Icc (0:ℝ) a) : w s-w 0 = v s-v 0 := by
      change p.2 s.toNNReal-p.2 (0:ℝ).toNNReal =
        p.2 (min a s.toNNReal)-p.2 0-(p.2 (min a (0:ℝ).toNNReal)-p.2 0)
      rw [Real.toNNReal_zero,min_eq_right ((Real.toNNReal_mono hs.2).trans_eq Real.toNNReal_coe),
        min_zero,sub_self,sub_zero]
    apply Prod.ext
    · funext j i
      exact oyGiventalFiniteInsertion_eq_of_inputs (n+1) x p.1 Y w v hy hw (t j)
        ⟨(t j).property,ht.monotone (Fin.le_last j)⟩ i
    · funext i
      change p.1 i a = p.1 i ((min a a:ℝ≥0):ℝ)
      rw [min_self]
  have hNext (p : Z × W) : oyGiventalFiniteInsertionEndpoint n u x p =
      G (obs p,(J p).1.2,(J p).2.2) := by
    let w := p.2.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
    let W₀ := oyGiventalFiniteInsertionPath n x p
    let d := oyGiventalShiftDriver a w
    let v := (shiftedBrownianPath a p.2).comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
    have hTime : (a:ℝ)+(T:ℝ) = u := by rw [NNReal.coe_sub hu.le]; ring
    have hw (s : ℝ) (hs : s ∈ Icc (0:ℝ) (T:ℝ)) : d s-d 0 = v s-v 0 := by
      have hsum : ((a:ℝ)+s).toNNReal = a+s.toNNReal := by
        apply NNReal.eq
        exact (Real.coe_toNNReal _ (add_nonneg a.property hs.1)).trans
          ((congrArg ((a:ℝ)+·) (Real.coe_toNNReal _ hs.1).symm).trans
            (NNReal.coe_add a s.toNNReal).symm)
      rw [oyGiventalShiftDriver_apply _ _ hs.1,oyGiventalShiftDriver_apply _ _ le_rfl,add_zero]
      change p.2 ((a:ℝ)+s).toNNReal-p.2 ((a:ℝ).toNNReal) =
        p.2 (a+s.toNNReal)-p.2 a-(p.2 (a+(0:ℝ).toNNReal)-p.2 a)
      rw [hsum,Real.toNNReal_coe,Real.toNNReal_zero,add_zero,sub_self,sub_zero]
    apply Prod.ext
    · funext i
      change W₀ i u = oyGiventalFiniteInsertion (n+1) (fun j ↦ W₀ j a) (R p.1) v i T
      calc
        _ = W₀ i ((a:ℝ)+T) := congrArg (W₀ i) hTime.symm
        _ = oyGiventalFiniteInsertion (n+1) (fun j ↦ W₀ j a) (R p.1) d i T :=
          oyGiventalFiniteInsertion_restart (n+1) x p.1 w a.property T.property i
        _ = _ := oyGiventalFiniteInsertion_eq_of_inputs (n+1) _ (R p.1) (R p.1) d v
          (fun _ _ _ ↦ rfl) hw T ⟨T.property,le_rfl⟩ i
    · funext i
      change p.1 i u = oyGiventalShiftDriver a (p.1 i) T
      exact (congrArg (fun s : ℝ ↦ p.1 i s) hTime.symm).trans
        (oyGiventalShiftDriver_apply a (p.1 i) T.property).symm
  have hSec (d : D) (c : C) : ((K d).prod brownianPathLaw).map (fun zw ↦ G (F (d,c),zw)) = Q (F (d,c)) := by
    rw [show K d = P (e d) from Kernel.comap_apply _ _ _,show Q (F (d,c)) =
      oyGiventalEndpointStep n P T (E (F (d,c))) from Kernel.comap_apply _ _ _,oyGiventalEndpointStep_apply]
  have mF' : Measurable (fun p : (D × Z) × (C × W) ↦ F (p.1.1,p.2.1)) :=
    mF.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have mH : Measurable H := mF'.prodMk (mG.comp (mF'.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
  have hJoint : (fun p ↦ (obs p,oyGiventalFiniteInsertionEndpoint n u x p)) = H ∘ J := by
    funext p
    exact Prod.ext (hObs p) ((hNext p).trans (congrArg (fun o ↦ G (o,(J p).1.2,(J p).2.2)) (hObs p)))
  let σ := brownianPathLaw.map (oyGiventalFreshPast a)
  have hObsLaw : (oyGiventalFiniteDriverLaw n P x).map obs = ((μ.map L).prod σ).map F := by
    have hF : obs = F ∘ Prod.map Prod.fst Prod.fst ∘ J := funext hObs
    have hm : Measurable (Prod.map (Prod.fst : D × Z → D) (Prod.fst : C × W → C)) :=
      measurable_fst.prodMap measurable_fst
    rw [hF,← Measure.map_map mF (hm.comp mJ),← Measure.map_map hm mJ,hJ,
      ← Measure.map_prod_map _ _ measurable_fst measurable_fst]
    change Measure.map F (((μ.map L).compProd K).fst.prod (σ.prod brownianPathLaw).fst) = _
    rw [Measure.fst_compProd,Measure.fst_prod]
  change (oyGiventalFiniteDriverLaw n P x).map (fun p ↦ (obs p,oyGiventalFiniteInsertionEndpoint n u x p)) =
    ((oyGiventalFiniteDriverLaw n P x).map obs).compProd Q
  rw [hJoint,← Measure.map_map mH mJ,hJ,hObsLaw]
  exact map_giventalRestartProduct (μ.map L) σ brownianPathLaw K Q F G mF mG hSec

end HalfSpaceKPZ.Polymer
