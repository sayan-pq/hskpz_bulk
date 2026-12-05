module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalUpperToda
import HalfSpaceKPZ.Polymer.QuenchedBridgeOneCut
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit

/-! # The lower Toda grid law split at the last past observation -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private def todaRestartStep {n : ℕ} (p q : ℝ × (Fin (n+1) → ℝ)) : ℝ :=
  brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (q.1-p.1).toNNReal p.2 q.2

private theorem brownianTodaWhittakerGridDensity_append {n k l : ℕ}
    (α : (Fin (n+1) → ℝ) → ℝ) (s : Fin (k+1) → ℝ) (t : Fin (l+1) → ℝ≥0)
    (x : Fin (k+1) → Fin (n+1) → ℝ) (y : Fin (l+1) → Fin (n+1) → ℝ) :
    brownianTodaHGridDensity (k := (k+1)+l) oyTodaHamiltonian oyTodaWhittakerGroundState α
        (Fin.append (m := k+1) (n := l+1) s (fun j ↦ s (Fin.last k)+(t j:ℝ)))
        (Fin.append (m := k+1) (n := l+1) x y) =
      brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState α s x *
      brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState
        (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) (x (Fin.last k)))
        (fun j ↦ (t j:ℝ)) y := by
  let r (j : Fin (l+1)) := s (Fin.last k)+(t j:ℝ)
  let L (j : Fin (k+1)) := (s j,x j)
  let R (j : Fin (l+1)) := (r j,y j)
  let R' (j : Fin (l+1)) := ((t j:ℝ),y j)
  have hz : (fun j : Fin ((k+1)+l+1) ↦ (Fin.append (m := k+1) (n := l+1) s r j,
      Fin.append (m := k+1) (n := l+1) x y j)) = Fin.append (m := k+1) (n := l+1) L R := by
    funext i
    refine Fin.addCases (m := k+1) (n := l+1) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [L,R]
  have hR : consecutiveGridProduct (todaRestartStep (n := n)) R = consecutiveGridProduct todaRestartStep R' := by
    unfold consecutiveGridProduct
    apply Finset.prod_congr rfl
    intro j _
    unfold todaRestartStep R R' r
    rw [show s (Fin.last k)+(t j.succ:ℝ)-(s (Fin.last k)+(t j.castSucc:ℝ)) =
      (t j.succ:ℝ)-(t j.castSucc:ℝ) by ring]
  have hLR : todaRestartStep (L (Fin.last k)) (R 0) =
      brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) (x (Fin.last k)) (y 0) := by
    unfold todaRestartStep L R r
    rw [show s (Fin.last k)+(t 0:ℝ)-s (Fin.last k) = (t 0:ℝ) by ring,Real.toNNReal_coe]
  change α (Fin.append (m := k+1) (n := l+1) x y 0) * consecutiveGridProduct (n := (k+1)+l) todaRestartStep
    (fun j ↦ (Fin.append (m := k+1) (n := l+1) s r j,Fin.append (m := k+1) (n := l+1) x y j)) =
    (α (x 0)*consecutiveGridProduct todaRestartStep L) *
      (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) (x (Fin.last k)) (y 0)*
        consecutiveGridProduct todaRestartStep R')
  rw [show Fin.append (m := k+1) (n := l+1) x y 0 = x 0 from Fin.append_left x y 0,
    congrArg (consecutiveGridProduct (n := (k+1)+l) (todaRestartStep (n := n))) hz,
    consecutiveGridProduct_append,hR,hLR]
  ring

/-- Evaluate a finite-start lower path on a grid of elapsed times. -/
@[expose] def oyFiniteStartGridEval {n l : ℕ} (t : Fin (l+1) → ℝ≥0)
    (p : Fin (n+1) → C(ℝ,ℝ)) (j : Fin (l+1)) (i : Fin (n+1)) : ℝ := p i (t j)

theorem measurable_oyFiniteStartGridEval (n : ℕ) {l : ℕ} (t : Fin (l+1) → ℝ≥0) :
    Measurable (oyFiniteStartGridEval (n := n) t) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (t j:ℝ)).comp (measurable_pi_apply i)

set_option maxHeartbeats 900000 in
/-- Given the past observations including the cutoff, the lower row's
future finite grid has the finite-start Toda law from that last row. -/
theorem OYWhittakerTodaGridLaw.split_grid {n : ℕ} {ρ : Measure (Fin (n+1) → C(Ioi (0:ℝ),ℝ))}
    (h : OYWhittakerTodaGridLaw n ρ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] (hP : OYFiniteStartTodaLaw n P)
    {k l : ℕ} (s : Fin (k+1) → Ioi (0:ℝ)) (hs : StrictMono s)
    (t : Fin (l+1) → ℝ≥0) (ht₀ : 0 < t 0) (ht : StrictMono t) :
    let r (j : Fin (l+1)) : Ioi (0:ℝ) := ⟨(s (Fin.last k)).val+(t j:ℝ),
      add_pos_of_pos_of_nonneg (s (Fin.last k)).property (t j).property⟩
    ρ.map (fun p ↦ (oyRankedGridEval s p,oyRankedGridEval r p)) =
      (ρ.map (oyRankedGridEval s)).compProd
        (((P.map (oyFiniteStartGridEval t)).comap (fun p ↦ p (Fin.last k)) (measurable_pi_apply _))) := by
  let X := Fin (n+1) → ℝ
  let D := Fin (k+1) → X
  let Z := Fin (l+1) → X
  let a := (s (Fin.last k)).val
  let r (j : Fin (l+1)) : Ioi (0:ℝ) := ⟨a+(t j:ℝ),add_pos_of_pos_of_nonneg (s (Fin.last k)).property (t j).property⟩
  let u := Fin.append (m := k+1) (n := l+1) s r
  let e (x : D) := x (Fin.last k)
  let S := (P.map (oyFiniteStartGridEval t)).comap e (measurable_pi_apply _)
  let E : (Fin ((k+1)+(l+1)) → X) ≃ᵐ D × Z :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ X) finSumFinEquiv).symm.trans (MeasurableEquiv.sumPiEquivProdPi _)
  obtain ⟨α,mα,hα,hGrid⟩ := h
  have hr : StrictMono r := by
    intro i j hij
    change a+(t i:ℝ) < a+(t j:ℝ)
    have hlt : (t i:ℝ) < (t j:ℝ) := ht hij
    linarith
  have hu : StrictMono u := strictMono_append_of_lt s r hs hr fun i j ↦ by
    have htime : (0:ℝ) < (t j:ℝ) := ht₀.trans_le (ht.monotone (Fin.zero_le j))
    have hi : (s i).val ≤ a := hs.monotone (Fin.le_last i)
    change (s i).val < a+(t j:ℝ)
    linarith
  let f : D → ℝ := brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState (α (s 0).val) (fun j ↦ (s j).val)
  let g (p : D × Z) := brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState
    (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) (e p.1)) (fun j ↦ (t j:ℝ)) p.2
  let d : (Fin ((k+1)+(l+1)) → X) → ℝ := brownianTodaHGridDensity oyTodaHamiltonian
    oyTodaWhittakerGroundState (α (u 0).val) (fun j ↦ (u j).val)
  have mEval := measurable_oyFiniteStartGridEval n t
  let _ : IsMarkovKernel (P.map (oyFiniteStartGridEval t)) := Kernel.IsMarkovKernel.map _ mEval
  let _ : IsMarkovKernel S := inferInstanceAs (IsMarkovKernel ((P.map (oyFiniteStartGridEval t)).comap e _))
  have hf : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    (measurable_brownianTodaHGridDensity _ measurable_oyTodaWhittakerGroundState (mα _) _ (fun _ _ hij ↦ hs hij)).ennreal_ofReal
  have hd : Measurable (fun x ↦ ENNReal.ofReal (d x)) :=
    (measurable_brownianTodaHGridDensity _ measurable_oyTodaWhittakerGroundState (mα _) _ (fun _ _ hij ↦ hu hij)).ennreal_ofReal
  have he : Measurable e := measurable_pi_apply _
  have mH (q : ℝ≥0) (hq : 0 < q) : Measurable (fun p : X × X ↦
      brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState q p.1 p.2) := by
    unfold brownianTodaHTransition
    exact ((measurable_oyTodaWhittakerGroundState.comp measurable_snd).div
      (measurable_oyTodaWhittakerGroundState.comp measurable_fst)).mul (measurable_brownianTodaTransitionDensity hq _)
  have hg : Measurable (fun p ↦ ENNReal.ofReal (g p)) := by
    apply Measurable.ennreal_ofReal
    unfold g brownianTodaHGridDensity
    apply Measurable.mul ((mH (t 0) ht₀).comp ((he.comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd)))
    apply Finset.measurable_prod
    intro j _
    let q := ((t j.succ:ℝ)-(t j.castSucc:ℝ)).toNNReal
    have hlt : (t j.castSucc:ℝ) < (t j.succ:ℝ) := ht Fin.castSucc_lt_succ
    have hq : 0 < q := Real.toNNReal_pos.mpr (sub_pos.mpr hlt)
    have mZ : Measurable (fun p : D × Z ↦ (p.2 j.castSucc,p.2 j.succ)) :=
      ((measurable_pi_apply j.castSucc).comp measurable_snd).prodMk ((measurable_pi_apply j.succ).comp measurable_snd)
    let T₀ (p : X × X) := brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState q p.1 p.2
    have mT₀ : Measurable T₀ := mH q hq
    change Measurable (T₀ ∘ (fun p : D × Z ↦ (p.2 j.castSucc,p.2 j.succ)))
    exact mT₀.comp mZ
  have hS (x : D) : S x = volume.withDensity (fun y ↦ ENNReal.ofReal (g (x,y))) := by
    rw [Kernel.comap_apply,Kernel.map_apply _ mEval]
    exact (hP (e x)).2 l t ht₀ ht
  have hSplit := withDensity_prod_eq_compProd_of_ae_sections (volume : Measure D) (volume : Measure Z)
    (fun x ↦ ENNReal.ofReal (f x)) (fun p ↦ ENNReal.ofReal (g p)) hf hg S (ae_of_all _ hS)
  have hMP : MeasurePreserving E volume ((volume : Measure D).prod (volume : Measure Z)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin (k+1) ⊕ Fin (l+1) ↦ (volume : Measure X))).comp
      (measurePreserving_piCongrLeft (fun _ : Fin ((k+1)+(l+1)) ↦ (volume : Measure X)) finSumFinEquiv).symm
  have hRead : (fun p ↦ (oyRankedGridEval s p,oyRankedGridEval r p)) = E ∘ oyRankedGridEval u := by
    funext p
    apply Prod.ext
    · funext j i
      change p i (s j) = p i (u (Fin.castAdd (l+1) j))
      exact congrArg (fun q : Ioi (0:ℝ) ↦ p i q) (Fin.append_left s r j).symm
    · funext j i
      change p i (r j) = p i (u (Fin.natAdd (k+1) j))
      exact congrArg (fun q : Ioi (0:ℝ) ↦ p i q) (Fin.append_right s r j).symm
  change ρ.map (fun p ↦ (oyRankedGridEval s p,oyRankedGridEval r p)) = (ρ.map (oyRankedGridEval s)).compProd S
  rw [hRead,← Measure.map_map E.measurable (measurable_oyRankedGridEval u),hGrid _ u hu,hGrid _ s hs]
  change (volume.withDensity fun p ↦ ENNReal.ofReal (d p)).map E =
    (volume.withDensity fun p ↦ ENNReal.ofReal (f p)).compProd S
  rw [map_withDensity_eq_of_measurePreserving_equiv E _ _ hMP _ hd,← hSplit]
  congr 1
  funext p
  have hE : E.symm p = Fin.append (m := k+1) (n := l+1) p.1 p.2 := by
    apply E.injective
    rw [E.apply_symm_apply]
    apply Prod.ext
    · funext i
      exact (Fin.append_left p.1 p.2 i).symm
    · funext i
      exact (Fin.append_right p.1 p.2 i).symm
  have huz : (fun j : Fin ((k+1)+l+1) ↦ (u j).val) = Fin.append (m := k+1) (n := l+1) (fun j ↦ (s j).val)
      (fun j ↦ a+(t j:ℝ)) := by
    funext i
    refine Fin.addCases (m := k+1) (n := l+1) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [u,r]
  have h0 : (u 0).val = (s 0).val := congrArg Subtype.val (Fin.append_left s r 0)
  change ENNReal.ofReal (d (E.symm p)) = ENNReal.ofReal (f p.1)*ENNReal.ofReal (g p)
  have hAppend : d (E.symm p) = f p.1 * g p := by
    calc
      _ = d (Fin.append (m := k+1) (n := l+1) p.1 p.2) := congrArg d hE
      _ = brownianTodaHGridDensity (k := (k+1)+l) oyTodaHamiltonian oyTodaWhittakerGroundState
          (α (s 0).val) (Fin.append (m := k+1) (n := l+1) (fun j ↦ (s j).val) (fun j ↦ a+(t j:ℝ)))
          (Fin.append (m := k+1) (n := l+1) p.1 p.2) :=
        congrArg₂ (fun b v ↦ brownianTodaHGridDensity (k := (k+1)+l) oyTodaHamiltonian oyTodaWhittakerGroundState
          (α b) v (Fin.append (m := k+1) (n := l+1) p.1 p.2)) h0 huz
      _ = _ := brownianTodaWhittakerGridDensity_append (α (s 0).val) (fun j ↦ (s j).val) t p.1 p.2
  have hNonneg : 0 ≤ f p.1 := brownianTodaHGridDensity_nonneg _ (fun q ↦ (exp_pos q).le)
    oyTodaWhittakerGroundState_pos (hα _) _ (fun _ _ hij ↦ hs hij) p.1
  exact (congrArg ENNReal.ofReal hAppend).trans (ENNReal.ofReal_mul hNonneg)

end HalfSpaceKPZ.Polymer
