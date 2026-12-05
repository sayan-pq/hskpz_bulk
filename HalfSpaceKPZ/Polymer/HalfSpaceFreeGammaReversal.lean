module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaPinnedTilt
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity
import HalfSpaceKPZ.Probability.BrownianBridgeDensity

/-! # Time reversal of the finite free alternating bridge -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Insert both endpoints around the interior bridge positions. -/
@[expose] def freeGammaBridgeVertices {m : ℕ} (a b : ℝ) (z : Fin m → ℝ) : Fin (m+2) → ℝ :=
  Fin.cons (α := fun _ => ℝ) a (Fin.snoc (α := fun _ => ℝ) z b)

/-- Pinned free bridge in position coordinates. -/
@[expose] def pinnedFreeGammaPositionLaw (θ : ℝ) (m : ℕ) (initial : Bool) (a b : ℝ) (Z : ℝ≥0∞) :
    Measure (Fin m → ℝ) :=
  volume.withDensity (fun z => (∏ i : Fin (m+1), centeredFreeLogGammaStepDensity θ
    (freeLogGammaOrientation initial i.val)
    (freeGammaBridgeVertices a b z i.succ-freeGammaBridgeVertices a b z i.castSucc))/Z)

theorem freeGammaBridgeVertices_reverse {m : ℕ} (a b : ℝ) (z : Fin m → ℝ) :
    freeGammaBridgeVertices b a (z ∘ Fin.rev) = freeGammaBridgeVertices a b z ∘ Fin.rev := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [freeGammaBridgeVertices]
  · refine Fin.lastCases ?_ (fun j => ?_) i'
    · simp [freeGammaBridgeVertices,Fin.succ_last]
    · have hj : j.castSucc.succ.rev = j.rev.castSucc.succ := by
        apply Fin.ext
        simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
        omega
      rw [Function.comp_apply,hj]
      simp [freeGammaBridgeVertices]

private theorem freeLogGammaOrientation_reverse (initial : Bool) {m : ℕ} (i : Fin (m+1)) :
    freeLogGammaOrientation (freeLogGammaOrientation initial (m+1)) i.val =
      !(freeLogGammaOrientation initial i.rev.val) := by
  have hsum := Fin.add_rev_cast i
  unfold freeLogGammaOrientation
  by_cases hm : (m+1)%2=0 <;> by_cases hi : i.val%2=0
  · simp only [hm,hi,show i.rev.val%2≠0 by omega,ite_true,ite_false,Bool.not_not]
  · simp only [hm,hi,show i.rev.val%2=0 by omega,ite_true,ite_false]
  · simp only [hm,hi,show i.rev.val%2=0 by omega,ite_true,ite_false]
  · simp only [hm,hi,show i.rev.val%2≠0 by omega,ite_false,Bool.not_not]

private theorem centeredFreeLogGammaStepDensity_reverse (θ : ℝ) (forward : Bool) (u : ℝ) :
    centeredFreeLogGammaStepDensity θ (!forward) (-u) = centeredFreeLogGammaStepDensity θ forward u := by
  cases forward <;> simp [centeredFreeLogGammaStepDensity]

/-- The pinned position density reverses exactly, with the initial parity of the
reversed walk given by the old terminal site. The same normalizer suffices. -/
theorem map_reverse_pinnedFreeGammaPositionLaw (θ : ℝ) (m : ℕ) (initial : Bool) (a b : ℝ) (Z : ℝ≥0∞) :
    (pinnedFreeGammaPositionLaw θ m initial a b Z).map (fun z => z ∘ Fin.rev) =
    pinnedFreeGammaPositionLaw θ m (freeLogGammaOrientation initial (m+1)) b a Z := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) (Fin.revPerm : Fin m ≃ Fin m)
  have hE (z : Fin m → ℝ) : E z = z ∘ Fin.rev := by
    funext i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (Fin.revPerm : Fin m ≃ Fin m)
      (β := fun _ => ℝ) z i.rev
    simpa only [E,Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev] using h
  have hv := volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) (Fin.revPerm : Fin m ≃ Fin m)
  let W (z : Fin m → ℝ) := (∏ i : Fin (m+1), centeredFreeLogGammaStepDensity θ
    (freeLogGammaOrientation (freeLogGammaOrientation initial (m+1)) i.val)
    (freeGammaBridgeVertices b a z i.succ-freeGammaBridgeVertices b a z i.castSucc))/Z
  have hW : Measurable W := by
    apply Measurable.div_const
    apply Finset.measurable_fun_prod
    intro i _
    apply (measurable_centeredFreeLogGammaStepDensity _ _).comp
    have h (j : Fin (m+2)) : Measurable fun z : Fin m → ℝ => freeGammaBridgeVertices b a z j := by
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [freeGammaBridgeVertices]
      · refine Fin.lastCases ?_ (fun k => ?_) j'
        · simp [freeGammaBridgeVertices]
        · simpa [freeGammaBridgeVertices] using (measurable_pi_apply k : Measurable fun z : Fin m → ℝ => z k)
    exact (h _).sub (h _)
  have hMatch (z : Fin m → ℝ) : (∏ i : Fin (m+1), centeredFreeLogGammaStepDensity θ
      (freeLogGammaOrientation initial i.val)
      (freeGammaBridgeVertices a b z i.succ-freeGammaBridgeVertices a b z i.castSucc))/Z = W (E z) := by
    unfold W
    rw [hE,freeGammaBridgeVertices_reverse]
    congr 1
    apply Fintype.prod_equiv Fin.revPerm
    intro i
    simp only [Fin.revPerm_apply,freeLogGammaOrientation_reverse,Fin.rev_rev,Function.comp_apply,
      Fin.rev_succ,Fin.rev_castSucc]
    have he := centeredFreeLogGammaStepDensity_reverse θ (freeLogGammaOrientation initial i.val)
      (freeGammaBridgeVertices a b z i.succ-freeGammaBridgeVertices a b z i.castSucc)
    rw [neg_sub] at he
    exact he.symm
  unfold pinnedFreeGammaPositionLaw
  change (volume.withDensity _).map (fun z => z ∘ Fin.rev) = volume.withDensity W
  rw [show (fun z : Fin m → ℝ => z ∘ Fin.rev) = E from funext (fun z => (hE z).symm)]
  simp_rw [hMatch]
  exact map_withDensity_of_comp hv W hW

/-- The free increments before the final pinned edge. -/
@[expose] def freeGammaBridgeIncrements {m : ℕ} (a : ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  let v := Fin.cons (α := fun _ => ℝ) a z
  v i.succ-v i.castSucc

theorem measurePreserving_freeGammaBridgeIncrements (m : ℕ) (a : ℝ) :
    MeasurePreserving (freeGammaBridgeIncrements (m := m) a) volume volume := by
  let e (i : Fin m) := if i.val=0 then -a else 0
  have he : MeasurePreserving (fun x : Fin m → ℝ => x+e) volume volume :=
    measurePreserving_add_right volume e
  have hc := he.comp (firstDifferenceMatrix_measurePreserving m)
  convert hc using 1
  funext z i
  change freeGammaBridgeIncrements a z i = (firstDifferenceMatrix m).mulVec z i + e i
  rw [firstDifferenceMatrix_mulVec_eval]
  dsimp only [freeGammaBridgeIncrements,e]
  rw [Fin.cons_succ]
  by_cases hi : i.val=0
  · have hj : i.castSucc=0 := Fin.ext hi
    simp [hi,hj,sub_eq_add_neg]
  · have hj : i.castSucc=(⟨i.val-1,by omega⟩ : Fin m).succ := by
      apply Fin.ext
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega
    rw [hj,Fin.cons_succ]
    simp [hi]

theorem sum_freeGammaBridgeVertices_increments {m : ℕ} (a b : ℝ) (z : Fin m → ℝ) :
    ∑ i : Fin (m+1), (freeGammaBridgeVertices a b z i.succ-freeGammaBridgeVertices a b z i.castSucc) = b-a := by
  let v := freeGammaBridgeVertices a b z
  have he := (Fin.sum_univ_succ v).symm.trans (Fin.sum_univ_castSucc v)
  change ∑ i : Fin (m+1), (v i.succ-v i.castSucc) = b-a
  rw [Finset.sum_sub_distrib]
  have h₀ : v 0 = a := rfl
  have h₁ : v (Fin.last (m+1)) = b := by simp [v,freeGammaBridgeVertices]
  linarith

theorem freeGammaBridgeVertices_castSucc {m : ℕ} (a b : ℝ) (z : Fin m → ℝ) (j : Fin (m+1)) :
    freeGammaBridgeVertices a b z j.castSucc = Fin.cons (α := fun _ => ℝ) a z j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · simp [freeGammaBridgeVertices,Fin.castSucc_succ]

/-- Position coordinates and increment coordinates describe the same finite
free bridge, with the inclusive alternating edge conventions. -/
theorem map_freeGammaBridgeIncrements_pinnedFreeGammaPositionLaw (θ : ℝ) (m : ℕ)
    (initial : Bool) (a b : ℝ) (Z : ℝ≥0∞) :
    (pinnedFreeGammaPositionLaw θ m initial a b Z).map (freeGammaBridgeIncrements a) =
      pinnedFreeGammaIncrementLaw θ m initial (b-a) Z := by
  let v (z : Fin m → ℝ) := freeGammaBridgeVertices a b z
  let W (x : Fin m → ℝ) := (∏ i : Fin m, centeredFreeLogGammaStepDensity θ
    (freeLogGammaOrientation initial i.val) (x i))*centeredFreeLogGammaStepDensity θ
      (freeLogGammaOrientation initial m) (b-a-∑ i,x i)/Z
  have hW : Measurable W := by
    apply Measurable.div_const
    apply Measurable.mul
    · exact Finset.measurable_fun_prod _ (fun i _ => (measurable_centeredFreeLogGammaStepDensity _ _).comp
        (measurable_pi_apply i))
    · exact (measurable_centeredFreeLogGammaStepDensity _ _).comp (measurable_const.sub
        (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)))
  have hStep (z : Fin m → ℝ) (i : Fin m) : v z i.castSucc.succ-v z i.castSucc.castSucc =
      freeGammaBridgeIncrements a z i := by
    rw [←Fin.castSucc_succ]
    unfold v freeGammaBridgeIncrements
    rw [freeGammaBridgeVertices_castSucc,freeGammaBridgeVertices_castSucc]
  have hLast (z : Fin m → ℝ) : v z (Fin.last m).succ-v z (Fin.last m).castSucc =
      b-a-∑ i,freeGammaBridgeIncrements a z i := by
    have he := sum_freeGammaBridgeVertices_increments a b z
    change ∑ i : Fin (m+1), (v z i.succ-v z i.castSucc) = b-a at he
    rw [Fin.sum_univ_castSucc] at he
    simp_rw [hStep] at he
    linarith
  unfold pinnedFreeGammaPositionLaw pinnedFreeGammaIncrementLaw
  change (volume.withDensity _).map (freeGammaBridgeIncrements a) = volume.withDensity W
  have hEq (z : Fin m → ℝ) : (∏ i : Fin (m+1), centeredFreeLogGammaStepDensity θ
      (freeLogGammaOrientation initial i.val) (v z i.succ-v z i.castSucc))/Z =
      W (freeGammaBridgeIncrements a z) := by
    unfold W
    rw [Fin.prod_univ_castSucc]
    simp_rw [hStep,hLast,Fin.val_castSucc,Fin.val_last]
  change (volume.withDensity (fun z : Fin m → ℝ => (∏ i : Fin (m+1), centeredFreeLogGammaStepDensity θ
    (freeLogGammaOrientation initial i.val) (v z i.succ-v z i.castSucc))/Z)).map (freeGammaBridgeIncrements a) = _
  rw [funext hEq]
  exact map_withDensity_of_comp (measurePreserving_freeGammaBridgeIncrements m a) W hW

/-- The normalizing mass of the unweighted position-coordinate bridge. -/
theorem pinnedFreeGammaPositionLaw_univ_one {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 0 < m)
    (initial : Bool) (a b : ℝ) :
    pinnedFreeGammaPositionLaw θ m initial a b 1 Set.univ =
       ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+1)/2) ((m+1)%2!=0) initial (b-a)) := by
  let f := freeGammaBridgeIncrements (m := m) a
  have hf := (measurePreserving_freeGammaBridgeIncrements m a).measurable
  have he := congrArg (fun μ : Measure (Fin m → ℝ) => μ Set.univ)
    (map_freeGammaBridgeIncrements_pinnedFreeGammaPositionLaw θ m initial a b 1)
  rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,
    pinnedFreeGammaIncrementLaw_eq_withDensity_product hθ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  simpa only [div_one,lintegral_centeredFreeLogGammaStepDensity_eq_block hθ initial m hm] using he

/-- The total displacement density is unchanged by swapping the two endpoint
heights and reversing the orientation at the terminal site. -/
theorem freeLogGammaBlockDensity_reverse {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 0 < m)
    (initial : Bool) (a b : ℝ) :
    ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+1)/2) ((m+1)%2!=0) initial (b-a)) =
    ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+1)/2) ((m+1)%2!=0)
      (freeLogGammaOrientation initial (m+1)) (a-b)) := by
  rw [←pinnedFreeGammaPositionLaw_univ_one hθ hm initial a b,
    ←pinnedFreeGammaPositionLaw_univ_one hθ hm (freeLogGammaOrientation initial (m+1)) b a,
    ←map_reverse_pinnedFreeGammaPositionLaw θ m initial a b 1,Measure.map_apply _ MeasurableSet.univ,
    Set.preimage_univ]
  exact Measurable.of_eval fun i => measurable_pi_apply i.rev

end HalfSpaceKPZ.Polymer
