module

public import HalfSpaceKPZ.Polymer.BarraquandWangBaxterTransform
public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidIntegral

/-! # Integrating the equal-width Baxter strip by iteration -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

set_option maxHeartbeats 450000

namespace HalfSpaceKPZ.Polymer

private def bwStripFirstIndexEquiv (n h : ℕ) :
    (Fin (h+2) × Fin (n+1)) ≃ Fin (n+1) ⊕ (Fin (h+1) × Fin (n+1)) where
  toFun v := Fin.cases (.inl v.2) (fun e ↦ .inr (e,v.2)) v.1
  invFun
    | .inl j => (0,j)
    | .inr (e,j) => (e.succ,j)
  left_inv := by rintro ⟨e,j⟩; refine Fin.cases ?_ (fun _ ↦ ?_) e <;> simp
  right_inv := by rintro (j | ⟨e,j⟩) <;> simp

private def bwStripFirstCoordinates (n h : ℕ) :
    BWStrip n (h+1) ≃ᵐ (GRSKAnchorDiag (n+1) × BWStrip n h) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwStripFirstIndexEquiv n h)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))

private theorem measurePreserving_bwStripFirstCoordinates (n h : ℕ) :
    MeasurePreserving (bwStripFirstCoordinates n h) volume (volume.prod volume) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ (Fin (h+1) × Fin (n+1)) ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft _ (bwStripFirstIndexEquiv n h))

private theorem bwStripFirstCoordinates_eval (n h : ℕ) (z : BWStrip n (h+1))
    (b : Fin (n+1) ⊕ (Fin (h+1) × Fin (n+1))) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwStripFirstIndexEquiv n h) z b =
      z ((bwStripFirstIndexEquiv n h).symm b) := by
  have he := MeasurableEquiv.piCongrLeft_apply_apply (bwStripFirstIndexEquiv n h)
    (β := fun _ ↦ ℝ) z ((bwStripFirstIndexEquiv n h).symm b)
  rw [(bwStripFirstIndexEquiv n h).apply_symm_apply] at he
  exact he

private theorem bwStripFirstCoordinates_first {n h : ℕ} (z : BWStrip n (h+1)) :
    (bwStripFirstCoordinates n h z).1 = bwStripDiagonal z 0 := by
  funext j
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwStripFirstIndexEquiv n h) z (Sum.inl j) = _
  exact bwStripFirstCoordinates_eval n h z (Sum.inl j)

private theorem bwStripFirstCoordinates_tail {n h : ℕ} (z : BWStrip n (h+1)) (e : Fin (h+1)) :
    bwStripDiagonal (bwStripFirstCoordinates n h z).2 e = bwStripDiagonal z e.succ := by
  funext j
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwStripFirstIndexEquiv n h) z (Sum.inr (e,j)) = _
  exact bwStripFirstCoordinates_eval n h z (Sum.inr (e,j))

private theorem bwStripWeight_first {n h : ℕ} (p : ℝ) (z : BWStrip n (h+1)) :
    bwStripWeight p z = bwStripLink p (bwStripDiagonal z 0)
        (bwStripDiagonal (bwStripFirstCoordinates n h z).2 0) *
      bwStripWeight p (bwStripFirstCoordinates n h z).2 := by
  unfold bwStripWeight
  rw [Fin.prod_univ_succ]
  simp only [bwStripFirstCoordinates_tail]
  congr 2

private def bwStripOnlyIndexEquiv (n : ℕ) :
    (Fin 1 × Fin (n+1)) ≃ Fin (n+1) := Equiv.uniqueProd _ _

private theorem measurePreserving_bwStripOnly (n : ℕ) :
    MeasurePreserving (bwStripDiagonal (n := n) (h := 0) · 0) volume volume := by
  let E := bwStripOnlyIndexEquiv n
  have he : (bwStripDiagonal (n := n) (h := 0) · 0) =
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) E := by
    funext z j
    have h := MeasurableEquiv.piCongrLeft_apply_apply E (β := fun _ ↦ ℝ) z (E.symm j)
    rw [E.apply_symm_apply] at h
    exact h.symm
  rw [he]
  exact volume_measurePreserving_piCongrLeft _ E

/-- The terminal profile transferred to the first strip diagonal by iterating
one right-oriented Baxter link per equal-rank step. -/
@[expose] def bwStripRightIterate {n : ℕ} (p : ℝ) :
    ℕ → (GRSKAnchorDiag (n+1) → ℂ) → GRSKAnchorDiag (n+1) → ℂ
  | 0,f => f
  | k+1,f => bwStripRightStep p (bwStripRightIterate p k f)

theorem measurable_bwStripRightIterate {n h : ℕ} (p : ℝ) {f : GRSKAnchorDiag (n+1) → ℂ}
    (mf : Measurable f) : Measurable (bwStripRightIterate p h f) := by
  induction h with
  | zero => exact mf
  | succ h ih => exact measurable_bwStripRightStep p ih

theorem memLp_bwStripRightIterate {n h : ℕ} {p : ℝ} (hp : 0 < p) {f : GRSKAnchorDiag (n+1) → ℂ}
    (mf : Measurable f) (hf : MemLp f 2 (volume : Measure (GRSKAnchorDiag (n+1)))) :
    MemLp (bwStripRightIterate p h f) 2 (volume : Measure (GRSKAnchorDiag (n+1))) := by
  induction h with
  | zero => exact hf
  | succ h ih => exact (memLp_bwStripRightStep hp (measurable_bwStripRightIterate p mf) ih).2

theorem bwStripRightIterate_envelope_transform {n h : ℕ} {p : ℝ} (hp : 0 < p)
    {f : GRSKAnchorDiag (n+1) → ℂ} (mf : Measurable f)
    (hf : Integrable (fun y ↦ ‖f y‖*‖grskImaginaryWhittaker (fun _ ↦ 0) y‖)) :
    Integrable (fun x ↦ ‖bwStripRightIterate p h f x‖*‖grskImaginaryWhittaker (fun _ ↦ 0) x‖) ∧
      ∀ ξ : Fin (n+1) → ℝ,
        grskWhittakerTransform (bwStripRightIterate p h f) ξ =
          (∏ i, Complex.Gamma ((p:ℂ)+(ξ i:ℂ)*Complex.I))^h*grskWhittakerTransform f ξ := by
  induction h with
  | zero => exact ⟨hf,fun ξ ↦ by simp [bwStripRightIterate]⟩
  | succ h ih =>
    obtain ⟨hi,hT⟩ := bwStripRightStep_envelope_transform hp
      (measurable_bwStripRightIterate p mf) ih.1
    refine ⟨hi,fun ξ ↦ ?_⟩
    simp only [bwStripRightIterate,hT,ih.2,pow_succ]
    ring

/-- A joint integrable physical strip density equals the pairing with the
iterated right profile. -/
theorem integral_bwStripWeight_eq_iterate {n h : ℕ} (p : ℝ)
    (A B : GRSKAnchorDiag (n+1) → ℂ) (mA : Measurable A) (mB : Measurable B)
    (hW : Integrable (fun z : BWStrip n h ↦
      A (bwStripDiagonal z 0)*bwStripWeight p z*B (bwStripDiagonal z (Fin.last h)))) :
    (∫ z : BWStrip n h, A (bwStripDiagonal z 0)*bwStripWeight p z*B (bwStripDiagonal z (Fin.last h))) =
      ∫ d, A d*bwStripRightIterate p h B d := by
  induction h generalizing A with
  | zero =>
    let E := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwStripOnlyIndexEquiv n)
    have hE : MeasurePreserving E volume volume := by
      convert measurePreserving_bwStripOnly n using 1
      funext z j
      have h := MeasurableEquiv.piCongrLeft_apply_apply (bwStripOnlyIndexEquiv n)
        (β := fun _ ↦ ℝ) z ((bwStripOnlyIndexEquiv n).symm j)
      rw [(bwStripOnlyIndexEquiv n).apply_symm_apply] at h
      exact h
    simp only [bwStripWeight,Finset.univ_eq_empty,Finset.prod_empty,mul_one,bwStripRightIterate,
      show Fin.last 0 = (0:Fin 1) from rfl]
    exact hE.integral_comp' (fun d ↦ A d*B d)
  | succ h ih =>
    let X := GRSKAnchorDiag (n+1)
    let E := bwStripFirstCoordinates n h
    let F (z : X × BWStrip n h) := (A z.1*bwStripLink p z.1 (bwStripDiagonal z.2 0)) *
      bwStripWeight p z.2*B (bwStripDiagonal z.2 (Fin.last h))
    have mF : Measurable F := by
      have mK : Measurable (fun z : X × BWStrip n h ↦
          bwStripLink p z.1 (bwStripDiagonal z.2 0)) := by
        let G (z : X × BWStrip n h) := (z.1,bwStripDiagonal z.2 0)
        have mG : Measurable G := measurable_fst.prodMk ((measurable_bwStripDiagonal _).comp measurable_snd)
        change Measurable ((fun xy : X × X ↦ bwStripLink p xy.1 xy.2) ∘ G)
        exact (measurable_bwStripLink (n := n) p).comp mG
      exact ((((mA.comp measurable_fst).mul mK).mul
        ((measurable_bwStripWeight p).comp measurable_snd)).mul
          (mB.comp ((measurable_bwStripDiagonal _).comp measurable_snd)))
    have hE := measurePreserving_bwStripFirstCoordinates n h
    have hF (z : BWStrip n (h+1)) :
        F (E z) = A (bwStripDiagonal z 0)*bwStripWeight p z*B (bwStripDiagonal z (Fin.last (h+1))) := by
      unfold F E
      rw [bwStripWeight_first,bwStripFirstCoordinates_first]
      simp only [bwStripFirstCoordinates_tail]
      rw [show (Fin.last h).succ = Fin.last (h+1) from Fin.ext rfl]
      ring
    have hI : Integrable F (volume.prod volume) := by
      rw [← hE.map_eq,integrable_map_measure mF.aestronglyMeasurable E.measurable.aemeasurable]
      rw [show F ∘ E = _ from funext hF]
      exact hW
    have hChange : (∫ z : BWStrip n (h+1), A (bwStripDiagonal z 0)*bwStripWeight p z*
        B (bwStripDiagonal z (Fin.last (h+1)))) = ∫ z, F z ∂(volume.prod volume) := by
      calc
        _ = ∫ z : BWStrip n (h+1), F (E z) := integral_congr_ae (ae_of_all _ fun z ↦ (hF z).symm)
        _ = _ := hE.integral_comp' F
    rw [hChange,integral_prod F hI]
    refine integral_congr_ae ?_
    filter_upwards [hI.prod_right_ae] with d hd
    let L (y : X) := A d * bwStripLink p d y
    have mL : Measurable L := by
      have mPair : Measurable (fun y : X ↦ (d,y)) := measurable_const.prodMk measurable_id
      have mLink : Measurable (fun y : X ↦ bwStripLink p d y) := by
        change Measurable ((fun z : X × X ↦ bwStripLink p z.1 z.2) ∘ (fun y : X ↦ (d,y)))
        exact (measurable_bwStripLink (n := n) p).comp mPair
      exact measurable_const.mul mLink
    change Integrable (fun q : BWStrip n h ↦
      L (bwStripDiagonal q 0)*bwStripWeight p q*B (bwStripDiagonal q (Fin.last h))) at hd
    rw [show (∫ q : BWStrip n h, F (d,q)) = _ from ih L mL hd]
    unfold L
    simp only [bwStripRightIterate,bwStripRightStep,← integral_const_mul,mul_assoc]

end HalfSpaceKPZ.Polymer
