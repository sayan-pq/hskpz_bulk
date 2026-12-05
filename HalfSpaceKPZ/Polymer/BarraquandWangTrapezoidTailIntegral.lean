module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidTailCoordinates
public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidCharacters

/-! # Fubini for the staggered tail at a fixed full-width strip endpoint -/

noncomputable section

public section

open MeasureTheory

set_option maxHeartbeats 1000000

namespace HalfSpaceKPZ.Polymer

/-- The right boundary weight before integrating the coordinates strictly
beyond the last full-width diagonal. The coordinates here are reciprocal logs. -/
@[expose] def bwRightTailWeight :
    (n : ℕ) → ℂ → ℝ → GRSKAnchorDiag (n+1) → BWTail n → ℂ
  | 0,a,r,x,_ => whittakerTerminalLaplace r (whittakerLogCoordinates x) * whittakerLogCharacter a x
  | n+1,a,r,x,q =>
    let v := (bwTailHeadCoordinates n q).1
    let w := (bwTailHeadCoordinates n q).2.1
    whittakerTerminalLaplace r (whittakerLogCoordinates x) *
      (whittakerGiventalLink a (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
        (whittakerBaxterKernel 0 (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
          bwRightTailWeight n a r w (bwTailHeadCoordinates n q).2.2))

private theorem measurable_terminal_laplace {n : ℕ} (r : ℝ) :
    Measurable (fun x : GRSKAnchorDiag (n+1) ↦ whittakerTerminalLaplace r (whittakerLogCoordinates x)) := by
  unfold whittakerTerminalLaplace whittakerLogCoordinates
  exact Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp (by fun_prop))

private theorem measurable_log_character {n : ℕ} (a : ℂ) :
    Measurable (whittakerLogCharacter (n := n) a) := by
  unfold whittakerLogCharacter
  apply Complex.continuous_exp.measurable.comp
  apply measurable_const.mul
  exact Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)

private theorem measurable_givental_log {n : ℕ} (a : ℂ) :
    Measurable (fun z : GRSKAnchorDiag (n+1) × GRSKAnchorDiag n ↦
      whittakerGiventalLink a (whittakerLogCoordinates z.1) (whittakerLogCoordinates z.2)) := by
  unfold whittakerGiventalLink whittakerLogCoordinates
  apply Complex.continuous_exp.measurable.comp
  apply Measurable.sub
  · apply measurable_const.mul
    apply Complex.continuous_ofReal.measurable.comp
    simp only [Real.log_exp]
    fun_prop
  · apply Complex.continuous_ofReal.measurable.comp
    exact Finset.measurable_sum _ fun _ _ ↦ by fun_prop

private theorem measurable_baxter_log_zero {n : ℕ} :
    Measurable (fun z : GRSKAnchorDiag (n+1) × GRSKAnchorDiag (n+1) ↦
      whittakerBaxterKernel 0 (whittakerLogCoordinates z.1) (whittakerLogCoordinates z.2)) := by
  have he (z : GRSKAnchorDiag (n+1) × GRSKAnchorDiag (n+1)) :
      whittakerBaxterKernel 0 (whittakerLogCoordinates z.1) (whittakerLogCoordinates z.2) =
        bwStripLink 0 (-z.1) (-z.2) := by
    unfold bwStripLink
    simp
  simp_rw [he]
  let X := GRSKAnchorDiag (n+1)
  have hn : Measurable (fun z : X × X ↦ (-z.1,-z.2)) :=
    measurable_fst.neg.prodMk measurable_snd.neg
  change Measurable ((fun z : X × X ↦ bwStripLink 0 z.1 z.2) ∘ (fun z : X × X ↦ (-z.1,-z.2)))
  exact (measurable_bwStripLink (n := n) 0).comp hn

theorem measurable_bwRightTailWeight (n : ℕ) (a : ℂ) (r : ℝ) :
    Measurable (fun z : GRSKAnchorDiag (n+1) × BWTail n ↦ bwRightTailWeight n a r z.1 z.2) := by
  induction n with
  | zero =>
    simp only [bwRightTailWeight]
    exact ((measurable_terminal_laplace r).comp measurable_fst).mul
      ((measurable_log_character a).comp measurable_fst)
  | succ n ih =>
    let E := bwTailHeadCoordinates n
    have mE : Measurable (fun z : GRSKAnchorDiag (n+2) × BWTail (n+1) ↦ E z.2) :=
      E.measurable.comp measurable_snd
    have mT := (measurable_terminal_laplace (n := n+1) r).comp
      (measurable_fst : Measurable (fun z : GRSKAnchorDiag (n+2) × BWTail (n+1) ↦ z.1))
    have mG := (measurable_givental_log (n := n+1) a).comp (measurable_fst.prodMk mE.fst)
    have mB := (measurable_baxter_log_zero (n := n)).comp (mE.fst.prodMk mE.snd.fst)
    have mR := ih.comp (mE.snd.fst.prodMk mE.snd.snd)
    exact mT.mul (mG.mul (mB.mul mR))

/-- On every absolutely integrable tail fiber, integrating its independent
coordinates gives exactly the recursive Whittaker right boundary profile. -/
theorem integral_bwRightTailWeight_eq_profile (n : ℕ) (a : ℂ) (r : ℝ)
    (x : GRSKAnchorDiag (n+1)) (hx : Integrable (bwRightTailWeight n a r x)) :
    (∫ q : BWTail n, bwRightTailWeight n a r x q) = whittakerRightTrapezoidProfile n a r x := by
  induction n with
  | zero =>
    have : IsEmpty (BWTailIndex 0) := ⟨fun z ↦ Fin.elim0 z.1⟩
    have hV : (volume : Measure (BWTail 0)).real Set.univ = 1 := by
      change ((Measure.pi (fun _ : BWTailIndex 0 ↦ (volume : Measure ℝ))) Set.univ).toReal = 1
      rw [Measure.pi_univ]
      simp
    simp only [bwRightTailWeight,whittakerRightTrapezoidProfile,integral_const,hV,one_smul]
  | succ n ih =>
    let E := bwTailHeadCoordinates n
    let Y := GRSKAnchorDiag (n+1)
    let Z := BWTail n
    let C := whittakerTerminalLaplace r (whittakerLogCoordinates x)
    let A (v : Y) := whittakerGiventalLink a (whittakerLogCoordinates x) (whittakerLogCoordinates v)
    let B (v w : Y) := whittakerBaxterKernel 0 (whittakerLogCoordinates v) (whittakerLogCoordinates w)
    let F (z : Y × (Y × Z)) := C*(A z.1*(B z.1 z.2.1*bwRightTailWeight n a r z.2.1 z.2.2))
    have mF : Measurable F := by
      have mXA : Measurable (fun v : Y ↦ (x,v)) := measurable_const.prodMk measurable_id
      have mA : Measurable A := by
        change Measurable ((fun z : GRSKAnchorDiag (n+2) × Y ↦ whittakerGiventalLink a
          (whittakerLogCoordinates z.1) (whittakerLogCoordinates z.2)) ∘ (fun v : Y ↦ (x,v)))
        exact (measurable_givental_log (n := n+1) a).comp mXA
      have mB : Measurable (fun z : Y × Y ↦ B z.1 z.2) := measurable_baxter_log_zero
      exact measurable_const.mul ((mA.comp measurable_fst).mul
        ((mB.comp (measurable_fst.prodMk measurable_snd.fst)).mul
          ((measurable_bwRightTailWeight n a r).comp measurable_snd)))
    have hF : Integrable F (volume.prod (volume.prod volume)) := by
      rw [← (measurePreserving_bwTailHeadCoordinates n).map_eq,
        integrable_map_measure mF.aestronglyMeasurable E.measurable.aemeasurable]
      exact hx
    have hE : (∫ q : BWTail (n+1), bwRightTailWeight (n+1) a r x q) =
        ∫ z, F z ∂(volume.prod (volume.prod volume)) := by
      change (∫ q, F (E q)) = _
      exact (measurePreserving_bwTailHeadCoordinates n).integral_comp' F
    rw [hE,integral_prod F hF,whittakerRightTrapezoidProfile]
    change (∫ v : Y, ∫ w : Y × Z, F (v,w) ∂(volume.prod volume)) =
      C*(∫ v : Y, A v*∫ w : Y, B v w*whittakerRightTrapezoidProfile n a r w)
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hF.prod_right_ae] with v hv
    rw [integral_prod _ hv,← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv.prod_right_ae] with w hw
    let b := C*(A v*B v w)
    have hb : b ≠ 0 := by
      unfold b C A B whittakerTerminalLaplace whittakerGiventalLink whittakerBaxterKernel
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    have hFn (q : Z) : F (v,w,q) = b*bwRightTailWeight n a r w q := by
      dsimp [F,b]
      ring
    have hw' : Integrable (bwRightTailWeight n a r w) := by
      change Integrable (fun q : Z ↦ F (v,w,q)) at hw
      simp_rw [hFn] at hw
      have he := hw.const_mul b⁻¹
      simpa only [← mul_assoc,inv_mul_cancel₀ hb,one_mul] using he
    change (∫ q : Z, F (v,w,q)) = C*(A v*(B v w*whittakerRightTrapezoidProfile n a r w))
    simp_rw [hFn]
    rw [integral_const_mul,ih w hw']
    dsimp [b]
    ring

end HalfSpaceKPZ.Polymer
