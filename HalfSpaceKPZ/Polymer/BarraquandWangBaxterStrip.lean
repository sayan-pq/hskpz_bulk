module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterL2
public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! # The Baxter strip acts boundedly on square-integrable profiles -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private def bwBareGamma (p y : ℝ) : ℝ := exp (p*y-exp y)

private theorem bwBareGamma_norm_eq (p y : ℝ) :
    ‖complexScaledLogInverseGammaWeight (p:ℂ) 1 (-y)‖ = bwBareGamma p y := by
  simp only [complexScaledLogInverseGammaWeight,bwBareGamma,Complex.norm_exp,Complex.sub_re,
    Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
    neg_neg,one_mul,mul_neg,sub_neg_eq_add]
  congr 1
  ring

private theorem integrable_bwBareGamma {p : ℝ} (hp : 0 < p) :
    Integrable (bwBareGamma p) := by
  have h := integrable_complexScaledLogInverseGammaWeight (by exact hp : 0 < (p:ℂ).re) one_pos
  have h' := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h
  change Integrable (fun y : ℝ ↦ complexScaledLogInverseGammaWeight (p:ℂ) 1 (-y)) at h'
  simpa only [bwBareGamma_norm_eq] using h'.norm

private theorem integral_bwBareGamma {p : ℝ} (hp : 0 < p) :
    (∫ y, bwBareGamma p y) = Real.Gamma p := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he (y : ℝ) : (bwBareGamma p y:ℂ) = complexScaledLogInverseGammaWeight (p:ℂ) 1 (-y) := by
    unfold bwBareGamma complexScaledLogInverseGammaWeight
    rw [Complex.ofReal_exp]
    congr 1
    simp only [neg_neg,one_mul]
    push_cast
    ring
  simp_rw [he]
  have hE : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := Measure.measurePreserving_neg volume
  have hN := hE.integral_comp' (complexScaledLogInverseGammaWeight (p:ℂ) 1)
  rw [show (∫ y : ℝ, complexScaledLogInverseGammaWeight (p:ℂ) 1 (-y)) = _ from hN]
  rw [integral_complexScaledLogInverseGammaWeight (by exact hp : 0 < (p:ℂ).re) one_pos]
  simp [Complex.Gamma_ofReal]

theorem ofReal_norm_bwStripLink {n : ℕ} (p : ℝ) (x y : GRSKAnchorDiag (n+1)) :
    (‖bwStripLink p x y‖:ℂ) = bwStripLink p x y := by
  unfold bwStripLink
  simpa only [Complex.ofReal_re] using
    (ofReal_norm_whittakerBaxterKernel (p:ℂ) (fun i ↦ -x i) (fun i ↦ -y i))

private theorem norm_bwStripLink_le_bareGamma {n : ℕ} (p : ℝ) (x y : GRSKAnchorDiag (n+1)) :
    ‖bwStripLink p x y‖ ≤ ∏ i, bwBareGamma p (x i-y i) := by
  simp only [bwStripLink,whittakerBaxterKernel,whittakerLogCoordinates,bwBareGamma,Complex.norm_exp,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    log_exp,sum_neg_distrib,sub_neg_eq_add,← Real.exp_sub,← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hEdge : 0 ≤ ∑ i : Fin (n+1), if i.val = 0 then 0 else exp (-x i+y (previousIndex i)) := by
    apply sum_nonneg
    intro i _
    split_ifs <;> positivity
  simp_rw [show ∀ i : Fin (n+1), -y i+x i = x i-y i by intro i; ring]
  rw [add_comm (-(∑ i, y i)) (∑ i, x i),← sub_eq_add_neg]
  linarith

private theorem bwStripLink_rowMass {n : ℕ} {p : ℝ} (hp : 0 < p) (x : GRSKAnchorDiag (n+1)) :
    Integrable (fun y ↦ ‖bwStripLink p x y‖) ∧
      (∫ y, ‖bwStripLink p x y‖) ≤ (Real.Gamma p)^(n+1) := by
  let X := GRSKAnchorDiag (n+1)
  let f (z : X) := ∏ i : Fin (n+1), bwBareGamma p (z i)
  let E := (MeasurableEquiv.neg X).trans ((Homeomorph.addRight x).toMeasurableEquiv)
  have hE : MeasurePreserving E volume volume :=
    (measurePreserving_add_right volume x).comp (Measure.measurePreserving_neg volume)
  have hV : Integrable f := Integrable.fintype_prod (fun _ ↦ integrable_bwBareGamma hp)
  have he (y : X) : f (E y) = ∏ i : Fin (n+1), bwBareGamma p (x i-y i) := by
    apply prod_congr rfl
    intro i _
    change bwBareGamma p (-y i+x i) = _
    rw [neg_add_eq_sub]
  have hI := hE.integrable_comp_of_integrable hV
  have hm : Measurable (fun y : X ↦ ‖bwStripLink p x y‖) :=
    ((measurable_bwStripLink p).comp (measurable_const.prodMk measurable_id)).norm
  have hB : Integrable (fun y : X ↦ ‖bwStripLink p x y‖) := hI.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [norm_norm,Function.comp_apply,he]
      exact norm_bwStripLink_le_bareGamma p x y)
  refine ⟨hB,?_⟩
  calc
    _ ≤ ∫ y, f (E y) := integral_mono hB hI (fun y ↦ by rw [he]; exact norm_bwStripLink_le_bareGamma p x y)
    _ = ∫ z, f z := hE.integral_comp' f
    _ = _ := by
      unfold f
      rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin (n+1) ↦ bwBareGamma p)]
      simp only [integral_bwBareGamma hp,prod_const,card_univ,Fintype.card_fin]

private theorem bwStripLink_colMass {n : ℕ} {p : ℝ} (hp : 0 < p) (y : GRSKAnchorDiag (n+1)) :
    Integrable (fun x ↦ ‖bwStripLink p x y‖) ∧
      (∫ x, ‖bwStripLink p x y‖) ≤ (Real.Gamma p)^(n+1) := by
  let X := GRSKAnchorDiag (n+1)
  let f (z : X) := ∏ i : Fin (n+1), bwBareGamma p (z i)
  let E := (Homeomorph.addRight (-y)).toMeasurableEquiv
  have hE : MeasurePreserving E volume volume := measurePreserving_add_right volume (-y)
  have hV : Integrable f := Integrable.fintype_prod (fun _ ↦ integrable_bwBareGamma hp)
  have he (x : X) : f (E x) = ∏ i : Fin (n+1), bwBareGamma p (x i-y i) := rfl
  have hI := hE.integrable_comp_of_integrable hV
  have hm : Measurable (fun x : X ↦ ‖bwStripLink p x y‖) :=
    ((measurable_bwStripLink p).comp (measurable_id.prodMk measurable_const)).norm
  have hB : Integrable (fun x : X ↦ ‖bwStripLink p x y‖) := hI.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [norm_norm,Function.comp_apply,he]
      exact norm_bwStripLink_le_bareGamma p x y)
  refine ⟨hB,?_⟩
  calc
    _ ≤ ∫ x, f (E x) := integral_mono hB hI (fun x ↦ by rw [he]; exact norm_bwStripLink_le_bareGamma p x y)
    _ = ∫ z, f z := hE.integral_comp' f
    _ = _ := by
      unfold f
      rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin (n+1) ↦ bwBareGamma p)]
      simp only [integral_bwBareGamma hp,prod_const,card_univ,Fintype.card_fin]

/-- Integrating one adjacent Baxter link toward the right boundary of the strip. -/
@[expose] def bwStripRightStep {n : ℕ} (p : ℝ) (f : GRSKAnchorDiag (n+1) → ℂ) :
    GRSKAnchorDiag (n+1) → ℂ := fun x ↦ ∫ y, bwStripLink p x y*f y

theorem measurable_bwStripRightStep {n : ℕ} (p : ℝ) {f : GRSKAnchorDiag (n+1) → ℂ}
    (mf : Measurable f) : Measurable (bwStripRightStep p f) :=
  ((measurable_bwStripLink p).mul (mf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem memLp_bwStripRightStep {n : ℕ} {p : ℝ} (hp : 0 < p) {f : GRSKAnchorDiag (n+1) → ℂ}
    (mf : Measurable f) (hf : MemLp f 2 (volume : Measure (GRSKAnchorDiag (n+1)))) :
    (∀ᵐ x ∂(volume : Measure (GRSKAnchorDiag (n+1))), Integrable (fun y ↦ bwStripLink p x y*f y)) ∧
      MemLp (bwStripRightStep p f) 2 (volume : Measure (GRSKAnchorDiag (n+1))) := by
  have h := memLp_integral_of_nonneg_kernel
    (fun z : GRSKAnchorDiag (n+1) × GRSKAnchorDiag (n+1) ↦ ‖bwStripLink p z.1 z.2‖)
    (measurable_bwStripLink p).norm (fun _ ↦ norm_nonneg _) f mf hf
    (bwStripLink_rowMass hp) (bwStripLink_colMass hp)
  change _ ∧ MemLp (fun x ↦ ∫ y, bwStripLink p x y*f y) 2 _
  simpa only [ofReal_norm_bwStripLink] using h

end HalfSpaceKPZ.Polymer
