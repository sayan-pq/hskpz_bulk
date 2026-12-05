module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterLeftSmoothing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-! # Integrability of the triangular exponential envelope of the smoothed left boundary -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- Negative half of the successive log increments, with the first
coordinate measured from zero. -/
@[expose] def whittakerLeftSoftGap {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then -z i/2 else (z (previousIndex i)-z i)/2

/-- A positive exponential character multiplied by a soft penalty on
each downward log increment. -/
@[expose] def whittakerLeftSoftEnvelope {n : ℕ} (c a z : Fin n → ℝ) : ℝ :=
  exp (-(∑ i, c i*z i)-∑ i, a i*exp (whittakerLeftSoftGap z i))

theorem measurable_whittakerLeftSoftEnvelope {n : ℕ} (c a : Fin n → ℝ) :
    Measurable (whittakerLeftSoftEnvelope c a) := by
  unfold whittakerLeftSoftEnvelope
  apply Measurable.exp
  apply Measurable.sub
  · exact (Finset.measurable_sum _ (fun i _ ↦ (measurable_pi_apply i).const_mul _)).neg
  · apply Finset.measurable_sum
    intro i _
    unfold whittakerLeftSoftGap
    split_ifs <;> fun_prop

private theorem integrable_whittakerLeftSoftScalar {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ exp (-c*x-a*exp (-x/2))) := by
  let f (y : ℝ) := exp (-a*exp (-y)-(2*c)*y)
  have he (y : ℝ) : (complexScaledLogInverseGammaWeight ((2*c:ℝ):ℂ) a y).re = f y := by
    unfold f complexScaledLogInverseGammaWeight
    rw [show -((a*exp (-y):ℝ):ℂ) - ((2*c:ℝ):ℂ)*(y:ℂ) =
      ((-a*exp (-y)-(2*c)*y:ℝ):ℂ) by push_cast; ring,← Complex.ofReal_exp,Complex.ofReal_re]
  have hI : Integrable f := by
    have h := (integrable_complexScaledLogInverseGammaWeight
      (by rw [Complex.ofReal_re]; positivity : 0 < (((2*c:ℝ):ℂ)).re) ha).re
    simpa only [RCLike.re_eq_complex_re,he] using h
  have hS := (integrable_comp_mul_left_iff f (R := (2:ℝ)⁻¹) (by norm_num)).mpr hI
  refine hS.congr (ae_of_all _ (fun x ↦ ?_))
  dsimp only [f]
  rw [show -((2:ℝ)⁻¹*x) = -x/2 by ring]
  congr 1
  ring

private theorem whittakerLeftSoftGap_cons_succ {n : ℕ} (s : ℝ) (z : Fin (n+1) → ℝ)
    (i : Fin (n+1)) :
    whittakerLeftSoftGap (Fin.cons s z) i.succ = whittakerLeftSoftGap (fun j ↦ z j-s) i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [whittakerLeftSoftGap,Fin.val_succ,Nat.succ_ne_zero,ite_false,Fin.cons_succ,
      show previousIndex (0 : Fin (n+1)).succ = 0 from Fin.ext rfl,Fin.cons_zero,Fin.val_zero,ite_true]
    ring
  · simp only [whittakerLeftSoftGap,Fin.val_succ,Nat.succ_ne_zero,ite_false,Fin.cons_succ,
      show previousIndex j.succ.succ = j.castSucc.succ from Fin.ext rfl,
      show previousIndex j.succ = j.castSucc from Fin.ext rfl]
    ring

private theorem whittakerLeftSoftEnvelope_cons {n : ℕ} (c a : Fin (n+2) → ℝ)
    (s : ℝ) (z : Fin (n+1) → ℝ) :
    whittakerLeftSoftEnvelope c a (Fin.cons s z) =
      exp (-(∑ i, c i)*s-a 0*exp (-s/2)) *
        whittakerLeftSoftEnvelope (fun i ↦ c i.succ) (fun i ↦ a i.succ) (fun i ↦ z i-s) := by
  unfold whittakerLeftSoftEnvelope
  rw [← exp_add]
  congr 1
  have hC : (∑ i : Fin (n+2), c i*Fin.cons (α := fun _ ↦ ℝ) s z i) =
      c 0*s + ∑ i : Fin (n+1), c i.succ*z i := by
    simpa only [Fin.cons_zero,Fin.cons_succ] using
      Fin.sum_univ_succ (fun i : Fin (n+2) ↦ c i*Fin.cons (α := fun _ ↦ ℝ) s z i)
  have hA : (∑ i : Fin (n+2), a i*exp (whittakerLeftSoftGap (Fin.cons s z) i)) =
      a 0*exp (-s/2) +
        ∑ i : Fin (n+1), a i.succ*exp (whittakerLeftSoftGap (fun j ↦ z j-s) i) := by
    rw [show (∑ i : Fin (n+2), a i*exp (whittakerLeftSoftGap (Fin.cons s z) i)) =
      a 0*exp (whittakerLeftSoftGap (Fin.cons s z) 0) +
        ∑ i : Fin (n+1), a i.succ*exp (whittakerLeftSoftGap (Fin.cons s z) i.succ) from
      Fin.sum_univ_succ (fun i : Fin (n+2) ↦ a i*exp (whittakerLeftSoftGap (Fin.cons s z) i))]
    simp only [whittakerLeftSoftGap_cons_succ,
      show whittakerLeftSoftGap (Fin.cons s z) 0 = -s/2 by simp [whittakerLeftSoftGap]]
  rw [hC,hA,Fin.sum_univ_succ c]
  dsimp only
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul]
  ring

theorem integrable_whittakerLeftSoftEnvelope {n : ℕ} (c a : Fin (n+1) → ℝ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 < a i) :
    Integrable (whittakerLeftSoftEnvelope c a) := by
  induction n with
  | zero =>
    let f (s : ℝ) := exp (-c 0*s-a 0*exp (-s/2))
    have hE : MeasurePreserving (fun z : Fin 1 → ℝ ↦ z 0) volume volume := by
      exact MeasureTheory.measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
    have hi := hE.integrable_comp_of_integrable (integrable_whittakerLeftSoftScalar (hc 0) (ha 0))
    refine hi.congr (ae_of_all _ (fun z ↦ ?_))
    change exp (-c 0*z 0-a 0*exp (-z 0/2)) = whittakerLeftSoftEnvelope c a z
    unfold whittakerLeftSoftEnvelope
    rw [Fin.sum_univ_one (fun i : Fin 1 ↦ c i*z i),
      Fin.sum_univ_one (fun i : Fin 1 ↦ a i*exp (whittakerLeftSoftGap z i))]
    simp only [whittakerLeftSoftGap,Fin.val_zero,ite_true,neg_mul]
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) ↦ ℝ) (0 : Fin (n+2))
    have hE : MeasurePreserving E volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove _ _
    let X := Fin (n+1) → ℝ
    let S (w : ℝ × X) := (w.1,fun i ↦ w.2 i-w.1)
    have hS : MeasurePreserving S (volume.prod volume) (volume.prod volume) := by
      refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
        (g := fun s (z : X) i ↦ z i-s) ?_ ?_
      · exact Measurable.of_eval fun i ↦ (measurable_pi_apply i).comp measurable_snd |>.sub measurable_fst
      · refine ae_of_all _ (fun s ↦ ?_)
        exact (measurePreserving_add_right (volume : Measure X) (fun _ ↦ -s)).map_eq
    let F (z : ℝ × X) := exp (-(∑ i, c i)*z.1-a 0*exp (-z.1/2)) *
      whittakerLeftSoftEnvelope (fun i ↦ c i.succ) (fun i ↦ a i.succ) z.2
    have hcSum : 0 < ∑ i, c i := sum_pos (fun i _ ↦ hc i) ⟨0,mem_univ _⟩
    have hI : Integrable F (volume.prod volume) :=
      (integrable_whittakerLeftSoftScalar hcSum (ha 0)).mul_prod
        (ih _ _ (fun i ↦ hc i.succ) (fun i ↦ ha i.succ))
    have hSE := hS.comp hE
    have hComp := hSE.integrable_comp_of_integrable hI
    refine hComp.congr (ae_of_all _ (fun z ↦ ?_))
    have hz : Fin.cons (E z).1 (E z).2 = z := by
      have hs : ∀ s (x : X), E.symm (s,x) = Fin.cons s x := by
        intro s x
        change Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (n+2)) s x = Fin.cons s x
        rw [Fin.insertNth_zero]
        rfl
      rw [← hs]
      exact E.symm_apply_apply z
    have h := whittakerLeftSoftEnvelope_cons c a (E z).1 (E z).2
    rw [hz] at h
    exact h.symm

theorem memLp_whittakerLeftSoftEnvelope {n : ℕ} (c a : Fin (n+1) → ℝ)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 < a i) :
    MemLp (whittakerLeftSoftEnvelope c a) 2 volume := by
  apply (memLp_two_iff_integrable_sq (measurable_whittakerLeftSoftEnvelope c a).aestronglyMeasurable).mpr
  have hi := integrable_whittakerLeftSoftEnvelope (fun i ↦ 2*c i) (fun i ↦ 2*a i)
    (fun i ↦ mul_pos (by norm_num) (hc i)) (fun i ↦ mul_pos (by norm_num) (ha i))
  refine hi.congr (ae_of_all _ (fun z ↦ ?_))
  change whittakerLeftSoftEnvelope (fun i ↦ 2*c i) (fun i ↦ 2*a i) z = whittakerLeftSoftEnvelope c a z ^ 2
  unfold whittakerLeftSoftEnvelope
  rw [← exp_natCast_mul]
  norm_num
  simp_rw [mul_assoc,← mul_sum]
  ring

end HalfSpaceKPZ.Polymer
