module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceShape
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The coercive small-time Whittaker energy at width three -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Upper entrance profile with its centered perturbations. -/
@[expose] def oyRankThreeEntranceTop (t : ℝ) (δ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2*log t-log 2+δ 0,δ 1,-2*log t+log 2+δ 2]

/-- Center the two hidden coordinates by their own entrance scale. -/
@[expose] def oyRankThreeEntranceMiddle (t : ℝ) (p : ℝ × ℝ × ℝ) : Fin 2 → ℝ :=
  ![log t+p.1,-log t+p.2.1]

/-- The entire hidden triangle energy after multiplying it by the
positive entrance time. -/
@[expose] def oyRankThreeEntranceEnergy (δ : Fin 3 → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  2*exp (p.1-δ 0)+exp (δ 1-p.1)+exp (p.2.1-δ 1)+2*exp (δ 2-p.2.1)+
    exp (p.2.2-p.1)+exp (p.2.1-p.2.2)

/-- The exact Whittaker energy, with both hidden rows included, has
this centered form. -/
theorem oyRankThreeEntranceEnergy_eq_whittaker {t : ℝ} (ht : 0 < t)
    (δ : Fin 3 → ℝ) (p : ℝ × ℝ × ℝ) :
    t*(whittakerGiventalLogEnergy (oyRankThreeEntranceTop t δ) (oyRankThreeEntranceMiddle t p)+
      whittakerGiventalLogEnergy (oyRankThreeEntranceMiddle t p) (fun _ : Fin 1 ↦ p.2.2)) =
        oyRankThreeEntranceEnergy δ p := by
  unfold whittakerGiventalLogEnergy
  rw [Fin.sum_univ_two,Fin.sum_univ_one]
  change t*((exp (log t+p.1-(2*log t-log 2+δ 0))+exp (δ 1-(log t+p.1))+
      (exp (-log t+p.2.1-δ 1)+exp (-2*log t+log 2+δ 2-(-log t+p.2.1))))+
      (exp (p.2.2-(log t+p.1))+exp (-log t+p.2.1-p.2.2))) = _
  have h (x : ℝ) : t*exp (x-log t) = exp x := by
    rw [exp_sub,exp_log ht]
    field_simp
  have h₂ (x : ℝ) : t*exp (x+log 2-log t) = 2*exp x := by
    rw [h,exp_add,exp_log (show (0:ℝ) < 2 by norm_num),mul_comm]
  rw [show log t+p.1-(2*log t-log 2+δ 0) = p.1-δ 0+log 2-log t by ring,
    show δ 1-(log t+p.1) = δ 1-p.1-log t by ring,
    show -log t+p.2.1-δ 1 = p.2.1-δ 1-log t by ring,
    show -2*log t+log 2+δ 2-(-log t+p.2.1) = δ 2-p.2.1+log 2-log t by ring,
    show p.2.2-(log t+p.1) = p.2.2-p.1-log t by ring,
    show -log t+p.2.1-p.2.2 = p.2.1-p.2.2-log t by ring]
  simp only [mul_add,h₂ (p.1-δ 0),h₂ (δ 2-p.2.1),h,oyRankThreeEntranceEnergy]
  ring

theorem continuous_oyRankThreeEntranceEnergy :
    Continuous (fun p : (Fin 3 → ℝ) × (ℝ × ℝ × ℝ) ↦ oyRankThreeEntranceEnergy p.1 p.2) := by
  unfold oyRankThreeEntranceEnergy
  fun_prop

@[simp] theorem oyRankThreeEntranceEnergy_zero : oyRankThreeEntranceEnergy 0 0 = 8 := by
  simp [oyRankThreeEntranceEnergy]
  norm_num

private def expRemainder (x : ℝ) : ℝ := exp x-x-1

private theorem expRemainder_nonneg (x : ℝ) : 0 ≤ expRemainder x := by
  unfold expRemainder
  linarith [add_one_le_exp x]

private theorem expRemainder_pos {x : ℝ} (hx : x ≠ 0) : 0 < expRemainder x := by
  unfold expRemainder
  linarith [add_one_lt_exp hx]

private theorem monotoneOn_expRemainder : MonotoneOn expRemainder (Ici 0) := by
  have hD : Differentiable ℝ expRemainder := by unfold expRemainder; fun_prop
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hD.continuous.continuousOn hD.differentiableOn
  intro x hx
  have hx' : 0 ≤ x := (interior_subset hx : x ∈ Ici 0)
  have hd : HasDerivAt expRemainder (exp x-1) x :=
    ((hasDerivAt_exp x).sub (hasDerivAt_id x)).sub_const 1
  rw [hd.deriv]
  exact sub_nonneg.mpr (one_le_exp hx')

private theorem antitoneOn_expRemainder : AntitoneOn expRemainder (Iic 0) := by
  have hD : Differentiable ℝ expRemainder := by unfold expRemainder; fun_prop
  apply antitoneOn_of_deriv_nonpos (convex_Iic _) hD.continuous.continuousOn hD.differentiableOn
  intro x hx
  have hx' : x ≤ 0 := (interior_subset hx : x ∈ Iic 0)
  have hd : HasDerivAt expRemainder (exp x-1) x :=
    ((hasDerivAt_exp x).sub (hasDerivAt_id x)).sub_const 1
  rw [hd.deriv]
  exact sub_nonpos.mpr (exp_le_one_iff.mpr hx')

private theorem entranceEnergy_zero_remainders (p : ℝ × ℝ × ℝ) :
    oyRankThreeEntranceEnergy 0 p = 8+
      2*expRemainder p.1+expRemainder (-p.1)+expRemainder p.2.1+2*expRemainder (-p.2.1)+
      expRemainder (p.2.2-p.1)+expRemainder (p.2.1-p.2.2) := by
  simp only [oyRankThreeEntranceEnergy,Pi.zero_apply,sub_zero,zero_sub,expRemainder]
  ring

/-- The centered limiting energy has its minimum at zero and a
positive energy gap outside every neighborhood of zero. -/
theorem exists_gap_oyRankThreeEntranceEnergy (ε : ℝ) (hε : 0 < ε) :
    ∃ g > 0, ∀ p : ℝ × ℝ × ℝ, ε ≤ ‖p‖ → 8+g ≤ oyRankThreeEntranceEnergy 0 p := by
  let r := ε/2
  let g := min (expRemainder r) (expRemainder (-r))
  have hr : 0 < r := by dsimp [r]; positivity
  have hgr : 0 < g := lt_min (expRemainder_pos hr.ne') (expRemainder_pos (neg_ne_zero.mpr hr.ne'))
  have hg (x : ℝ) (hx : r ≤ |x|) : g ≤ expRemainder x := by
    by_cases hx₀ : 0 ≤ x
    · exact (min_le_left _ _).trans (monotoneOn_expRemainder hr.le hx₀ (by simpa [abs_of_nonneg hx₀] using hx))
    · have hx₁ : x ≤ 0 := le_of_not_ge hx₀
      rw [abs_of_nonpos hx₁] at hx
      exact (min_le_right _ _).trans (antitoneOn_expRemainder hx₁ (neg_nonpos.mpr hr.le) (by linarith))
  refine ⟨g,hgr,?_⟩
  intro p hp
  obtain ⟨a,b,c⟩ := p
  have hValues : r ≤ |a| ∨ r ≤ |b| ∨ r ≤ |c-a| := by
    by_contra! h
    have hc : |c| < ε := by
      have hTriangle : |c| ≤ |c-a|+|a| := by
        simpa only [sub_add_cancel] using (abs_add_le (c-a) a)
      dsimp [r] at h
      linarith [h.1,h.2.2]
    have ha : |a| < ε := by dsimp [r] at h; linarith [h.1]
    have hb : |b| < ε := by dsimp [r] at h; linarith [h.2.1]
    simp only [Prod.norm_def,Real.norm_eq_abs] at hp
    exact (not_lt_of_ge hp) (max_lt ha (max_lt hb hc))
  rw [entranceEnergy_zero_remainders]
  have hN (x : ℝ) := expRemainder_nonneg x
  rcases hValues with h | h | h
  · linarith [hg a h,hN a,hN (-a),hN b,hN (-b),hN (c-a),hN (b-c)]
  · linarith [hg b h,hN a,hN (-a),hN b,hN (-b),hN (c-a),hN (b-c)]
  · linarith [hg (c-a) h,hN a,hN (-a),hN b,hN (-b),hN (c-a),hN (b-c)]

/-- The energy grows at least linearly in the hidden offsets. -/
theorem norm_le_oyRankThreeEntranceEnergy (p : ℝ × ℝ × ℝ) :
    ‖p‖ ≤ oyRankThreeEntranceEnergy 0 p := by
  obtain ⟨a,b,c⟩ := p
  simp only [Prod.norm_def,Real.norm_eq_abs,oyRankThreeEntranceEnergy,Pi.zero_apply,sub_zero,zero_sub]
  have h (x : ℝ) := add_one_le_exp x
  have hp (x : ℝ) := (exp_pos x).le
  have hA : |a| ≤ 2*exp a+exp (-a)+exp b+2*exp (-b)+exp (c-a)+exp (b-c) := by
    apply abs_le.mpr
    constructor <;> linarith [h a,h (-a),hp a,hp (-a),hp b,hp (-b),hp (c-a),hp (b-c)]
  have hB : |b| ≤ 2*exp a+exp (-a)+exp b+2*exp (-b)+exp (c-a)+exp (b-c) := by
    apply abs_le.mpr
    constructor <;> linarith [h b,h (-b),hp a,hp (-a),hp b,hp (-b),hp (c-a),hp (b-c)]
  have hC : |c| ≤ 2*exp a+exp (-a)+exp b+2*exp (-b)+exp (c-a)+exp (b-c) := by
    apply abs_le.mpr
    constructor <;> linarith [h a,h (c-a),h (-b),h (b-c),hp a,hp (-a),hp b,hp (-b),hp (c-a),hp (b-c)]
  exact max_le hA (max_le hB hC)

/-- A uniformly small upper perturbation changes the scaled energy by
at most the corresponding multiplicative exponential factors. -/
theorem oyRankThreeEntranceEnergy_bounds (δ : Fin 3 → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hδ : ∀ i, |δ i| ≤ η) (p : ℝ × ℝ × ℝ) :
    exp (-η)*oyRankThreeEntranceEnergy 0 p ≤ oyRankThreeEntranceEnergy δ p ∧
      oyRankThreeEntranceEnergy δ p ≤ exp η*oyRankThreeEntranceEnergy 0 p := by
  have expBounds (x d : ℝ) (hd : |d| ≤ η) : exp (-η)*exp x ≤ exp (x+d) ∧ exp (x+d) ≤ exp η*exp x := by
    rw [← exp_add,← exp_add]
    exact ⟨exp_le_exp.mpr (by linarith [(abs_le.mp hd).1]),exp_le_exp.mpr (by linarith [(abs_le.mp hd).2])⟩
  have hA := expBounds p.1 (-δ 0) (by simpa only [abs_neg] using hδ 0)
  have hB := expBounds (-p.1) (δ 1) (hδ 1)
  have hC := expBounds p.2.1 (-δ 1) (by simpa only [abs_neg] using hδ 1)
  have hD := expBounds (-p.2.1) (δ 2) (hδ 2)
  have hE := expBounds (p.2.2-p.1) 0 (by simpa using hη)
  have hF := expBounds (p.2.1-p.2.2) 0 (by simpa using hη)
  simp only [neg_add_eq_sub,add_zero] at hB hD hE hF
  unfold oyRankThreeEntranceEnergy
  simp only [sub_eq_add_neg] at hB hD hE hF
  simp only [Pi.zero_apply,sub_eq_add_neg,neg_zero,add_zero,zero_add]
  constructor
  · nlinarith only [hA.1,hB.1,hC.1,hD.1,hE.1,hF.1]
  · nlinarith only [hA.2,hB.2,hC.2,hD.2,hE.2,hF.2]

end HalfSpaceKPZ.Polymer
