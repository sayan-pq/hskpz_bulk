module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterBoundary
import Mathlib.MeasureTheory.Integral.Pi

/-! # A rank reduction for Baxter kernels with a common input -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

private def sharedBaxterLinear {n : ℕ} (z y : Fin (n+1) → ℝ) : Fin n → ℝ :=
  fun i ↦ (z i.castSucc)⁻¹ + (y i.castSucc)⁻¹

private def sharedBaxterReciprocal {n : ℕ} (z y : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  fun i ↦ z i+y i

private theorem sharedBaxter_energy {n : ℕ} (z y w : Fin (n+1) → ℝ) :
    (∑ i, (z i/w i+if i.val = 0 then 0 else w i/z (previousIndex i)))+
    (∑ i, (y i/w i+if i.val = 0 then 0 else w i/y (previousIndex i))) =
      ∑ i, (Fin.cons (α := fun _ ↦ ℝ) 0 (sharedBaxterLinear z y) i*w i+
        sharedBaxterReciprocal z y i/w i) := by
  have hPred (i : Fin n) : previousIndex i.succ = i.castSucc := Fin.ext (by simp [previousIndex])
  have hShift (a : Fin (n+1) → ℝ) :
      (∑ i, if i.val = 0 then (0:ℝ) else w i/a (previousIndex i)) =
        ∑ i : Fin n, w i.succ/a i.castSucc := by
    rw [Fin.sum_univ_succ]
    simp [hPred]
  simp only [Finset.sum_add_distrib]
  rw [hShift z,hShift y,Fin.sum_univ_succ
    (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (sharedBaxterLinear z y) i*w i)]
  simp only [Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,sharedBaxterLinear,sharedBaxterReciprocal,
    add_mul,Finset.sum_add_distrib,div_eq_mul_inv]
  ring_nf
  simp only [mul_comm]
  ring

private theorem sharedLink_energy {n : ℕ} (z y u : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (u i.castSucc/z i.castSucc+z i.succ/u i.castSucc))+
    (∑ i : Fin n, (u i.castSucc/y i.castSucc+y i.succ/u i.castSucc)) =
      ∑ i : Fin n, (sharedBaxterLinear z y i*u i.castSucc+
        sharedBaxterReciprocal z y i.succ/u i.castSucc) := by
  simp only [sharedBaxterLinear,sharedBaxterReciprocal,add_mul,Finset.sum_add_distrib,div_eq_mul_inv]
  ring_nf
  simp only [mul_comm]
  ring

private theorem sharedBaxter_log_factor {n : ℕ} (z y : Fin (n+1) → ℝ)
    (hz : ∀ i, 0 < z i) (hy : ∀ i, 0 < y i) :
    (∑ i, Real.log (z i)) + (∑ i, Real.log (y i)) -
      (Real.log (sharedBaxterReciprocal z y 0) +
        ∑ i : Fin n, Real.log (sharedBaxterReciprocal z y i.succ/sharedBaxterLinear z y i)) =
      Real.log (z (Fin.last n)*y (Fin.last n)/(z (Fin.last n)+y (Fin.last n))) := by
  let A := sharedBaxterLinear z y
  let B := sharedBaxterReciprocal z y
  have hA (i : Fin n) : 0 < A i := add_pos (inv_pos.mpr (hz _)) (inv_pos.mpr (hy _))
  have hB (i : Fin (n+1)) : 0 < B i := add_pos (hz _) (hy _)
  have hsum : Real.log (B 0)+(∑ i : Fin n, Real.log (B i.succ)) =
      (∑ i : Fin n, Real.log (B i.castSucc))+Real.log (B (Fin.last n)) := by
    rw [← Fin.sum_univ_succ (fun i => Real.log (B i)),Fin.sum_univ_castSucc]
  have hpair (i : Fin n) : Real.log (B i.castSucc)-Real.log (A i) =
      Real.log (z i.castSucc)+Real.log (y i.castSucc) := by
    rw [← Real.log_div (hB _).ne' (hA _).ne',← Real.log_mul (hz _).ne' (hy _).ne']
    congr 1
    unfold A B sharedBaxterLinear sharedBaxterReciprocal
    field_simp [(hz _).ne',(hy _).ne']
    rw [add_comm (y i.castSucc),div_self (add_pos (hz _) (hy _)).ne']
  have hsum₂ := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hpair i
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hsum₂
  change (∑ i, Real.log (z i)) + (∑ i, Real.log (y i)) -
      (Real.log (B 0)+∑ i : Fin n, Real.log (B i.succ/A i)) =
      Real.log (z (Fin.last n)*y (Fin.last n)/B (Fin.last n))
  rw [Fin.sum_univ_castSucc (fun i ↦ Real.log (z i)),Fin.sum_univ_castSucc (fun i ↦ Real.log (y i)),
    Real.log_div (mul_pos (hz _) (hy _)).ne' (hB _).ne',Real.log_mul (hz _).ne' (hy _).ne']
  simp_rw [Real.log_div (hB _).ne' (hA _).ne',Finset.sum_sub_distrib]
  linarith only [hsum,hsum₂]

private theorem integral_sharedBaxterMellin {n : ℕ} (A : Fin n → ℝ) (B : Fin (n+1) → ℝ)
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) {p : ℂ} (hp : 0 < p.re) :
    (∫ w : Fin (n+1) → ℝ, ∏ i, whittakerMellinEdge (Fin.cons (α := fun _ ↦ ℝ) 0 A i) (B i) (-p) (w i)) =
      Complex.Gamma p * Complex.exp (-p*((Real.log (B 0)+
        ∑ i : Fin n, Real.log (B i.succ/A i):ℝ):ℂ)) *
        ∫ u : Fin n → ℝ, ∏ i, whittakerMellinEdge (A i) (B i.succ) p (u i) := by
  have hZero : (∫ t : ℝ, whittakerMellinEdge 0 (B 0) (-p) t) =
      Complex.exp (-p*(Real.log (B 0):ℂ))*Complex.Gamma p := by
    have hF (t : ℝ) : whittakerMellinEdge 0 (B 0) (-p) t = complexScaledLogInverseGammaWeight p (B 0) t := by
      unfold whittakerMellinEdge complexScaledLogInverseGammaWeight
      simp only [zero_mul,zero_add]
      congr 1
      ring
    simp_rw [hF,integral_complexScaledLogInverseGammaWeight hp (hB 0)]
  rw [integral_fintype_prod_volume_eq_prod,integral_fintype_prod_volume_eq_prod,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,hZero]
  simp_rw [integral_whittakerMellinEdge_reflect (hA _) (hB _) (-p),neg_neg,Finset.prod_mul_distrib,
    ← Complex.exp_sum,← Finset.mul_sum,← Complex.ofReal_sum]
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

/-- The shared Givental integrand factors into one log-Mellin weight per coordinate. -/
private theorem whittakerGiventalLinks_sharedInput_eq_mellin {n : ℕ} (p : ℂ)
    (z y : Fin (n+1) → ℝ) (u : Fin n → ℝ) :
    whittakerGiventalLink 0 z (fun i ↦ Real.exp (u i)) *
      whittakerGiventalLink (-p) y (fun i ↦ Real.exp (u i)) =
      Complex.exp (-p*((∑ i, Real.log (y i):ℝ):ℂ)) * ∏ i,
        whittakerMellinEdge (sharedBaxterLinear z y i) (sharedBaxterReciprocal z y i.succ) p (u i) := by
  simp only [whittakerGiventalLink,whittakerMellinEdge,Real.log_exp,zero_mul,zero_sub,
    ← Complex.exp_sum,← Complex.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.ofReal_sum,Complex.ofReal_sub]
  let u' : Fin (n+1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ Real.exp (u i)) 1
  have he := congrArg Complex.ofReal (sharedLink_energy z y u')
  simp only [u',Fin.snoc_castSucc,Complex.ofReal_add,div_eq_mul_inv,← Real.exp_neg] at he
  simp only [div_eq_mul_inv,← Real.exp_neg]
  rw [← Complex.ofReal_sum]
  linear_combination -he

private theorem integrable_whittakerMellinEdge_of_re_pos {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {p : ℂ} (hp : 0 < p.re) : Integrable (whittakerMellinEdge A B p) := by
  have hi := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
    (integrable_complexScaledLogInverseGammaWeight hp hA)
  have hcont : Continuous (whittakerMellinEdge A B p) := by unfold whittakerMellinEdge; fun_prop
  refine hi.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖whittakerMellinEdge A B p x‖ ≤ ‖complexScaledLogInverseGammaWeight p A (-x)‖
  simp only [whittakerMellinEdge,complexScaledLogInverseGammaWeight,Complex.norm_exp,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_neg,Complex.neg_re,
    mul_zero,sub_zero,mul_neg,neg_neg]
  apply Real.exp_le_exp.mpr
  linarith [mul_nonneg hB (Real.exp_pos (-x)).le]

/-- The shared Givental links are integrable in their common input. -/
theorem integrable_whittakerGiventalLinks_sharedInput {n : ℕ} {p : ℂ} (hp : 0 < p.re)
    (z y : Fin (n+1) → ℝ) (hz : ∀ i, 0 < z i) (hy : ∀ i, 0 < y i) :
    Integrable (fun u : Fin n → ℝ ↦ whittakerGiventalLink 0 z (fun i ↦ Real.exp (u i)) *
      whittakerGiventalLink (-p) y (fun i ↦ Real.exp (u i))) := by
  simp_rw [whittakerGiventalLinks_sharedInput_eq_mellin]
  have hA (i : Fin n) : 0 < sharedBaxterLinear z y i := add_pos (inv_pos.mpr (hz _)) (inv_pos.mpr (hy _))
  have hB (i : Fin n) : 0 ≤ sharedBaxterReciprocal z y i.succ := (add_pos (hz _) (hy _)).le
  exact (Integrable.fintype_prod fun i ↦ integrable_whittakerMellinEdge_of_re_pos (hA i) (hB i) hp).const_mul _

/-- A shared-input Baxter pair contracts to two Givental links on a
common smaller row. The discarded coordinate gives one Gamma factor
and a power of the harmonic combination of the two terminal entries. -/
theorem integral_whittakerBaxter_shared_input {n : ℕ} {p : ℂ} (hp : 0 < p.re)
    (z y : Fin (n+1) → ℝ) (hz : ∀ i, 0 < z i) (hy : ∀ i, 0 < y i) :
    (∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel p (fun i ↦ Real.exp (w i)) z *
      whittakerBaxterKernel 0 (fun i ↦ Real.exp (w i)) y) =
      Complex.Gamma p * Complex.exp (p*(Real.log
        (z (Fin.last n)*y (Fin.last n)/(z (Fin.last n)+y (Fin.last n))):ℂ)) *
        ∫ u : Fin n → ℝ, whittakerGiventalLink 0 z (fun i ↦ Real.exp (u i)) *
          whittakerGiventalLink (-p) y (fun i ↦ Real.exp (u i)) := by
  let Lz : ℂ := ((∑ i, Real.log (z i):ℝ):ℂ)
  let Ly : ℂ := ((∑ i, Real.log (y i):ℝ):ℂ)
  let A := sharedBaxterLinear z y
  let B := sharedBaxterReciprocal z y
  have hA : ∀ i, 0 < A i := fun i ↦ add_pos (inv_pos.mpr (hz _)) (inv_pos.mpr (hy _))
  have hB : ∀ i, 0 < B i := fun i ↦ add_pos (hz _) (hy _)
  have hleft (w : Fin (n+1) → ℝ) :
      whittakerBaxterKernel p (fun i ↦ Real.exp (w i)) z *
      whittakerBaxterKernel 0 (fun i ↦ Real.exp (w i)) y =
      Complex.exp (p*Lz) * ∏ i, whittakerMellinEdge
        (Fin.cons (α := fun _ ↦ ℝ) 0 A i) (B i) (-p) (w i) := by
    simp only [whittakerBaxterKernel,whittakerMellinEdge,Real.log_exp,zero_mul,zero_sub,
      ← Complex.exp_sum,← Complex.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.ofReal_sum,Complex.ofReal_sub]
    have he := congrArg Complex.ofReal (sharedBaxter_energy z y (fun i ↦ Real.exp (w i)))
    simp only [Complex.ofReal_add,div_eq_mul_inv,← Real.exp_neg] at he
    simp only [div_eq_mul_inv,← Real.exp_neg]
    rw [← Complex.ofReal_sum]
    unfold Lz A B
    linear_combination -he
  have hright (u : Fin n → ℝ) :
      whittakerGiventalLink 0 z (fun i ↦ Real.exp (u i)) *
        whittakerGiventalLink (-p) y (fun i ↦ Real.exp (u i)) =
        Complex.exp (-p*Ly) * ∏ i, whittakerMellinEdge (A i) (B i.succ) p (u i) :=
    whittakerGiventalLinks_sharedInput_eq_mellin p z y u
  simp_rw [hleft,hright,integral_const_mul,integral_sharedBaxterMellin A B hA hB hp]
  have hlogs := congrArg Complex.ofReal (sharedBaxter_log_factor z y hz hy)
  simp only [Complex.ofReal_sub,Complex.ofReal_add] at hlogs
  change Lz+Ly-((Real.log (B 0):ℂ)+(↑(∑ i : Fin n, Real.log (B i.succ/A i)):ℂ)) = _ at hlogs
  have hFactor : Complex.exp (p*Lz) * Complex.exp (-p*((Real.log (B 0)+
       ∑ i : Fin n, Real.log (B i.succ/A i):ℝ):ℂ)) =
      Complex.exp (p*(Real.log (z (Fin.last n)*y (Fin.last n)/(z (Fin.last n)+y (Fin.last n))):ℂ)) *
        Complex.exp (-p*Ly) := by
    rw [← Complex.exp_add,← Complex.exp_add,← hlogs,Complex.ofReal_add]
    congr 1
    ring
  let I := ∫ u : Fin n → ℝ, ∏ i, whittakerMellinEdge (A i) (B i.succ) p (u i)
  calc
    _ = Complex.Gamma p * (Complex.exp (p*Lz) * Complex.exp (-p*((Real.log (B 0)+
        ∑ i : Fin n, Real.log (B i.succ/A i):ℝ):ℂ))) * I := by ring
    _ = _ := by rw [hFactor]; ring

/-- A common additive increment in two terminal Laplace rates realizes
the harmonic-coordinate factor in the shared-input contraction. -/
theorem integral_whittakerBoundary_harmonic {p : ℂ} (hp : 0 < p.re)
    {z y : ℝ} (hz : 0 < z) (hy : 0 < y) (r : ℝ) :
    (∫ h : ℝ, Complex.exp (p*(h:ℂ)-(((r+Real.exp h)/z+(r+Real.exp h)/y:ℝ):ℂ))) =
      Complex.exp ((-(r/z+r/y):ℝ):ℂ)*Complex.Gamma p *
        Complex.exp (p*(Real.log (z*y/(z+y)):ℂ)) := by
  let A := z⁻¹+y⁻¹
  have hA : 0 < A := add_pos (inv_pos.mpr hz) (inv_pos.mpr hy)
  have hL : -Real.log A = Real.log (z*y/(z+y)) := by
    rw [← Real.log_inv]
    congr 1
    unfold A
    field_simp [hz.ne',hy.ne', (add_pos hz hy).ne']
    ring
  have hF (h : ℝ) :
      Complex.exp (p*(h:ℂ)-(((r+Real.exp h)/z+(r+Real.exp h)/y:ℝ):ℂ)) =
        Complex.exp ((-(r/z+r/y):ℝ):ℂ)*whittakerMellinEdge A 0 p h := by
    rw [whittakerMellinEdge,zero_mul,add_zero,← Complex.exp_add]
    congr 1
    unfold A
    push_cast
    ring
  have hPow : -p*(Real.log A:ℂ) = p*(Real.log (z*y/(z+y)):ℂ) := by
    rw [neg_mul,← mul_neg,← Complex.ofReal_neg,hL]
  simp_rw [hF,integral_const_mul,integral_whittakerMellinEdge_zero hA hp,hPow]
  ring

end HalfSpaceKPZ.Polymer
