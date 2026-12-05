module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterIntertwining
public import HalfSpaceKPZ.Polymer.WhittakerHalfSquareComplex
import Mathlib.MeasureTheory.Integral.Pi

/-! # Contraction of two Givental links at a Laplace boundary -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

private theorem integral_whittakerMellinEdge_zero_left {B : ℝ} (hB : 0 < B) {s : ℂ}
    (hs : s.re < 0) : (∫ x : ℝ, whittakerMellinEdge 0 B s x) =
      Complex.exp (s*(Real.log B:ℂ))*Complex.Gamma (-s) := by
  have he (x : ℝ) : whittakerMellinEdge 0 B s x = complexScaledLogInverseGammaWeight (-s) B x := by
    unfold whittakerMellinEdge complexScaledLogInverseGammaWeight
    simp only [zero_mul,zero_add]
    congr 1
    ring
  simp_rw [he,integral_complexScaledLogInverseGammaWeight (show 0 < (-s).re by
    rw [Complex.neg_re]; exact neg_pos.mpr hs) hB,neg_neg]

private theorem integral_whittakerMellinEdge_rank_contract {n : ℕ}
    (A : Fin n → ℝ) (B : Fin (n+1) → ℝ) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    {s : ℂ} (hs : s.re < 0) :
    (∫ x : Fin (n+1) → ℝ, ∏ i, whittakerMellinEdge (Fin.cons (α := fun _ => ℝ) 0 A i) (B i) s (x i)) =
      Complex.Gamma (-s) *
        Complex.exp (s*((Real.log (B 0)+∑ i : Fin n, Real.log (B i.succ/A i):ℝ):ℂ)) *
          ∫ z : Fin n → ℝ, ∏ i, whittakerMellinEdge (A i) (B i.succ) (-s) (z i) := by
  rw [integral_fintype_prod_volume_eq_prod,integral_fintype_prod_volume_eq_prod,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ, integral_whittakerMellinEdge_zero_left (hB _) hs]
  simp_rw [integral_whittakerMellinEdge_reflect (hA _) (hB _) s,Finset.prod_mul_distrib,
    ← Complex.exp_sum,← Finset.mul_sum,← Complex.ofReal_sum]
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

private def boundaryLeft {n : ℕ} (v w : Fin n → ℝ) (i : Fin n) : ℝ :=
  (v i)⁻¹+(w i)⁻¹

private def boundaryRight {n : ℕ} (r : ℝ) (v w : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => v i+w i) r

private theorem boundaryRight_pos {n : ℕ} {r : ℝ} {v w : Fin n → ℝ}
    (hr : 0 < r) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (i : Fin (n+1)) :
    0 < boundaryRight r v w i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [boundaryRight,Fin.snoc_last] using hr
  · simpa only [boundaryRight,Fin.snoc_castSucc] using add_pos (hv i) (hw i)

private theorem boundary_log_ratio {n : ℕ} {r : ℝ} {v w : Fin n → ℝ}
    (hr : 0 < r) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    Real.log (boundaryRight r v w 0) +
        (∑ i : Fin n, Real.log (boundaryRight r v w i.succ/boundaryLeft v w i)) =
      Real.log r+(∑ i, Real.log (v i))+(∑ i, Real.log (w i)) := by
  let A := boundaryLeft v w
  let B := boundaryRight r v w
  have hA i : 0 < A i := add_pos (inv_pos.mpr (hv i)) (inv_pos.mpr (hw i))
  have hB := boundaryRight_pos hr hv hw
  have hsum :
      Real.log (B 0)+(∑ i : Fin n, Real.log (B i.succ)) =
        (∑ i : Fin n, Real.log (v i+w i))+Real.log r := by
    rw [← Fin.sum_univ_succ (fun i => Real.log (B i)),
      Fin.sum_univ_castSucc (fun i => Real.log (B i))]
    simp only [B,boundaryRight,Fin.snoc_castSucc,Fin.snoc_last]
  have hpair (i : Fin n) : Real.log (v i+w i)-Real.log (A i) =
      Real.log (v i)+Real.log (w i) := by
    rw [← Real.log_div (add_pos (hv i) (hw i)).ne' (hA i).ne',
      ← Real.log_mul (hv i).ne' (hw i).ne']
    congr 1
    apply (div_eq_iff (hA i).ne').mpr
    change v i+w i = v i*w i*((v i)⁻¹+(w i)⁻¹)
    field_simp [(hv i).ne',(hw i).ne']
    ring
  have hsum₂ := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hpair i
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hsum₂
  change Real.log (B 0) + (∑ i : Fin n, Real.log (B i.succ/A i)) = _
  have hlog (i : Fin n) : Real.log (B i.succ/A i) = Real.log (B i.succ)-Real.log (A i) :=
    Real.log_div (hB i.succ).ne' (hA i).ne'
  simp_rw [hlog,Finset.sum_sub_distrib]
  linarith only [hsum,hsum₂]

private theorem boundary_link_energy {n : ℕ} (r : ℝ) (v w : Fin n → ℝ) (x : Fin (n+1) → ℝ) :
    r/x (Fin.last n) + (∑ i : Fin n, (v i/x i.castSucc+x i.succ/v i)) +
        (∑ i : Fin n, (w i/x i.castSucc+x i.succ/w i)) =
      ∑ i, (Fin.cons (α := fun _ => ℝ) 0 (boundaryLeft v w) i*x i+boundaryRight r v w i/x i) := by
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ
    (fun i => Fin.cons (α := fun _ => ℝ) 0 (boundaryLeft v w) i*x i),
    Fin.sum_univ_castSucc (fun i => boundaryRight r v w i/x i)]
  simp only [Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,boundaryRight,Fin.snoc_castSucc,Fin.snoc_last,
    boundaryLeft,add_mul,Finset.sum_add_distrib,div_eq_mul_inv]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (v i)⁻¹ (x i.succ)),
      Finset.sum_congr rfl (fun i _ => mul_comm (w i)⁻¹ (x i.succ))]
  ring

private theorem boundary_baxter_energy {n : ℕ} (r : ℝ) (v w z : Fin (n+1) → ℝ) :
    r/z (Fin.last n) +
        (∑ i, (z i/v i+if i.val = 0 then 0 else v i/z (previousIndex i))) +
        (∑ i, (z i/w i+if i.val = 0 then 0 else w i/z (previousIndex i))) =
      ∑ i, (boundaryLeft v w i*z i+boundaryRight r v w i.succ/z i) := by
  have hpred (i : Fin n) : previousIndex i.succ = i.castSucc := Fin.ext (by simp [previousIndex])
  have hp (a : Fin (n+1) → ℝ) : (∑ i, (if i.val = 0 then 0 else a i/z (previousIndex i))) =
      ∑ i : Fin n, a i.succ/z i.castSucc := by
    rw [Fin.sum_univ_succ]
    simp [hpred]
  have hB : (∑ i : Fin (n+1), boundaryRight r v w i.succ/z i) =
      (∑ i : Fin n, (v i.succ+w i.succ)/z i.castSucc)+r/z (Fin.last n) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last n).succ = Fin.last (n+1) := rfl
    have hcomm (i : Fin n) : i.castSucc.succ = i.succ.castSucc := rfl
    simp only [boundaryRight,hlast,hcomm,Fin.snoc_last,Fin.snoc_castSucc]
  simp only [Finset.sum_add_distrib]
  rw [hp v, hp w, hB]
  simp only [boundaryLeft, add_mul, Finset.sum_add_distrib, div_eq_mul_inv]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (v i)⁻¹ (z i)),
      Finset.sum_congr rfl (fun i _ => mul_comm (w i)⁻¹ (z i))]
  ring

/-- Two rank links with the terminal reciprocal potential contract to two same-rank Baxter
kernels. The rank loss produces one Gamma factor and a power of the Laplace parameter. -/
theorem integral_whittakerGiventalLinks_terminalLaplace {n : ℕ} (γ a : ℂ) (hs : (γ+a).re < 0)
    {r : ℝ} (hr : 0 < r) (v w : Fin (n+1) → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    (∫ x : Fin (n+2) → ℝ, Complex.exp ((-r/Real.exp (x (Fin.last (n+1))):ℝ):ℂ) *
      whittakerGiventalLink γ (fun i => Real.exp (x i)) v *
      whittakerGiventalLink a (fun i => Real.exp (x i)) w) =
      Complex.Gamma (-(γ+a))*Complex.exp ((γ+a)*(Real.log r:ℂ)) *
        ∫ z : Fin (n+1) → ℝ, Complex.exp ((-r/Real.exp (z (Fin.last n)):ℝ):ℂ) *
          whittakerBaxterKernel (-a) v (fun i => Real.exp (z i))*
          whittakerBaxterKernel (-γ) w (fun i => Real.exp (z i)) := by
  let Lv : ℂ := ((∑ i, Real.log (v i):ℝ):ℂ)
  let Lw : ℂ := ((∑ i, Real.log (w i):ℝ):ℂ)
  let A := boundaryLeft v w
  let B := boundaryRight r v w
  have hleft (x : Fin (n+2) → ℝ) : Complex.exp ((-r/Real.exp (x (Fin.last (n+1))):ℝ):ℂ) *
      whittakerGiventalLink γ (fun i => Real.exp (x i)) v *
      whittakerGiventalLink a (fun i => Real.exp (x i)) w =
        Complex.exp (-γ*Lv-a*Lw) *
        ∏ i, whittakerMellinEdge (Fin.cons (α := fun _ => ℝ) 0 A i) (B i) (γ+a) (x i) := by
    simp only [whittakerGiventalLink,whittakerMellinEdge,Real.log_exp, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_sub]
    have he := congrArg Complex.ofReal (boundary_link_energy r v w (fun i => Real.exp (x i)))
    simp only [Complex.ofReal_add,div_eq_mul_inv,← Real.exp_neg] at he
    simp only [div_eq_mul_inv, ← Real.exp_neg, neg_mul, Complex.ofReal_neg, ← Complex.ofReal_sum]
    unfold Lv Lw A B
    linear_combination -he
  have hright (z : Fin (n+1) → ℝ) : Complex.exp ((-r/Real.exp (z (Fin.last n)):ℝ):ℂ) *
      whittakerBaxterKernel (-a) v (fun i => Real.exp (z i))*
      whittakerBaxterKernel (-γ) w (fun i => Real.exp (z i)) =
        Complex.exp (a*Lv+γ*Lw) * ∏ i, whittakerMellinEdge (A i) (B i.succ) (-(γ+a)) (z i) := by
    simp only [whittakerBaxterKernel,whittakerMellinEdge,Real.log_exp, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_sub]
    have he := congrArg Complex.ofReal (boundary_baxter_energy r v w (fun i => Real.exp (z i)))
    simp only [Complex.ofReal_add,div_eq_mul_inv,← Real.exp_neg] at he
    simp only [div_eq_mul_inv, ← Real.exp_neg, neg_mul, Complex.ofReal_neg, ← Complex.ofReal_sum]
    unfold Lv Lw A B
    linear_combination -he
  simp_rw [hleft,hright]
  have hA i : 0 < A i := add_pos (inv_pos.mpr (hv i)) (inv_pos.mpr (hw i))
  have hB i : 0 < B i := boundaryRight_pos hr hv hw i
  simp only [integral_const_mul,integral_whittakerMellinEdge_rank_contract A B hA hB hs]
  have hlogs : Real.log (B 0) + (∑ i : Fin (n+1), Real.log (B i.succ/A i)) =
      Real.log r+(∑ i, Real.log (v i))+(∑ i, Real.log (w i)) := boundary_log_ratio hr hv hw
  rw [hlogs, Complex.ofReal_add, Complex.ofReal_add]
  have h := show Complex.exp (-γ*Lv-a*Lw) * Complex.exp ((γ+a)*((Real.log r:ℂ)+Lv+Lw)) =
      Complex.exp ((γ+a)*(Real.log r:ℂ))*Complex.exp (a*Lv+γ*Lw) by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  let I := ∫ z : Fin (n+1) → ℝ, ∏ i, whittakerMellinEdge (A i) (B i.succ) (-(γ+a)) (z i)
  change Complex.exp (-γ*Lv-a*Lw) *
      (Complex.Gamma (-(γ+a))*Complex.exp ((γ+a)*((Real.log r:ℂ)+Lv+Lw))*I) =
    Complex.Gamma (-(γ+a))*Complex.exp ((γ+a)*(Real.log r:ℂ))*(Complex.exp (a*Lv+γ*Lw)*I)
  calc
    _ = Complex.Gamma (-(γ+a)) *
        (Complex.exp (-γ*Lv-a*Lw)*Complex.exp ((γ+a)*((Real.log r:ℂ)+Lv+Lw)))*I := by ring
    _ = _ := by rw [h]; ring

end HalfSpaceKPZ.Polymer
