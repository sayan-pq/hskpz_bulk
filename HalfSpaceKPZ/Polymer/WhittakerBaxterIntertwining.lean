module

public import HalfSpaceKPZ.Polymer.WhittakerComplexBumpStade
import Mathlib.MeasureTheory.Integral.Pi

/-! # Gamma integration for the Givental–Baxter rank intertwining relation -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- A scalar Mellin weight of the two adjacent exponential edge costs in log coordinates. -/
@[expose] def whittakerMellinEdge (A B : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (s*(x:ℂ)-((A*Real.exp x+B*Real.exp (-x):ℝ):ℂ))

/-- Reflecting the log coordinate about `log (B/A)/2` interchanges the Mellin exponents. -/
theorem integral_whittakerMellinEdge_reflect {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (s : ℂ) :
    (∫ x : ℝ, whittakerMellinEdge A B s x) =
      Complex.exp (s*(Real.log (B/A):ℂ)) * ∫ x : ℝ, whittakerMellinEdge A B (-s) x := by
  let r := Real.log (B/A)
  let e := ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft r)).toMeasurableEquiv
  have hR : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume r).comp (Measure.measurePreserving_neg volume)
  rw [← hR.integral_comp' (whittakerMellinEdge A B s), ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have hr : Real.exp r = B/A := Real.exp_log (div_pos hB hA)
  have hx : A*Real.exp (r + -x)+B*Real.exp (-(r + -x)) =
      A*Real.exp x+B*Real.exp (-x) := by
    rw [show -(r + -x) = -r+x by ring,Real.exp_add,Real.exp_add,Real.exp_neg r,hr]
    field_simp [hA.ne',hB.ne']; ring
  change whittakerMellinEdge A B s (r + -x) =
    Complex.exp (s*(r:ℂ))*whittakerMellinEdge A B (-s) x
  rw [whittakerMellinEdge,whittakerMellinEdge,hx,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The terminal edge has no reciprocal term, so its integral is Euler's Gamma factor. -/
theorem integral_whittakerMellinEdge_zero {A : ℝ} (hA : 0 < A) {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ, whittakerMellinEdge A 0 s x) =
      Complex.exp (-s*(Real.log A:ℂ))*Complex.Gamma s := by
  let r := Real.log A
  let e := ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (-r))).toMeasurableEquiv
  have hR : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume (-r)).comp (Measure.measurePreserving_neg volume)
  rw [← hR.integral_comp' (whittakerMellinEdge A 0 s), ← integral_complexLogInverseGammaWeight hs,
    ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have hr : A*Real.exp (-r + -x) = Real.exp (-x) := by
    rw [Real.exp_add,Real.exp_neg r,show Real.exp r = A from Real.exp_log hA,
      ← mul_assoc,mul_inv_cancel₀ hA.ne',one_mul]
  change whittakerMellinEdge A 0 s (-r + -x) =
    Complex.exp (-s*(r:ℂ))*complexLogInverseGammaWeight s x
  rw [whittakerMellinEdge,zero_mul,add_zero,hr,complexLogInverseGammaWeight,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Integrate the `n+1` intermediate log coordinates, reflecting the first `n` and
integrating the terminal Gamma coordinate. -/
theorem integral_whittakerMellinEdge_rank_step {n : ℕ} (A : Fin (n+1) → ℝ) (B : Fin n → ℝ)
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) {s : ℂ} (hs : 0 < s.re) :
    (∫ z : Fin (n+1) → ℝ, ∏ i, whittakerMellinEdge (A i) (Fin.snoc (α := fun _ => ℝ) B 0 i) s (z i)) =
      Complex.Gamma s * Complex.exp (s*((∑ i : Fin n, Real.log (B i/A i.castSucc)) -
        Real.log (A (Fin.last n)):ℝ)) *
        ∫ z : Fin n → ℝ, ∏ i, whittakerMellinEdge (A i.castSucc) (B i) (-s) (z i) := by
  rw [integral_fintype_prod_volume_eq_prod, integral_fintype_prod_volume_eq_prod,Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  simp_rw [integral_whittakerMellinEdge_reflect (hA _) (hB _) s,
    integral_whittakerMellinEdge_zero (hA _) hs,Finset.prod_mul_distrib,← Complex.exp_sum,
    ← Finset.mul_sum,← Complex.ofReal_sum]
  rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
  ring

/-- Linear coefficients in the rank intertwiner's intermediate integrations. -/
@[expose] def whittakerBaxterLinear {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (x 0)⁻¹ (fun i => (x i.succ)⁻¹+(y i)⁻¹)

/-- Reciprocal coefficients in the rank intertwiner's intermediate integrations. -/
@[expose] def whittakerBaxterReciprocal {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i.succ+y i

theorem whittakerBaxterLinear_pos {n : ℕ} {x : Fin (n+1) → ℝ} {y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (i : Fin (n+1)) : 0 < whittakerBaxterLinear x y i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [whittakerBaxterLinear, hx]
  · simp only [whittakerBaxterLinear,Fin.cases_succ]
    exact add_pos (inv_pos.mpr (hx j.succ)) (inv_pos.mpr (hy j))

theorem sum_log_whittakerBaxter_ratio {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    (∑ i : Fin n, Real.log (whittakerBaxterReciprocal x y i/whittakerBaxterLinear x y i.castSucc)) -
        Real.log (whittakerBaxterLinear x y (Fin.last n)) =
      (∑ i, Real.log (x i)) + ∑ i, Real.log (y i) := by
  let A := whittakerBaxterLinear x y
  let B := whittakerBaxterReciprocal x y
  have hA i : 0 < A i := whittakerBaxterLinear_pos hx hy i
  have hB (i : Fin n) : 0 < B i := add_pos (hx i.succ) (hy i)
  have hsplit : (∑ i : Fin n, Real.log (A i.castSucc)) + Real.log (A (Fin.last n)) =
      Real.log (A 0) + ∑ i : Fin n, Real.log (A i.succ) :=
    (Fin.sum_univ_castSucc (fun i => Real.log (A i))).symm.trans
      (Fin.sum_univ_succ (fun i => Real.log (A i)))
  have hpair (i : Fin n) : Real.log (B i) - Real.log (A i.succ) =
      Real.log (x i.succ)+Real.log (y i) := by
    rw [← Real.log_div (hB i).ne' (hA _).ne',← Real.log_mul (hx _).ne' (hy _).ne']
    congr 1
    unfold A B whittakerBaxterLinear whittakerBaxterReciprocal
    rw [Fin.cases_succ]
    apply (div_eq_iff (add_pos (inv_pos.mpr (hx i.succ)) (inv_pos.mpr (hy i))).ne').mpr
    field_simp [(hx i.succ).ne',(hy i).ne']; ring
  change (∑ i : Fin n, Real.log (B i/A i.castSucc)) - Real.log (A (Fin.last n)) = _
  simp_rw [Real.log_div (hB _).ne' (hA _).ne',Finset.sum_sub_distrib]
  have h0 : Real.log (A 0) = -Real.log (x 0) := by simp [A,whittakerBaxterLinear, Real.log_inv]
  have hp : (∑ i : Fin n, (Real.log (B i) - Real.log (A i.succ))) =
      ∑ i : Fin n, (Real.log (x i.succ)+Real.log (y i)) := Finset.sum_congr rfl (fun i _ => hpair i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hp
  rw [Fin.sum_univ_succ (fun i => Real.log (x i))]
  linarith only [hsplit,h0,hp]

/-- Core multivariable evaluation of the Baxter rank intertwiner. It integrates one extra
coordinate and shifts the Mellin exponent of each remaining coordinate from `s` to `−s`. -/
theorem integral_whittakerBaxter_rank_step {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {s : ℂ} (hs : 0 < s.re) :
    (∫ z : Fin (n+1) → ℝ, ∏ i, whittakerMellinEdge (whittakerBaxterLinear x y i)
        (Fin.snoc (α := fun _ => ℝ) (whittakerBaxterReciprocal x y) 0 i) s (z i)) =
      Complex.Gamma s * Complex.exp (s*((∑ i, Real.log (x i)) + ∑ i, Real.log (y i):ℝ)) *
        ∫ z : Fin n → ℝ, ∏ i, whittakerMellinEdge (whittakerBaxterLinear x y i.castSucc)
          (whittakerBaxterReciprocal x y i) (-s) (z i) := by
  rw [integral_whittakerMellinEdge_rank_step (whittakerBaxterLinear x y) (whittakerBaxterReciprocal x y)
    (whittakerBaxterLinear_pos hx hy)
    (fun i => add_pos (hx i.succ) (hy i)) hs, sum_log_whittakerBaxter_ratio x y hx hy]

/-- One Givental rank link with its product-of-coordinates character. -/
@[expose] def whittakerGiventalLink {n : ℕ} (γ : ℂ) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) : ℂ :=
  Complex.exp (γ * (((∑ i, Real.log (x i)) - ∑ i, Real.log (y i):ℝ):ℂ) -
    ((∑ i : Fin n, (y i/x i.castSucc+x i.succ/y i):ℝ):ℂ))

/-- The same-width Baxter kernel between adjacent positive diagonal slices. -/
@[expose] def whittakerBaxterKernel {n : ℕ} (β : ℂ) (x z : Fin n → ℝ) : ℂ :=
  Complex.exp (β * (((∑ i, Real.log (z i)) - ∑ i, Real.log (x i):ℝ):ℂ) -
    ((∑ i, (z i/x i + if i.val = 0 then 0 else x i/z (previousIndex i)):ℝ):ℂ))

private theorem previousIndex_fin_succ {n : ℕ} (i : Fin n) : previousIndex i.succ = i.castSucc :=
  Fin.ext (by simp [previousIndex])

private theorem whittakerBaxterEnergy_succ {n : ℕ} (x z : Fin (n+1) → ℝ) :
    (∑ i, (z i/x i + if i.val = 0 then 0 else x i/z (previousIndex i))) =
      (∑ i, z i/x i) + ∑ i : Fin n, x i.succ/z i.castSucc := by
  rw [Finset.sum_add_distrib,Fin.sum_univ_succ
    (fun i => if i.val = 0 then (0:ℝ) else x i/z (previousIndex i))]
  simp [previousIndex_fin_succ, Fin.val_succ]

private theorem baxterLinear_castSucc {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    whittakerBaxterLinear x y i.castSucc =
      (x i.castSucc)⁻¹ + if i.val = 0 then 0 else (y (previousIndex i))⁻¹ := by
  by_cases hi : i.val = 0
  · have he : i.castSucc = 0 := Fin.ext hi
    simp [whittakerBaxterLinear,hi,he]
  · have he : (previousIndex i).succ = i.castSucc := by
      apply Fin.ext
      change i.val-1+1 = i.val
      omega
    rw [← he,whittakerBaxterLinear,Fin.cases_succ,ite_eq_right hi]

theorem baxter_left_energy {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) (z : Fin (n+1) → ℝ) :
    (∑ i, (z i/x i + if i.val = 0 then 0 else x i/z (previousIndex i))) +
      (∑ i : Fin n, (y i/z i.castSucc+z i.succ/y i)) =
        ∑ i, (whittakerBaxterLinear x y i * z i +
          Fin.snoc (α := fun _ => ℝ) (whittakerBaxterReciprocal x y) 0 i / z i) := by
  rw [whittakerBaxterEnergy_succ x z, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fin.sum_univ_castSucc (fun i => Fin.snoc (α := fun _ => ℝ) (whittakerBaxterReciprocal x y) 0 i / z i)]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_div,add_zero,whittakerBaxterReciprocal]
  have hlinear : (∑ i, z i/x i) + (∑ i : Fin n, z i.succ/y i) =
      ∑ i, whittakerBaxterLinear x y i * z i := by
    rw [Fin.sum_univ_succ (fun i => z i/x i),Fin.sum_univ_succ (fun i => whittakerBaxterLinear x y i * z i)]
    simp only [whittakerBaxterLinear,Fin.cases_zero,Fin.cases_succ, div_eq_mul_inv, add_mul,
      Finset.sum_add_distrib]
    ring_nf
    simp only [mul_comm]
  have hrecip : (∑ i : Fin n, (x i.succ+y i)/z i.castSucc) =
      (∑ i : Fin n, x i.succ/z i.castSucc)+(∑ i : Fin n, y i/z i.castSucc) := by
    simp only [add_div,Finset.sum_add_distrib]
  rw [← hlinear,hrecip]
  ring

theorem baxter_right_energy {n : ℕ} (x : Fin (n+1) → ℝ) (y z : Fin n → ℝ) :
    (∑ i : Fin n, (z i/x i.castSucc+x i.succ/z i)) +
      (∑ i, (y i/z i + if i.val = 0 then 0 else z i/y (previousIndex i))) =
        ∑ i, (whittakerBaxterLinear x y i.castSucc * z i + whittakerBaxterReciprocal x y i / z i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [baxterLinear_castSucc,whittakerBaxterReciprocal]
  split_ifs <;> simp only [div_eq_mul_inv,add_mul,add_zero] <;> ring

/-- Givental–Baxter rank intertwining on the full positive strip. All integrals are in
logarithmic intermediate coordinates. -/
theorem integral_whittakerBaxter_mul_GiventalLink {n : ℕ} (β γ : ℂ) (hs : 0 < (β+γ).re)
    (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    (∫ u : Fin (n+1) → ℝ, whittakerBaxterKernel β x (fun i => Real.exp (u i)) *
      whittakerGiventalLink γ (fun i => Real.exp (u i)) y) =
      Complex.Gamma (β+γ) * ∫ v : Fin n → ℝ, whittakerGiventalLink γ x (fun i => Real.exp (v i)) *
        whittakerBaxterKernel β (fun i => Real.exp (v i)) y := by
  let Lx : ℂ := ((∑ i, Real.log (x i):ℝ):ℂ)
  let Ly : ℂ := ((∑ i, Real.log (y i):ℝ):ℂ)
  have hleft (u : Fin (n+1) → ℝ) : whittakerBaxterKernel β x (fun i => Real.exp (u i)) *
      whittakerGiventalLink γ (fun i => Real.exp (u i)) y =
        Complex.exp (-β*Lx-γ*Ly) * ∏ i, whittakerMellinEdge (whittakerBaxterLinear x y i)
          (Fin.snoc (α := fun _ => ℝ) (whittakerBaxterReciprocal x y) 0 i) (β+γ) (u i) := by
    simp only [whittakerBaxterKernel,whittakerGiventalLink,whittakerMellinEdge,Real.log_exp,
      ← Complex.exp_sum,← Complex.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.ofReal_sum,← Complex.ofReal_sum,
      Complex.ofReal_sub,Complex.ofReal_sub]
    have he := congrArg Complex.ofReal (baxter_left_energy x y (fun i => Real.exp (u i)))
    simp only [Complex.ofReal_add,div_eq_mul_inv,← Real.exp_neg] at he
    simp only [div_eq_mul_inv,← Real.exp_neg]
    unfold Lx Ly
    linear_combination -he
  have hright (v : Fin n → ℝ) : whittakerGiventalLink γ x (fun i => Real.exp (v i)) *
      whittakerBaxterKernel β (fun i => Real.exp (v i)) y =
        Complex.exp (γ*Lx+β*Ly) * ∏ i, whittakerMellinEdge (whittakerBaxterLinear x y i.castSucc)
          (whittakerBaxterReciprocal x y i) (-(β+γ)) (v i) := by
    simp only [whittakerBaxterKernel,whittakerGiventalLink,whittakerMellinEdge,Real.log_exp,
      ← Complex.exp_sum,← Complex.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.ofReal_sum,← Complex.ofReal_sum,
      Complex.ofReal_sub,Complex.ofReal_sub]
    have he := congrArg Complex.ofReal (baxter_right_energy x y (fun i => Real.exp (v i)))
    simp only [Complex.ofReal_add,div_eq_mul_inv,← Real.exp_neg] at he
    simp only [div_eq_mul_inv,← Real.exp_neg]
    unfold Lx Ly
    linear_combination -he
  simp_rw [hleft,hright]
  rw [integral_const_mul, integral_const_mul, integral_whittakerBaxter_rank_step x y hx hy hs]
  have h := show Complex.exp (-β*Lx-γ*Ly) * Complex.exp ((β+γ)*(Lx+Ly)) =
      Complex.exp (γ*Lx+β*Ly) by rw [← Complex.exp_add]; congr 1; ring
  rw [Complex.ofReal_add]
  let I := ∫ z : Fin n → ℝ, ∏ i, whittakerMellinEdge (whittakerBaxterLinear x y i.castSucc)
    (whittakerBaxterReciprocal x y i) (-(β+γ)) (z i)
  change Complex.exp (-β*Lx-γ*Ly) * (Complex.Gamma (β+γ) * Complex.exp ((β+γ)*(Lx+Ly)) * I) =
    Complex.Gamma (β+γ) * (Complex.exp (γ*Lx+β*Ly) * I)
  calc
    _ = Complex.Gamma (β+γ) *
        (Complex.exp (-β*Lx-γ*Ly) * Complex.exp ((β+γ)*(Lx+Ly))) * I := by ring
    _ = _ := by rw [h]; ring

end HalfSpaceKPZ.Polymer
