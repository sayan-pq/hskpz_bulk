module

public import HalfSpaceKPZ.Polymer.BarraquandWangVirtualBaxter
public import HalfSpaceKPZ.Polymer.WhittakerBaxterLeftSoftEnvelope
import Mathlib.MeasureTheory.Integral.Pi

/-! # Separating the coordinates of the smoothed trapezoid left boundary -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

@[expose] def bwBareLeftProfile {n : ℕ} (c : Fin (n+1) → ℝ) (x : GRSKAnchorDiag (n+1)) : ℂ :=
  Complex.exp (((-1/(2*exp (x 0))-(∑ i, c i*x i)):ℝ):ℂ)

/-- The exceptional wall parameter appears with alternating signs along
the first trapezoid diagonal, in southeast-to-northwest order. -/
@[expose] def bwTrapezoidLeftCoefficient {n : ℕ} (θ α ρ : ℝ) (i : Fin (n+1)) : ℝ :=
  ρ+θ+α*(-1:ℝ)^(n-i.val)

theorem bwTrapezoidLeftProfile_eq_bare {n : ℕ} (θ α ρ : ℝ) (x : GRSKAnchorDiag (n+1)) :
    bwTrapezoidLeftProfile θ α ρ x = bwBareLeftProfile (bwTrapezoidLeftCoefficient θ α ρ) x := by
  have hA : grskAlternatingLog (grskAnchorDiagArray x) (Fin.last n) =
      ∑ i : Fin (n+1), (-1:ℝ)^(n-i.val)*x i := by
    unfold grskAlternatingLog grskAnchorDiagArray
    simp only [Fin.val_last,expArray,Real.log_exp]
    rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1)))]
    refine sum_congr rfl (fun i _ ↦ ?_)
    rw [Fin.revPerm_apply,Fin.val_rev]
    have he (i : Fin (n+1)) :
        (grskDiagonalCell (Fin.last n) (Fin.last n) (n+1-(i.val+1))).1 = i := by
      apply Fin.ext
      change n-(n+1-(i.val+1)) = i.val
      have := i.isLt
      omega
    rw [he]
    congr 2
    omega
  simp only [bwTrapezoidLeftProfile,grskWhittakerTrapezoidLeftProfile,bwBareLeftProfile,bwTrapezoidLeftCoefficient,hA]
  simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc,← mul_sum]
  congr 1
  push_cast
  ring

theorem one_lt_bwTrapezoidLeftCoefficient {n : ℕ} {θ α ρ : ℝ} (h : 1+|α| < ρ+θ)
    (i : Fin (n+1)) : 1 < bwTrapezoidLeftCoefficient θ α ρ i := by
  have hB : |α*(-1:ℝ)^(n-i.val)| = |α| := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  unfold bwTrapezoidLeftCoefficient
  linarith [neg_abs_le (α*(-1:ℝ)^(n-i.val))]

@[expose] def bwVirtualLeftA {n : ℕ} (p : ℝ) (z : GRSKAnchorDiag (n+1)) (i : Fin (n+1)) : ℝ :=
  if i.val = 0 then 1/2 else exp (z (previousIndex i))/p

@[expose] def bwVirtualLeftB {n : ℕ} (p : ℝ) (z : GRSKAnchorDiag (n+1)) (i : Fin (n+1)) : ℝ :=
  p*exp (-z i)

theorem bwVirtualLeftA_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (z : GRSKAnchorDiag (n+1))
    (i : Fin (n+1)) : 0 < bwVirtualLeftA p z i := by
  unfold bwVirtualLeftA
  split_ifs <;> positivity

theorem bwVirtualLeftB_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (z : GRSKAnchorDiag (n+1))
    (i : Fin (n+1)) : 0 < bwVirtualLeftB p z i := by
  unfold bwVirtualLeftB
  positivity

@[expose] def bwVirtualLeftScalar {n : ℕ} (p : ℝ) (c : Fin (n+1) → ℝ)
    (z : GRSKAnchorDiag (n+1)) (i : Fin (n+1)) (u : ℝ) : ℝ :=
  exp ((p-c i)*u-bwVirtualLeftA p z i*exp (-u)-bwVirtualLeftB p z i*exp u)

@[expose] def bwVirtualLeftGamma (n : ℕ) (p : ℝ) : ℝ :=
  ((Real.Gamma p)^(n+1))⁻¹ * exp (p*∑ _ : Fin (n+1), log p)

@[expose] def bwVirtualLeftPrefactor {n : ℕ} (p : ℝ) (z : GRSKAnchorDiag (n+1)) : ℝ :=
  bwVirtualLeftGamma n p * exp (-p*∑ i, z i)

theorem bwVirtualLeftGamma_pos (n : ℕ) {p : ℝ} (hp : 0 < p) : 0 < bwVirtualLeftGamma n p :=
  mul_pos (inv_pos.mpr (pow_pos (Real.Gamma_pos_of_pos hp) _)) (exp_pos _)

theorem bwVirtualLeftPrefactor_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (z : GRSKAnchorDiag (n+1)) :
    0 < bwVirtualLeftPrefactor p z := by
  exact mul_pos (bwVirtualLeftGamma_pos n hp) (exp_pos _)

/-- The virtual convolution with the bare left profile factors exactly
into independent one-dimensional two-edge integrands. -/
theorem bwVirtualBaxterLink_mul_bareLeftProfile {n : ℕ} {p : ℝ} (hp : 0 < p)
    (c : Fin (n+1) → ℝ) (x z : GRSKAnchorDiag (n+1)) :
    bwVirtualBaxterLink p x z*bwBareLeftProfile c x =
      ((bwVirtualLeftPrefactor p z*(∏ i, bwVirtualLeftScalar p c z i (x i)):ℝ):ℂ) := by
  let K (i : Fin (n+1)) := if i.val = 0 then 0 else exp (z (previousIndex i))/p*exp (-x i)
  have hA :
      (∑ i, bwVirtualLeftA p z i*exp (-x i)) =
        1/(2*exp (x 0)) + ∑ i, K i := by
    rw [Fin.sum_univ_succ (fun i : Fin (n+1) ↦ bwVirtualLeftA p z i*exp (-x i)),Fin.sum_univ_succ K]
    simp only [bwVirtualLeftA,Fin.val_zero,ite_true,K,zero_add,Fin.val_succ,Nat.succ_ne_zero,ite_false]
    congr 1
    rw [exp_neg]
    ring
  have hY (i : Fin (n+1)) :
      exp (-z i+log p)/exp (-x i) = bwVirtualLeftB p z i*exp (x i) := by
    rw [exp_add,exp_log hp]
    simp only [bwVirtualLeftB,exp_neg,div_inv_eq_mul]
    ring
  have hX (i : Fin (n+1)) :
      (if i.val = 0 then 0 else exp (-x i)/exp (-z (previousIndex i)+log p)) = K i := by
    unfold K
    split_ifs with hi
    · rfl
    · rw [exp_add,exp_log hp]
      simp only [exp_neg]
      field_simp
  unfold bwVirtualBaxterLink whittakerNormalizedBaxterKernel whittakerBaxterKernel
    whittakerLogCoordinates bwBareLeftProfile bwVirtualLeftPrefactor bwVirtualLeftGamma
  simp only [Pi.neg_apply,log_exp,Complex.Gamma_ofReal,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_exp,mul_assoc,← Complex.exp_add]
  rw [show (∏ i, bwVirtualLeftScalar p c z i (x i)) =
      exp (∑ i, ((p-c i)*x i-bwVirtualLeftA p z i*exp (-x i)-bwVirtualLeftB p z i*exp (x i))) by
    simp only [bwVirtualLeftScalar,Real.exp_sum]]
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 2
  simp_rw [hY,hX,sum_add_distrib,sum_sub_distrib,hA,sum_neg_distrib]
  push_cast [Complex.ofReal_sum]
  simp_rw [sub_mul,sum_sub_distrib,← mul_sum]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The convolution at a fixed endpoint is absolutely integrable in the
left profile coordinate when the ordinary and boundary powers exceed one. -/
theorem bwBaxterSmoothLeft_bare_product {n : ℕ} {p : ℝ} (hp : 1 < p)
    (c : Fin (n+1) → ℝ) (hc : ∀ i, 1 < c i) (z : GRSKAnchorDiag (n+1)) :
    Integrable (fun x ↦ bwVirtualBaxterLink p x z*bwBareLeftProfile c x) ∧
      bwBaxterSmoothLeft p (bwBareLeftProfile c) z =
        ((bwVirtualLeftPrefactor p z*(∏ i, ∫ u, bwVirtualLeftScalar p c z i u):ℝ):ℂ) := by
  have hp0 : 0 < p := by linarith
  have hI (i : Fin (n+1)) : Integrable (bwVirtualLeftScalar p c z i) := by
    obtain ⟨_,_,hB⟩ := integral_whittakerLeftTwoEdge_le (s := c i-1) (t := p-1)
      (by linarith [hc i]) (by linarith)
    have hi := (hB (bwVirtualLeftA_pos hp0 z i) (bwVirtualLeftB_pos hp0 z i)).1
    change Integrable (fun u : ℝ ↦ exp ((p-c i)*u-bwVirtualLeftA p z i*exp (-u)-bwVirtualLeftB p z i*exp u))
    simpa only [sub_sub_sub_cancel_right] using hi
  have hP : Integrable (fun x : GRSKAnchorDiag (n+1) ↦
      ∏ i, bwVirtualLeftScalar p c z i (x i)) := Integrable.fintype_prod hI
  have he (x : GRSKAnchorDiag (n+1)) := bwVirtualBaxterLink_mul_bareLeftProfile hp0 c x z
  constructor
  · have hi := Complex.ofRealCLM.integrable_comp (hP.const_mul (bwVirtualLeftPrefactor p z))
    exact hi.congr (ae_of_all _ fun x ↦ (he x).symm)
  · unfold bwBaxterSmoothLeft
    simp_rw [he,integral_complex_ofReal,integral_const_mul]
    rw [integral_fintype_prod_volume_eq_prod (fun i ↦ bwVirtualLeftScalar p c z i)]

end HalfSpaceKPZ.Polymer
