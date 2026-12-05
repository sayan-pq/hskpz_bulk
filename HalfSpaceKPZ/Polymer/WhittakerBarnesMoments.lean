module

public import HalfSpaceKPZ.Polymer.WhittakerGammaDecay
public import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Absolute convergence and derivatives of the Barnes moments -/

public section

open Finset Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The scalar Gamma product in each Whittaker Barnes moment. -/
@[expose] noncomputable def whittakerBarnesGammaProduct {d : ℕ} (a b : Fin d → ℝ) (z : ℂ) : ℂ :=
  (∏ i, Complex.Gamma ((a i:ℂ)+z)) * ∏ i, Complex.Gamma ((b i:ℂ)-z)

/-- The complex Barnes integrand with logarithmic argument `t+iθ`. -/
@[expose] noncomputable def whittakerBarnesIntegrand {d : ℕ} (a b : Fin d → ℝ)
    (k : ℕ) (t θ : ℝ) (z : ℂ) : ℂ :=
  z^k*Complex.exp (((t:ℂ)+(θ:ℂ)*Complex.I)*z)*whittakerBarnesGammaProduct a b z

/-- Normalized Barnes moment on the vertical line with real part `x`. -/
@[expose] noncomputable def whittakerBarnesMomentAt {d : ℕ} (a b : Fin d → ℝ)
    (k : ℕ) (t θ x : ℝ) : ℂ :=
  (2*(π:ℂ))⁻¹ * ∫ y : ℝ, whittakerBarnesIntegrand a b k t θ ((x:ℂ)+(y:ℂ)*Complex.I)

private theorem differentiableAt_Gamma_pos_re {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro m hm
  have h := congrArg Complex.re hm
  simp only [Complex.neg_re,Complex.natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The Barnes integrand is holomorphic in the common positive Gamma strip. -/
theorem differentiableAt_whittakerBarnesIntegrand {d : ℕ} (a b : Fin d → ℝ) (k : ℕ) (t θ : ℝ)
    (z : ℂ) (ha : ∀ i, 0 < a i+z.re) (hb : ∀ i, 0 < b i-z.re) :
    DifferentiableAt ℂ (whittakerBarnesIntegrand a b k t θ) z := by
  have hA (i : Fin d) : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((a i:ℂ)+w)) z :=
    (differentiableAt_Gamma_pos_re (by simpa only [Complex.add_re,Complex.ofReal_re] using ha i)).comp z
      (by fun_prop)
  have hB (i : Fin d) : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((b i:ℂ)-w)) z :=
    (differentiableAt_Gamma_pos_re (by simpa only [Complex.sub_re,Complex.ofReal_re] using hb i)).comp z
      (by fun_prop)
  unfold whittakerBarnesIntegrand whittakerBarnesGammaProduct
  fun_prop

/-- Uniform exponential decay survives all polynomial moments and every
rotation used in the rank-`n+1` Barnes determinant. -/
theorem exists_whittakerBarnesIntegrand_bound {n : ℕ} (a b : Fin (n+1) → ℝ) (k : ℕ)
    {l r θ : ℝ} (ha : ∀ i, 0 < a i+l) (hb : ∀ i, 0 < b i-r) (hθ : |θ| ≤ n*π) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ t x : ℝ, x ∈ Icc l r → ∀ y : ℝ,
      ‖whittakerBarnesIntegrand a b k t θ ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        D*exp (t*x)*(1+|y|)^K*exp (-π*|y|) := by
  let s := min (univ.inf' Finset.univ_nonempty (fun i ↦ a i+l))
    (univ.inf' Finset.univ_nonempty (fun i ↦ b i-r))
  let u := max (univ.sup' Finset.univ_nonempty (fun i ↦ a i+r))
    (univ.sup' Finset.univ_nonempty (fun i ↦ b i-l))
  have hs : 0 < s := lt_min
    (inf'_induction (p := fun v : ℝ ↦ 0 < v) univ_nonempty _
      (fun _ hv _ hw ↦ lt_min hv hw) fun i _ ↦ ha i)
    (inf'_induction (p := fun v : ℝ ↦ 0 < v) univ_nonempty _
      (fun _ hv _ hw ↦ lt_min hv hw) fun i _ ↦ hb i)
  obtain ⟨C,hC,m,hG⟩ := exists_norm_Gamma_add_imag_bound_Icc (b := u) hs
  let B := 1+|l|+|r|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B^k*C^(2*(n+1)),by positivity,k+m*(2*(n+1)),?_⟩
  intro t x hx y
  let z := (x:ℂ)+(y:ℂ)*Complex.I
  let G := C*(1+|y|)^m*exp (-(π*|y|)/2)
  have hGs (i : Fin (n+1)) : s ≤ a i+x ∧ a i+x ≤ u := by
    have hLo : s ≤ a i+l := (min_le_left _ _).trans (inf'_le (fun j ↦ a j+l) (mem_univ i))
    have hHi : a i+r ≤ u := (le_sup' (fun j ↦ a j+r) (mem_univ i)).trans (le_max_left _ _)
    exact ⟨hLo.trans (by linarith [hx.1]),(show a i+x ≤ a i+r by linarith [hx.2]).trans hHi⟩
  have hGt (i : Fin (n+1)) : s ≤ b i-x ∧ b i-x ≤ u := by
    have hLo : s ≤ b i-r := (min_le_right _ _).trans (inf'_le (fun j ↦ b j-r) (mem_univ i))
    have hHi : b i-l ≤ u := (le_sup' (fun j ↦ b j-l) (mem_univ i)).trans (le_max_right _ _)
    exact ⟨hLo.trans (by linarith [hx.2]),(show b i-x ≤ b i-l by linarith [hx.1]).trans hHi⟩
  have hCard : (∏ _ : Fin (n+1), G) = G^(n+1) := by simp
  have hA : (∏ i : Fin (n+1), ‖Complex.Gamma ((a i:ℂ)+z)‖) ≤ G^(n+1) := by
    rw [← hCard]
    refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ ?_)
    rw [show (a i:ℂ)+z = ((a i+x:ℝ):ℂ)+(y:ℂ)*Complex.I by unfold z; push_cast; ring]
    exact hG _ (hGs i) y
  have hB' : (∏ i : Fin (n+1), ‖Complex.Gamma ((b i:ℂ)-z)‖) ≤ G^(n+1) := by
    rw [← hCard]
    refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ ?_)
    rw [show (b i:ℂ)-z = ((b i-x:ℝ):ℂ)+((-y:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring]
    simpa only [abs_neg] using hG _ (hGt i) (-y)
  have hz : ‖z‖ ≤ B*(1+|y|) := by
    have he : |x| ≤ |l|+|r| := abs_le.mpr
      ⟨by linarith [hx.1,neg_abs_le l,abs_nonneg r],by linarith [hx.2,le_abs_self r,abs_nonneg l]⟩
    have hu : ‖z‖ ≤ |x|+|y| := by
      simpa only [z,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one] using
        norm_add_le (x:ℂ) ((y:ℂ)*Complex.I)
    refine hu.trans ?_
    dsimp only [B]
    nlinarith [mul_nonneg (abs_nonneg l) (abs_nonneg y),mul_nonneg (abs_nonneg r) (abs_nonneg y)]
  have hE : ‖Complex.exp (((t:ℂ)+(θ:ℂ)*Complex.I)*z)‖ ≤ exp (t*x)*exp (n*π*|y|) := by
    rw [Complex.norm_exp,← exp_add]
    simp only [z,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add,sub_zero]
    exact exp_le_exp.mpr (by
      have hθy := (neg_le_abs (θ*y)).trans (by rw [abs_mul]; gcongr : |θ*y| ≤ n*π*|y|)
      linarith)
  change ‖whittakerBarnesIntegrand a b k t θ z‖ ≤ _
  unfold whittakerBarnesIntegrand whittakerBarnesGammaProduct
  simp only [norm_mul,norm_pow,norm_prod]
  calc
    _ ≤ (B*(1+|y|))^k*(exp (t*x)*exp (n*π*|y|))*(G^(n+1)*G^(n+1)) := by gcongr
    _ = _ := by
      unfold G
      rw [← pow_add,show n+1+(n+1) = 2*(n+1) by omega]
      simp only [mul_pow,← pow_mul,← exp_natCast_mul,pow_add]
      have he : exp (n*π*|y|)*exp ((↑(2*(n+1)):ℝ)*(-(π*|y|)/2)) = exp (-π*|y|) := by
        rw [← exp_add]
        congr 1
        push_cast
        ring
      linear_combination (B^k*C^(2*(n+1))*exp (t*x)*(1+|y|)^k*(1+|y|)^(m*(2*(n+1))))*he

/-- Absolute convergence on a single line in the positive Gamma strip. -/
theorem integrable_whittakerBarnesIntegrand {n : ℕ} (a b : Fin (n+1) → ℝ) (k : ℕ) (t θ x : ℝ)
    (ha : ∀ i, 0 < a i+x) (hb : ∀ i, 0 < b i-x) (hθ : |θ| ≤ n*π) :
    Integrable (fun y : ℝ ↦ whittakerBarnesIntegrand a b k t θ ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  obtain ⟨D,hD,K,hK⟩ := exists_whittakerBarnesIntegrand_bound a b k ha hb hθ
  have hC : Continuous (fun y : ℝ ↦ whittakerBarnesIntegrand a b k t θ ((x:ℂ)+(y:ℂ)*Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hZ : ((x:ℂ)+(y:ℂ)*Complex.I).re = x := by simp [Complex.add_re,Complex.mul_re]
    exact (differentiableAt_whittakerBarnesIntegrand a b k t θ _ (by simpa only [hZ] using ha)
      (by simpa only [hZ] using hb)).continuousAt.comp (by fun_prop)
  refine ((integrable_one_add_abs_pow_mul_exp_neg_abs K pi_pos).const_mul (D*exp (t*x))).mono'
    hC.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  exact (hK t x ⟨le_rfl,le_rfl⟩ y).trans_eq (by ring)

/-- Differentiating a normalized Barnes moment in its logarithmic argument
raises the polynomial degree by one. -/
theorem hasDerivAt_whittakerBarnesMomentAt_zero {n : ℕ} (a b : Fin (n+1) → ℝ) (k : ℕ)
    (t θ : ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hθ : |θ| ≤ n*π) :
    HasDerivAt (fun s ↦ whittakerBarnesMomentAt a b k s θ 0)
      (whittakerBarnesMomentAt a b (k+1) t θ 0) t := by
  have hA (i : Fin (n+1)) : 0 < a i+0 := by simpa using ha i
  have hB (i : Fin (n+1)) : 0 < b i-0 := by simpa using hb i
  let F (m : ℕ) (s y : ℝ) := whittakerBarnesIntegrand a b m s θ ((0:ℂ)+(y:ℂ)*Complex.I)
  have hI (m : ℕ) (s : ℝ) : Integrable (F m s) :=
    integrable_whittakerBarnesIntegrand a b m s θ 0 hA hB hθ
  obtain ⟨D,_,K,hK⟩ := exists_whittakerBarnesIntegrand_bound a b (k+1) hA hB hθ
  have hD (y s : ℝ) : HasDerivAt (fun v ↦ F k v y) (F (k+1) s y) s := by
    let z := (0:ℂ)+(y:ℂ)*Complex.I
    have hLin : HasDerivAt (fun v : ℝ ↦ ((v:ℂ)+(θ:ℂ)*Complex.I)*z) z s := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((θ:ℂ)*Complex.I)).mul_const z
    have hE := (Complex.hasDerivAt_exp _).scomp s hLin
    convert (hE.const_mul (z^k)).mul_const (whittakerBarnesGammaProduct a b z) using 1
    · rfl
    · simp only [F,whittakerBarnesIntegrand,z,pow_succ,smul_eq_mul]
      ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (bound := fun y : ℝ ↦ D*((1+|y|)^K*exp (-π*|y|)))
    (F := F k) (F' := F (k+1)) univ_mem
    (Eventually.of_forall fun s ↦ (hI k s).aestronglyMeasurable) (hI k t)
    (hI (k+1) t).aestronglyMeasurable (ae_of_all _ fun y s _ ↦ by
      simpa only [F,Complex.ofReal_zero,zero_add,mul_zero,exp_zero,mul_one,mul_assoc] using
        hK s 0 ⟨le_rfl,le_rfl⟩ y)
    ((integrable_one_add_abs_pow_mul_exp_neg_abs K pi_pos).const_mul D)
    (ae_of_all _ fun y s _ ↦ hD y s)).2
  exact hd.const_mul _

end HalfSpaceKPZ.Polymer
