module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesShift
public import HalfSpaceKPZ.Polymer.WhittakerBarnesResidueDet
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # The first poles of the scalar Whittaker Barnes integrals -/

public section

open Finset Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem integrable_analytic_div_one_pole {A : ℂ → ℂ} {l r c D p : ℝ} {K : ℕ}
    (hA : ∀ z : ℂ, z.re ∈ Icc l r → AnalyticAt ℂ A z) (hp : 0 < p)
    (hG : ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖A ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (-p*|y|))
    {x : ℝ} (hx : x ∈ Icc l r) (hne : x ≠ c) :
    Integrable (fun y : ℝ ↦ A ((x:ℂ)+(y:ℂ)*Complex.I)/((x:ℂ)+(y:ℂ)*Complex.I-(c:ℂ))) := by
  let Z (y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  have hr (y : ℝ) : (Z y).re = x := by simp [Z,Complex.add_re,Complex.mul_re]
  have hz (y : ℝ) : Z y-(c:ℂ) ≠ 0 := by
    intro h
    exact hne (by simpa only [Complex.sub_re,Complex.ofReal_re,Complex.zero_re,hr,sub_eq_zero] using
      (congrArg Complex.re h))
  have hC : Continuous (fun y ↦ A (Z y)/(Z y-(c:ℂ))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hX : (Z y).re ∈ Icc l r := by rw [hr]; exact hx
    exact ((hA _ hX).continuousAt.comp (show ContinuousAt Z y by unfold Z; fun_prop)).div
      (by fun_prop) (hz y)
  refine ((integrable_one_add_abs_pow_mul_exp_neg_abs K hp).const_mul (D/|x-c|)).mono'
    hC.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_div]
  have hden : |x-c| ≤ ‖Z y-(c:ℂ)‖ := by
    simpa only [Complex.sub_re,hr,Complex.ofReal_re] using Complex.abs_re_le_norm (Z y-(c:ℂ))
  exact (div_le_div₀ ((norm_nonneg _).trans (hG x hx y)) (hG x hx y)
    (abs_pos.mpr (sub_ne_zero.mpr hne)) hden).trans_eq (by ring)

private theorem verticalIntegral_sub_analytic_div_one_pole {A : ℂ → ℂ} {l r c D p : ℝ} {K : ℕ}
    (hl : l < c) (hr : c < r) (hA : ∀ z : ℂ, z.re ∈ Icc l r → AnalyticAt ℂ A z) (hp : 0 < p)
    (hG : ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖A ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (-p*|y|)) :
    (∫ y : ℝ, A ((r:ℂ)+(y:ℂ)*Complex.I)/((r:ℂ)+(y:ℂ)*Complex.I-(c:ℂ))) -
      (∫ y : ℝ, A ((l:ℂ)+(y:ℂ)*Complex.I)/((l:ℂ)+(y:ℂ)*Complex.I-(c:ℂ))) = (2*π:ℝ)*A (c:ℂ) := by
  let F (z : ℂ) := A z/(z-(c:ℂ))
  have hlr := (hl.trans hr).le
  have hI (y : ℝ) (hy : y ≠ 0) : IntervalIntegrable (fun x ↦ F ((x:ℂ)+(y:ℂ)*Complex.I)) volume l r := by
    rw [← uIcc_of_le hlr] at hA
    apply ContinuousOn.intervalIntegrable
    intro x hx
    let z (v : ℝ) := (v:ℂ)+(y:ℂ)*Complex.I
    have hz : (z x).re = x := by simp [z,Complex.add_re,Complex.mul_re]
    have hne : z x-(c:ℂ) ≠ 0 := by
      intro h
      exact hy (by simpa [z,Complex.add_im,Complex.sub_im,Complex.mul_im] using congrArg Complex.im h)
    have hX : (z x).re ∈ uIcc l r := by rw [hz]; exact hx
    exact ((hA _ hX).continuousAt.comp (show ContinuousAt z x by unfold z; fun_prop)).div
      (by fun_prop) hne |>.continuousWithinAt
  have hB (x : ℝ) (hx : x ∈ Icc l r) (y : ℝ) (hy : 1 ≤ |y|) :
      ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (-p*|y|) := by
    let Z := (x:ℂ)+(y:ℂ)*Complex.I
    have hz : 1 ≤ ‖Z-(c:ℂ)‖ := by
      refine hy.trans ?_
      simpa [Z,Complex.add_im,Complex.sub_im,Complex.mul_im] using Complex.abs_im_le_norm (Z-(c:ℂ))
    exact (norm_div _ _).le.trans ((div_le_self (norm_nonneg _) hz).trans (hG x hx y))
  have hH (e : ℝ) (he : |e| = 1) := tendsto_barnes_horizontal_integral hlr hp he hB
  refine verticalIntegral_sub_eq_of_single_real_pole (f := F) (g := dslope A (c:ℂ)) hl hr (A (c:ℂ)) ?_
    (fun z hz ↦ ((hA z hz).dslope _).differentiableAt.differentiableWithinAt)
    (integrable_analytic_div_one_pole hA hp hG ⟨le_rfl,hlr⟩ hl.ne)
    (integrable_analytic_div_one_pole hA hp hG ⟨hlr,le_rfl⟩ hr.ne') hI ?_ ?_
  · intro z hz
    dsimp only [F]
    rw [dslope_of_ne _ hz,slope_def_field,sub_div,div_eq_mul_inv,div_eq_mul_inv]
  · simpa only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_natCast] using hH (-1) (by norm_num)
  · simpa only [one_mul,Complex.ofReal_natCast] using hH 1 (by norm_num)

/-- The barycentric decomposition of a product of simple inverse factors. -/
theorem whittakerBarnes_inv_prod_eq_sum {n : ℕ} (b : Fin (n+1) → ℝ) (hInj : Function.Injective b)
    (z : ℂ) (hZ : ∀ i, z ≠ (b i:ℂ)) :
    (∏ i, ((b i:ℂ)-z))⁻¹ =
      ∑ i, (∏ j ∈ univ.erase i, ((b j:ℂ)-(b i:ℂ))⁻¹)*((b i:ℂ)-z)⁻¹ := by
  let v (i : Fin (n+1)) := -(b i:ℂ)
  have hV : Function.Injective v := fun i j h ↦ hInj (Complex.ofReal_injective (neg_injective h))
  have hne (i : Fin (n+1)) (_ : i ∈ Finset.univ) : -z ≠ v i := fun h ↦ hZ i (neg_injective h)
  have h := Lagrange.eval_interpolate_not_at_node (s := univ) (v := v) (x := -z) (fun _ ↦ (1:ℂ)) hne
  have hOne : Lagrange.interpolate univ v (fun _ ↦ (1:ℂ)) = 1 :=
    Lagrange.interpolate_one hV.injOn univ_nonempty
  rw [hOne,Polynomial.eval_one,Lagrange.eval_nodal] at h
  simp only [mul_one,Lagrange.nodalWeight,v,neg_sub_neg] at h
  exact (inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm))

private theorem whittakerBarnesIntegrand_eq_shifted_div {n : ℕ} (a b : Fin (n+1) → ℝ)
    (k : ℕ) (t θ : ℝ) (z : ℂ) (hZ : ∀ i, z ≠ (b i:ℂ)) :
    whittakerBarnesIntegrand a b k t θ z =
      whittakerBarnesIntegrand a (fun i ↦ b i+1) k t θ z * (∏ i, ((b i:ℂ)-z))⁻¹ := by
  have hΓ (i : Fin (n+1)) : Complex.Gamma (((b i+1:ℝ):ℂ)-z) =
      ((b i:ℂ)-z)*Complex.Gamma ((b i:ℂ)-z) := by
    rw [Complex.ofReal_add,Complex.ofReal_one,show (b i:ℂ)+1-z = (b i:ℂ)-z+1 by ring,
      Complex.Gamma_add_one _ (sub_ne_zero.mpr (hZ i).symm)]
  have hn : (∏ i, ((b i:ℂ)-z)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hZ i).symm
  simp only [whittakerBarnesIntegrand,whittakerBarnesGammaProduct,hΓ,prod_mul_distrib]
  field_simp

private theorem whittakerBarnesResidueWeight_mul {n : ℕ} (b : Fin (n+1) → ℝ) (hInj : Function.Injective b)
    (i : Fin (n+1)) :
    (∏ j ∈ univ.erase i, ((b j:ℂ)-(b i:ℂ))⁻¹)*∏ j, Complex.Gamma (((b j+1:ℝ):ℂ)-(b i:ℂ)) =
      whittakerBarnesNodeGamma b i := by
  have hΓ (j : Fin (n+1)) (hji : j ∈ univ.erase i) : Complex.Gamma (((b j+1:ℝ):ℂ)-(b i:ℂ)) =
      ((b j:ℂ)-(b i:ℂ))*Complex.Gamma ((b j:ℂ)-(b i:ℂ)) := by
    have hn : (b j:ℂ)-(b i:ℂ) ≠ 0 := sub_ne_zero.mpr
      (Complex.ofReal_injective.ne (hInj.ne (mem_erase.mp hji).1))
    rw [Complex.ofReal_add,Complex.ofReal_one,show (b j:ℂ)+1-(b i:ℂ) = (b j:ℂ)-(b i:ℂ)+1 by ring,
      Complex.Gamma_add_one _ hn]
  rw [← prod_erase_mul _ _ (mem_univ i),show (((b i+1:ℝ):ℂ)-(b i:ℂ)) = 1 by push_cast; ring,
    Complex.Gamma_one,mul_one,← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [hΓ j hj,← mul_assoc,inv_mul_cancel₀,one_mul]
  exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hInj.ne (mem_erase.mp hj).1))

/-- Moving past the first, distinct poles adds precisely their Gamma
residues. The new line lies before all poles in the next translate. -/
theorem whittakerBarnesMomentAt_eq_add_firstResidues {n : ℕ} (a b : Fin (n+1) → ℝ)
    (k : ℕ) (t θ : ℝ) {c : ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hInj : Function.Injective b)
    (hc : ∀ i, b i < c) (hc' : ∀ i, c < b i+1) (hθ : |θ| ≤ n*π) :
    whittakerBarnesMomentAt a b k t θ 0 = whittakerBarnesMomentAt a b k t θ c +
      ∑ i, (b i:ℂ)^k*Complex.exp (((t:ℂ)+(θ:ℂ)*Complex.I)*(b i:ℂ))*
        ((∏ j, Complex.Gamma ((a j:ℂ)+(b i:ℂ)))*whittakerBarnesNodeGamma b i) := by
  let A := whittakerBarnesIntegrand a (fun i ↦ b i+1) k t θ
  let C (i : Fin (n+1)) := ∏ j ∈ univ.erase i, ((b j:ℂ)-(b i:ℂ))⁻¹
  let F (i : Fin (n+1)) (z : ℂ) := C i*(A z/(z-(b i:ℂ)))
  let Z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  have hC : 0 < c := (hb 0).trans (hc 0)
  have hLa (i : Fin (n+1)) : 0 < a i+0 := by simpa using ha i
  have hRb (i : Fin (n+1)) : 0 < b i+1-c := sub_pos.mpr (hc' i)
  have hA (z : ℂ) (hz : z.re ∈ Icc 0 c) : AnalyticAt ℂ A z := by
    have hd : DifferentiableOn ℂ A {w | (∀ i, 0 < a i+w.re) ∧ (∀ i, 0 < b i+1-w.re)} := by
      intro w hw
      exact (differentiableAt_whittakerBarnesIntegrand a (fun i ↦ b i+1) k t θ w hw.1 hw.2).differentiableWithinAt
    have hL : IsOpen {w : ℂ | ∀ i, 0 < a i+w.re} := by
      rw [show {w : ℂ | ∀ i, 0 < a i+w.re} = ⋂ i, {w : ℂ | 0 < a i+w.re} by ext w; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)
    have hR : IsOpen {w : ℂ | ∀ i, 0 < b i+1-w.re} := by
      rw [show {w : ℂ | ∀ i, 0 < b i+1-w.re} = ⋂ i, {w : ℂ | 0 < b i+1-w.re} by ext w; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_const.sub Complex.continuous_re)
    apply hd.analyticAt ((hL.inter hR).mem_nhds ?_)
    exact ⟨fun i ↦ by linarith [ha i,hz.1],fun i ↦ by linarith [hRb i,hz.2]⟩
  obtain ⟨D,hD,K,hK⟩ := exists_whittakerBarnesIntegrand_bound a (fun i ↦ b i+1) k hLa hRb hθ
  have hG (x : ℝ) (hx : x ∈ Icc 0 c) (y : ℝ) : ‖A (Z x y)‖ ≤
      (D*exp (|t| * c))*(1+|y|)^K*exp (-π*|y|) := by
    have htx : t*x ≤ |t| * c := (le_abs_self _).trans (by
      rw [abs_mul,abs_of_nonneg hx.1]
      exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _))
    have he := exp_le_exp.mpr htx
    exact (hK t x hx y).trans (by gcongr)
  have hI (i : Fin (n+1)) (x : ℝ) (hx : x ∈ Icc 0 c) (hne : x ≠ b i) :
      Integrable (fun y ↦ F i (Z x y)) := (integrable_analytic_div_one_pole hA pi_pos hG hx hne).const_mul _
  have hSplit (x : ℝ) (hne : ∀ i, x ≠ b i) (y : ℝ) :
      whittakerBarnesIntegrand a b k t θ (Z x y) = -∑ i, F i (Z x y) := by
    have hZ (i : Fin (n+1)) : Z x y ≠ (b i:ℂ) := fun he ↦ hne i
      (by simpa [Z,Complex.add_re,Complex.mul_re] using congrArg Complex.re he)
    rw [whittakerBarnesIntegrand_eq_shifted_div a b k t θ _ hZ,whittakerBarnes_inv_prod_eq_sum b hInj _ hZ,
      Finset.mul_sum,← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [F,C,div_eq_mul_inv]
    rw [show ((b i:ℂ)-Z x y) = -(Z x y-(b i:ℂ)) by ring,inv_neg]
    ring
  have hEq (x : ℝ) (hx : x ∈ Icc 0 c) (hne : ∀ i, x ≠ b i) :
      whittakerBarnesMomentAt a b k t θ x = -(2*(π:ℂ))⁻¹*∑ i, ∫ y, F i (Z x y) := by
    unfold whittakerBarnesMomentAt
    change (2*(π:ℂ))⁻¹*(∫ y, whittakerBarnesIntegrand a b k t θ (Z x y)) = _
    simp_rw [hSplit x hne,integral_neg,integral_finsetSum _ (fun i _ ↦ hI i x hx (hne i)),neg_mul,mul_neg]
  have hEach (i : Fin (n+1)) : (∫ y, F i (Z c y))-(∫ y, F i (Z 0 y)) =
      (2*π:ℝ)*(C i*A (b i:ℂ)) := by
    change (∫ y, C i*(A (Z c y)/(Z c y-(b i:ℂ)))) -
      (∫ y, C i*(A (Z 0 y)/(Z 0 y-(b i:ℂ)))) = _
    simp only [integral_const_mul,← mul_sub]
    rw [verticalIntegral_sub_analytic_div_one_pole (hb i) (hc i) hA pi_pos hG]
    ring
  have hSum := congrArg (fun z : ℂ ↦ (2*(π:ℂ))⁻¹*z)
    (sum_congr (s₁ := (Finset.univ : Finset (Fin (n+1)))) rfl fun i _ ↦ hEach i)
  have hπ : (2*(π:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  simp only [sum_sub_distrib,← mul_sum,Complex.ofReal_mul,Complex.ofReal_ofNat] at hSum
  rw [← mul_assoc,inv_mul_cancel₀ hπ,one_mul] at hSum
  have hRes (i : Fin (n+1)) : C i*A (b i:ℂ) = (b i:ℂ)^k*Complex.exp (((t:ℂ)+(θ:ℂ)*Complex.I)*(b i:ℂ))*
      ((∏ j, Complex.Gamma ((a j:ℂ)+(b i:ℂ)))*whittakerBarnesNodeGamma b i) := by
    dsimp only [A,whittakerBarnesIntegrand,whittakerBarnesGammaProduct]
    rw [show ∀ x y z w : ℂ, x*(y*(z*w)) = y*(z*(x*w)) from fun x y z w ↦ by ring]
    rw [whittakerBarnesResidueWeight_mul b hInj i]
  simp_rw [← hRes]
  rw [hEq 0 ⟨le_rfl,hC.le⟩ (fun i ↦ (hb i).ne),hEq c ⟨hC.le,le_rfl⟩ (fun i ↦ (hc i).ne')]
  linear_combination hSum

/-- On a shifted line before the next poles, the Barnes moment is bounded
by a constant times the exact exponential in the logarithmic argument. -/
theorem exists_norm_whittakerBarnesMomentAt_first_strip_le {n : ℕ} (a b : Fin (n+1) → ℝ)
    (k : ℕ) {θ x : ℝ} (ha : ∀ i, 0 < a i+x) (hb : ∀ i, x < b i+1)
    (hX : ∀ i, x ≠ b i) (hθ : |θ| ≤ n*π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖whittakerBarnesMomentAt a b k t θ x‖ ≤ C*exp (t*x) := by
  let Z (y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  let C₀ : ℝ := ∏ i, |x-b i|⁻¹
  let V (t y : ℝ) := whittakerBarnesIntegrand a b k t θ (Z y)
  have hA (i : Fin (n+1)) : 0 < b i+1-x := sub_pos.mpr (hb i)
  obtain ⟨D,hD,K,hG⟩ := exists_whittakerBarnesIntegrand_bound a (fun i ↦ b i+1) k ha hA hθ
  let B (y : ℝ) := (1+|y|)^K*exp (-π*|y|)
  have hI : Integrable B := integrable_one_add_abs_pow_mul_exp_neg_abs K pi_pos
  have hC₀ : 0 ≤ C₀ := prod_nonneg fun i _ ↦ inv_nonneg.mpr (abs_nonneg _)
  have hz (i : Fin (n+1)) (y : ℝ) : Z y ≠ (b i:ℂ) := fun he ↦ hX i
    (by simpa [Z,Complex.add_re,Complex.mul_re] using congrArg Complex.re he)
  have hBound (t y : ℝ) : ‖V t y‖ ≤ (D*C₀*exp (t*x))*B y := by
    dsimp only [V]
    rw [whittakerBarnesIntegrand_eq_shifted_div a b k t θ _ (fun i ↦ hz i y),norm_mul,norm_inv,norm_prod,
      ← Finset.prod_inv_distrib]
    have hInv : (∏ i, ‖(b i:ℂ)-Z y‖⁻¹) ≤ C₀ := by
      apply prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (norm_nonneg _))
      intro i _
      apply inv_anti₀ (abs_pos.mpr (sub_ne_zero.mpr (hX i)))
      simpa [Z,Complex.sub_re,Complex.add_re,Complex.mul_re,abs_sub_comm] using
        (Complex.abs_re_le_norm ((b i:ℂ)-Z y))
    refine (mul_le_mul (hG t x ⟨le_rfl,le_rfl⟩ y) hInv (prod_nonneg fun i _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (show 0 ≤ D*exp (t*x)*(1+|y|)^K*exp (-π*|y|) by positivity)).trans_eq ?_
    dsimp only [B]
    ring
  have hMeas (t : ℝ) : Continuous (V t) := by
    have hRep : V t = fun y ↦ whittakerBarnesIntegrand a (fun i ↦ b i+1) k t θ (Z y) *
        (∏ i, ((b i:ℂ)-Z y))⁻¹ := by
      funext y
      exact whittakerBarnesIntegrand_eq_shifted_div a b k t θ _ (fun i ↦ hz i y)
    have hNum : Continuous (fun y ↦ whittakerBarnesIntegrand a (fun i ↦ b i+1) k t θ (Z y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hZ : (Z y).re = x := by simp [Z,Complex.add_re,Complex.mul_re]
      exact (differentiableAt_whittakerBarnesIntegrand a (fun i ↦ b i+1) k t θ _
        (by simpa only [hZ] using ha) (by simpa only [hZ] using hA)).continuousAt.comp (by unfold Z; fun_prop)
    rw [hRep]
    refine hNum.mul ((continuous_finsetProd _ fun i _ ↦ continuous_const.sub (by unfold Z; fun_prop)).inv₀ ?_)
    intro y
    exact prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hz i y).symm
  let C := ‖(2*(π:ℂ))⁻¹‖*(D*C₀)*(∫ y, B y)
  have hPos : 0 ≤ ∫ y, B y := integral_nonneg fun y ↦ by unfold B; positivity
  refine ⟨C,by unfold C; positivity,fun t ↦ ?_⟩
  have hV := ((hI.const_mul (D*C₀*exp (t*x))).mono' (hMeas t).aestronglyMeasurable
    (ae_of_all _ (hBound t)))
  change ‖(2*(π:ℂ))⁻¹*(∫ y, V t y)‖ ≤ C*exp (t*x)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono hV.norm (hI.const_mul _) (hBound t))) (norm_nonneg _)).trans_eq ?_
  rw [integral_const_mul]
  unfold C
  ring

end HalfSpaceKPZ.Polymer
