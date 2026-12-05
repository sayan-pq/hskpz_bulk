module

public import HalfSpaceKPZ.Polymer.ACQGammaResidueShift
public import HalfSpaceKPZ.Polymer.WhittakerGammaDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds

/-! # Decay of the fixed-node Gamma contour entries -/

public section

open Filter Finset Real Set MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The only zero of `sin (π z)` in the open strip is at zero. -/
theorem complex_sin_pi_mul_ne_zero_of_strip {z : ℂ} (hl : -1 < z.re) (hu : z.re < 1)
    (h0 : z ≠ 0) : Complex.sin ((π:ℂ)*z) ≠ 0 := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  intro hs
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hs
  have hz : z = (k:ℂ) := mul_left_cancel₀ hπ (hk.trans (mul_comm _ _))
  have hre : z.re = (k:ℝ) := by simp [hz]
  have hkl : (-1:ℤ) < k := by exact_mod_cast (show -1 < (k:ℝ) by simpa only [hre] using hl)
  have hku : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by simpa only [hre] using hu)
  have hk0 : k = 0 := by omega
  exact h0 (by simp [hz,hk0])

/-- Reciprocal Gamma reflection on the strip, including its zero at the origin. -/
theorem Gamma_inv_eq_reflection_in_strip {z : ℂ} (hl : -1 < z.re) (hu : z.re < 1) :
    (Complex.Gamma z)⁻¹ = Complex.Gamma (1-z)*Complex.sin ((π:ℂ)*z)/(π:ℂ) := by
  by_cases h0 : z = 0
  · simp [h0,Complex.Gamma_zero]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hSin := complex_sin_pi_mul_ne_zero_of_strip hl hu h0
  have hG : Complex.Gamma z ≠ 0 := by
    have h := Complex.Gamma_mul_Gamma_one_sub z
    exact fun hz ↦ (div_ne_zero hπ hSin) (by rw [← h,hz,zero_mul])
  have he := Complex.Gamma_mul_Gamma_one_sub z
  apply (mul_left_cancel₀ hG)
  rw [mul_inv_cancel₀ hG,← mul_div_assoc,← mul_assoc,he]
  field_simp [hπ,hSin]

/-- The norm of the complex sine grows no faster than the exponential
of the absolute imaginary part. -/
theorem norm_complex_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ exp |z.im| := by
  unfold Complex.sin
  rw [norm_div,norm_mul,Complex.norm_I,mul_one]
  have he : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [he,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,mul_zero,Complex.I_im,mul_one,zero_sub,
    Complex.neg_im,neg_neg]
  have h₁ := exp_le_exp.mpr (le_abs_self z.im)
  have h₂ := exp_le_exp.mpr (neg_le_abs z.im)
  linarith

/-- A uniform vertical majorant for the reflected profile. The compact
interval `[l,u]` contains the real parts of the Gamma factors obtained after
reflection, including the boundary factor. -/
theorem exists_uniform_logGammaResidueProfile_bound (n : ℕ) (r : ℝ)
    {a b l u : ℝ} (hl : 0 < l) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ (α ν : Fin (n+1) → ℝ) (i : Fin (n+1)),
      (∀ j, α j-1 < a) → (∀ j, l ≤ ν j-b ∧ ν j-a ≤ u) →
      (∀ j, l ≤ 1+α j-b ∧ 1+α j-a ≤ u) → ∀ x ∈ Icc a b, ∀ y : ℝ,
      ‖logGammaResidueProfile α ν r i ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        D*(1+|y|)^K*exp (-π*|y|) := by
  obtain ⟨C,hC,k,hΓ⟩ := exists_norm_Gamma_add_imag_bound_Icc (b := u) hl
  let E := exp (|log r| *(|a| +|b|))
  refine ⟨E*C^(2*(n+1))*(π⁻¹)^n,by unfold E; positivity,k*(2*(n+1)),?_⟩
  intro α ν i ha hν hα x hx y
  let w := (x:ℂ)+(y:ℂ)*Complex.I
  let G := C*(1+|y|)^k*exp (-(π*|y|)/2)
  let S := exp (π*|y|)/π
  have hG : 0 ≤ G := by unfold G; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hν' (j : Fin (n+1)) : ‖Complex.Gamma ((ν j:ℂ)-w)‖ ≤ G := by
    rw [show (ν j:ℂ)-w = ((ν j-x:ℝ):ℂ)+((-y:ℝ):ℂ)*Complex.I by
      unfold w; rw [Complex.ofReal_sub,Complex.ofReal_neg]; ring]
    simpa only [G,abs_neg] using hΓ (ν j-x)
      ⟨by linarith [(hν j).1,hx.2],by linarith [(hν j).2,hx.1]⟩ (-y)
  have hα' (j : Fin (n+1)) : ‖Complex.Gamma (1+(α j:ℂ)-w)‖ ≤ G := by
    rw [show 1+(α j:ℂ)-w = ((1+α j-x:ℝ):ℂ)+((-y:ℝ):ℂ)*Complex.I by
      unfold w; rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_one]; ring]
    simpa only [G,abs_neg] using hΓ (1+α j-x)
      ⟨by linarith [(hα j).1,hx.2],by linarith [(hα j).2,hx.1]⟩ (-y)
  have hInv (j : Fin (n+1)) : ‖(Complex.Gamma (w-(α j:ℂ)))⁻¹‖ ≤ G*S := by
    rw [Gamma_inv_eq_reflection_in_strip
      (by dsimp [w]; simp [Complex.mul_re]; linarith [ha j,hx.1])
      (by dsimp [w]; simp [Complex.mul_re]; linarith [(hα j).1,hx.2])]
    rw [norm_div,norm_mul,Complex.norm_of_nonneg pi_pos.le]
    have hs : ‖Complex.sin ((π:ℂ)*(w-(α j:ℂ)))‖ ≤ exp (π*|y|) := by
      have h := norm_complex_sin_le_exp_abs_im ((π:ℂ)*(w-(α j:ℂ)))
      simpa [w,Complex.mul_im,Complex.add_im,Complex.sub_im,abs_mul,abs_of_pos pi_pos] using h
    have hg : ‖Complex.Gamma (1-(w-(α j:ℂ)))‖ ≤ G := by
      simpa only [sub_sub_eq_add_sub] using hα' j
    unfold S
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul hg hs (norm_nonneg _) hG) pi_pos.le
  have hE : ‖Complex.exp ((log r:ℂ)*w)‖ ≤ E := by
    rw [Complex.norm_exp]
    have hx' : |x| ≤ |a| +|b| := abs_le.mpr
      ⟨by linarith [hx.1,neg_abs_le a,abs_nonneg b],by linarith [hx.2,le_abs_self b,abs_nonneg a]⟩
    have he : log r*x ≤ |log r| *(|a| +|b|) := (le_abs_self _).trans (by
      rw [abs_mul]
      gcongr)
    simpa [w,E,Complex.mul_re,Complex.add_re] using exp_le_exp.mpr he
  have hBulk : (∏ j : Fin (n+1), ‖Complex.Gamma ((ν j:ℂ)-w)‖) ≤ G^(n+1) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod₀ (s := univ) (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hν' j))
  have hBoundary : (∏ j ∈ univ.erase i, ‖(Complex.Gamma (w-(α j:ℂ)))⁻¹‖) ≤ (G*S)^n := by
    simpa only [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.add_sub_cancel] using
      (prod_le_prod₀ (s := univ.erase i) (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hInv j))
  change ‖logGammaResidueProfile α ν r i w‖ ≤ _
  rw [logGammaResidueProfile,norm_mul,norm_mul,norm_mul,norm_prod,norm_prod]
  calc
    _ ≤ E*G^(n+1)*(G*(G*S)^n) := by
      gcongr
      exact hα' i
    _ = _ := by
      unfold G S
      simp only [div_eq_mul_inv,mul_pow,← pow_mul,← exp_natCast_mul]
      have he : exp (((n+1:ℕ):ℝ)*(-(π*|y|)/2))*exp (-(π*|y|)/2)*
          exp ((n:ℝ)*(-(π*|y|)/2))*exp ((n:ℝ)*(π*|y|)) = exp (-π*|y|) := by
        rw [← exp_add,← exp_add,← exp_add,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      rw [← he]
      rw [show 2*(n+1) = (n+1)+1+n by omega,pow_add,pow_add,
        show k*((n+1)+1+n) = k*(n+1)+k+k*n by ring]
      simp only [pow_add,pow_one]
      ring_nf

/-- The vertical profile bound for specified finite parameters. -/
theorem exists_logGammaResidueProfile_bound {n : ℕ} (α ν : Fin (n+1) → ℝ) (r : ℝ) (i : Fin (n+1))
    {a b l u : ℝ} (hl : 0 < l) (ha : ∀ j, α j-1 < a)
    (hν : ∀ j, l ≤ ν j-b ∧ ν j-a ≤ u) (hα : ∀ j, l ≤ 1+α j-b ∧ 1+α j-a ≤ u) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc a b, ∀ y : ℝ,
      ‖logGammaResidueProfile α ν r i ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        D*(1+|y|)^K*exp (-π*|y|) := by
  obtain ⟨D,hD,K,h⟩ := exists_uniform_logGammaResidueProfile_bound n r hl
  exact ⟨D,hD,K,h α ν i ha hν hα⟩

private theorem tendsto_one_add_natCast_pow_mul_exp_neg (K : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (1+(n:ℝ))^K*exp (-p*(n:ℝ))) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ p*(1+(n:ℝ))) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop hp
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp hN).const_mul ((p⁻¹)^K*exp p)
  simp only [mul_zero] at h
  apply h.congr
  intro n
  simp only [Function.comp_apply,mul_pow]
  have he : exp p*exp (-(p*(1+(n:ℝ)))) = exp (-p*(n:ℝ)) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    _ = ((p⁻¹)^K*p^K)*((1+(n:ℝ))^K*(exp p*exp (-(p*(1+(n:ℝ)))))) := by ring
    _ = _ := by rw [← mul_pow,inv_mul_cancel₀ hp.ne',one_pow,one_mul,he]

/-- Both fixed-node entries are integrable, and their difference is the
diagonal residue, whenever the Gamma parameters stay inside the stated strip. -/
theorem logGammaFixedNodeEntry_integrable_and_shift_of_strip {n : ℕ} (α ν : Fin (n+1) → ℝ)
    (r : ℝ) (i j : Fin (n+1)) {a b l u : ℝ} (hleft : a < α j) (hright : α j < b)
    (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u) :
    Integrable (fun v : ℝ ↦ logGammaFixedNodeEntry α ν r i j ((a:ℂ)+(v:ℂ)*Complex.I)) ∧
    Integrable (fun v : ℝ ↦ logGammaFixedNodeEntry α ν r i j ((b:ℂ)+(v:ℂ)*Complex.I)) ∧
    (∫ v : ℝ, logGammaFixedNodeEntry α ν r i j ((b:ℂ)+(v:ℂ)*Complex.I)) -
      (∫ v : ℝ, logGammaFixedNodeEntry α ν r i j ((a:ℂ)+(v:ℂ)*Complex.I)) =
      -(2*π:ℝ)*(if i = j then logGammaResidueProfile α ν r i (α i:ℂ) else 0) := by
  obtain ⟨D,hD,K,hG⟩ := exists_logGammaResidueProfile_bound α ν r i hl ha hν hα
  have hab := (hleft.trans hright).le
  let H := logGammaFixedNodeEntry α ν r i j
  let z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  let c := (α j:ℂ)
  have hν' (k) : b < ν k := by linarith [(hν k).1]
  have hα' : b < 1+α i := by linarith [(hα i).1]
  have hCont (x y : ℝ) (hx : x ∈ Icc a b) (hxy : z x y ≠ c) : ContinuousAt H (z x y) := by
    have hr : (z x y).re = x := by simp [z,Complex.add_re,Complex.mul_re]
    have hP := analyticAt_logGammaResidueProfile α ν r i
      (w := z x y) (fun k ↦ by rw [hr]; exact hx.2.trans_lt (hν' k))
      (by rw [hr]; exact hx.2.trans_lt hα')
    unfold H logGammaFixedNodeEntry
    exact hP.continuousAt.neg.div (by fun_prop) (sub_ne_zero.mpr hxy)
  have hRe (x y : ℝ) : (z x y-c).re = x-α j := by simp [z,c,Complex.sub_re,Complex.add_re,Complex.mul_re]
  have hIm (x y : ℝ) : (z x y-c).im = y := by simp [z,c,Complex.sub_im,Complex.add_im,Complex.mul_im]
  have hVert (x : ℝ) (hx : x ∈ Icc a b) (hne : x ≠ α j) : Integrable (fun y ↦ H (z x y)) := by
    have h₀ (y : ℝ) : z x y ≠ c := by
      intro he
      have h := hRe x y
      rw [he,sub_self,Complex.zero_re] at h
      exact hne (sub_eq_zero.mp h.symm)
    have hF : Continuous (fun y ↦ H (z x y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (hCont x y hx (h₀ y)).comp (show Continuous (z x) by unfold z; fun_prop).continuousAt
    refine ((integrable_one_add_abs_pow_mul_exp_neg_abs K pi_pos).const_mul
      (D/|x-α j|)).mono' hF.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hz : 0 < |x-α j| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hr : |x-α j| ≤ ‖z x y-c‖ := by
      rw [← hRe]
      exact Complex.abs_re_le_norm _
    unfold H logGammaFixedNodeEntry
    rw [norm_div,norm_neg]
    calc
      _ ≤ D*(1+|y|)^K*exp (-π*|y|)/|x-α j| := div_le_div₀ (by positivity) (hG x hx y) hz hr
      _ = _ := by ring
  have hHori (y : ℝ) (hy : y ≠ 0) : IntervalIntegrable (fun x ↦ H (z x y)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro x hx
    have h₀ : z x y ≠ c := by
      intro he
      have h := hIm x y
      rw [he,sub_self,Complex.zero_im] at h
      exact hy h.symm
    apply ContinuousAt.continuousWithinAt
    exact (hCont x y hx h₀).comp' (f := fun s ↦ z s y)
      (show Continuous (fun s ↦ z s y) by unfold z; fun_prop).continuousAt
  have hDecay (e : ℝ) (he : |e| = 1) :
      Tendsto (fun m : ℕ ↦ ∫ x in a..b, H (z x (e*m))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := ((tendsto_one_add_natCast_pow_mul_exp_neg K pi_pos).const_mul D).mul_const |b-a|
    simp only [mul_zero,zero_mul] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hy : |e*(m:ℝ)| = (m:ℝ) := by simp [abs_mul,he]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Icc a b := by
      simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hx
    have hz : 1 ≤ ‖z x (e*m)-c‖ := by
      have h := Complex.abs_im_le_norm (z x (e*m)-c)
      rw [hIm,hy] at h
      exact hm'.trans h
    unfold H logGammaFixedNodeEntry
    rw [norm_div,norm_neg,div_le_iff₀ (zero_lt_one.trans_le hz)]
    have h := hG x hx' (e*m)
    rw [hy] at h
    exact h.trans (by rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hz)
  have hL := hVert a ⟨le_rfl,hab⟩ hleft.ne
  have hR := hVert b ⟨hab,le_rfl⟩ hright.ne'
  exact ⟨hL,hR,logGammaFixedNodeEntry_integral_sub α ν r i j hleft hright hν' hα' hL hR
    hHori (by simpa [z,H] using hDecay (-1) (by norm_num)) (by simpa [z,H] using hDecay 1 (by norm_num))⟩

/-- Normalized Mellin contour matrix at distinct real row nodes. -/
@[expose] noncomputable def logGammaFixedNodeMatrix {d : ℕ} (α ν : Fin d → ℝ) (r s : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ (∫ v : ℝ, logGammaFixedNodeEntry α ν r i j ((s:ℂ)+(v:ℂ)*Complex.I)) /
    ((2*π:ℝ)*logGammaResidueProfile α ν r i (α i:ℂ))

/-- The residue at a distinct real row node is nonzero. -/
theorem logGammaResidueProfile_node_ne_zero {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ)
    (i : Fin d) (hα : Function.Injective α) (hν : ∀ j, α i < ν j)
    (hwidth : ∀ j, α j-1 < α i) : logGammaResidueProfile α ν r i (α i:ℂ) ≠ 0 := by
  unfold logGammaResidueProfile
  refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (prod_ne_zero_iff.mpr fun j _ ↦
    Complex.Gamma_ne_zero_of_re_pos ?_)) (mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun j hj ↦ ?_))
  · simpa [Complex.sub_re] using sub_pos.mpr (hν j)
  · rw [add_sub_cancel_right,Complex.Gamma_one]
    exact one_ne_zero
  · apply inv_ne_zero
    apply Complex.Gamma_ne_zero
    intro m hm
    have he := congrArg Complex.re hm
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at he
    cases m with
    | zero =>
      exact (mem_erase.mp hj).1 ((hα (sub_eq_zero.mp (by simpa using he))).symm)
    | succ m =>
      rw [Nat.cast_succ] at he
      linarith [hwidth j,Nat.cast_nonneg (α := ℝ) m]

/-- The fixed-node matrix on the left is the identity plus the matrix on
the right, with its exact row normalization. -/
theorem logGammaFixedNodeMatrix_left_eq_one_add_right {n : ℕ} (α ν : Fin (n+1) → ℝ)
    (r : ℝ) {a b l u : ℝ} (hαinj : Function.Injective α) (hleft : ∀ j, a < α j)
    (hright : ∀ j, α j < b) (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u) :
    logGammaFixedNodeMatrix α ν r a = 1+logGammaFixedNodeMatrix α ν r b := by
  ext i j
  have he := (logGammaFixedNodeEntry_integrable_and_shift_of_strip α ν r i j
    (hleft j) (hright j) hl ha hν hα).2.2
  have hR := logGammaResidueProfile_node_ne_zero α ν r i hαinj
    (fun k ↦ by linarith [(hν k).1,hright i]) (fun k ↦ (ha k).trans (hleft i))
  have hC : ((2*π:ℝ):ℂ)*logGammaResidueProfile α ν r i (α i:ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hR
  simp only [logGammaFixedNodeMatrix,Matrix.of_apply,Matrix.add_apply,Matrix.one_apply]
  by_cases hij : i = j
  · simp only [hij,ite_true] at he ⊢
    have hjC : ((2*π:ℝ):ℂ)*logGammaResidueProfile α ν r j (α j:ℂ) ≠ 0 := by
      simpa only [hij] using hC
    apply (div_eq_iff hjC).mpr
    rw [add_mul,one_mul,div_mul_cancel₀ _ hjC]
    linear_combination -he
  · simp only [ite_eq_right hij,mul_zero,sub_eq_zero] at he
    simp only [ite_eq_right hij,zero_add,he]

end HalfSpaceKPZ.Polymer
