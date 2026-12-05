module

public import HalfSpaceKPZ.Polymer.ACQInitialContourBounds
public import HalfSpaceKPZ.Polymer.ACQVerticalKernelLimit
public import HalfSpaceKPZ.Polymer.LogGammaMoments

/-! # Exact centering of the finite square Mellin factor at its saddle -/

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The centered square profile is the reciprocal of the normalized
Mellin factor throughout the strip between its first Gamma poles. -/
theorem logGammaMellinFactor_square_centered_mul {N : ℕ} (hN : 0 < N)
    (n : ℕ) (a : ℝ) (z : ℂ) (hz : |z.re| < latticeTheta N) :
    let c := (latticeTheta N:ℂ)
    let r := exp a*(N:ℝ)^(n+1)
    logGammaMellinFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 2*latticeTheta N) r (c+z) *
      (Complex.exp (-(a:ℂ)*z)*acqSquareGammaRatio (√(N:ℝ)) z^(n+1)) =
      Complex.exp ((log r:ℂ)*c) := by
  intro c r
  let m := n+1
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hlog : log r = a+(m:ℝ)*(2*log (√(N:ℝ))) := by
    unfold r
    rw [log_mul (exp_ne_zero _) (pow_ne_zero _ hN₀.ne'),log_exp,log_pow,log_sqrt hN₀.le]
    push_cast
    unfold m
    push_cast
    ring
  have hΓ (w : ℂ) (hw : 0 < w.re) : Complex.Gamma w ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro k hk
    rw [hk,Complex.neg_re,Complex.natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hplus : Complex.Gamma (c+z) ≠ 0 := hΓ _ (by
    rw [Complex.add_re,Complex.ofReal_re]
    linarith [(abs_lt.mp hz).1])
  have hminus : Complex.Gamma (c-z) ≠ 0 := hΓ _ (by
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith [(abs_lt.mp hz).2])
  have harg : ((2*latticeTheta N:ℝ):ℂ)-(c+z) = c-z := by
    push_cast
    unfold c
    ring
  have hc : ((√(N:ℝ):ℝ):ℂ)+1/2 = c := by unfold c latticeTheta; push_cast; norm_num
  simp only [logGammaMellinFactor,Complex.ofReal_zero,sub_zero,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,harg,acqSquareGammaRatio,hc]
  change Complex.exp ((log r:ℂ)*(c+z))*Complex.Gamma (c-z)^m*((Complex.Gamma (c+z))⁻¹)^m *
      (Complex.exp (-(a:ℂ)*z)*(Complex.exp (-2*z*(log (√(N:ℝ)):ℂ))*
        (Complex.Gamma (c+z)/Complex.Gamma (c-z)))^m) = _
  rw [mul_pow,← Complex.exp_mul_natCast,inv_pow,div_pow,
    show (log r:ℂ)*(c+z) = (log r:ℂ)*c + (a:ℂ)*z +
      ((2:ℂ)*z*(log (√(N:ℝ)):ℂ))*(m:ℂ) by rw [hlog]; push_cast; ring,
    Complex.exp_add,Complex.exp_add,show (-(a:ℂ))*z = -((a:ℂ)*z) by ring,
    show (-2:ℂ)*z*(log (√(N:ℝ)):ℂ)*(m:ℂ) = -((2:ℂ)*z*(log (√(N:ℝ)):ℂ)*(m:ℂ)) by ring,
    Complex.exp_neg,Complex.exp_neg]
  field_simp [hplus,hminus,Complex.exp_ne_zero]

/-- With the exact lattice Laplace argument, the Mellin factor on the left
saddle line is the reciprocal of the contour factor used in the Gram limit. -/
theorem logGammaMellinFactor_square_left_mul {N : ℕ} (hN : 0 < N) (κ s u : ℝ) :
    let t := 2*κ^3
    let c := (latticeTheta N:ℂ)
    let n := ⌊t*(N:ℝ)/2⌋.toNat
    let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
    logGammaMellinFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 2*latticeTheta N) r
        (c+acqSquareLeftLine u) *
      (Complex.exp ((κ:ℂ)*(s:ℂ)*acqSquareLeftLine u)*acqSquareLeftWeight t N u) =
      Complex.exp ((log r:ℂ)*c) := by
  intro t c n r
  have hz : |(acqSquareLeftLine u).re| < latticeTheta N := by
    unfold acqSquareLeftLine latticeTheta
    norm_num [Complex.add_re,Complex.mul_re,Complex.div_ofNat_re]
    linarith [sqrt_nonneg (N:ℝ)]
  have h := logGammaMellinFactor_square_centered_mul hN n (t/24-κ*s) (acqSquareLeftLine u) hz
  convert h using 2
  rw [acqSquareLeftWeight,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem logGammaMellinFactor_square_reflect_mul {N : ℕ} (n : ℕ) (r : ℝ) (z : ℂ)
    (hz : |z.re| < latticeTheta N) :
    let c := (latticeTheta N:ℂ)
    let F := logGammaMellinFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 2*latticeTheta N) r
    F (c+z)*F (c-z) = Complex.exp ((log r:ℂ)*c)^2 := by
  intro c F
  have hΓ (w : ℂ) (hw : 0 < w.re) : Complex.Gamma w ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro k hk
    rw [hk,Complex.neg_re,Complex.natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₁ := hΓ (c+z) (by simp only [c,Complex.add_re,Complex.ofReal_re]; linarith [(abs_lt.mp hz).1])
  have h₂ := hΓ (c-z) (by simp only [c,Complex.sub_re,Complex.ofReal_re]; linarith [(abs_lt.mp hz).2])
  have hPlus : ((2*latticeTheta N:ℝ):ℂ)-(c-z) = c+z := by push_cast; unfold c; ring
  have hMinus : ((2*latticeTheta N:ℝ):ℂ)-(c+z) = c-z := by push_cast; unfold c; ring
  simp only [F,logGammaMellinFactor,Complex.ofReal_zero,sub_zero,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,hPlus,hMinus]
  rw [show (log r:ℂ)*(c+z) = (log r:ℂ)*c + (log r:ℂ)*z by ring,
    show (log r:ℂ)*(c-z) = (log r:ℂ)*c + -((log r:ℂ)*z) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]
  calc
    _ = Complex.exp ((log r:ℂ)*c)^2 *
        (Complex.exp ((log r:ℂ)*z)*(Complex.exp ((log r:ℂ)*z))⁻¹) *
        (Complex.Gamma (c+z)*(Complex.Gamma (c+z))⁻¹)^(n+1) *
        (Complex.Gamma (c-z)*(Complex.Gamma (c-z))⁻¹)^(n+1) := by
      simp only [mul_pow]
      ring
    _ = _ := by simp [h₁,h₂,Complex.exp_ne_zero]

/-- The quotient of the two Mellin factors on the saddle lines is the
product of the centered left-line weights. -/
theorem logGammaMellinFactor_square_saddle_ratio {N : ℕ} (hN : 0 < N) (κ s u v : ℝ) :
    let t := 2*κ^3
    let c := (latticeTheta N:ℂ)
    let n := ⌊t*(N:ℝ)/2⌋.toNat
    let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
    let F := logGammaMellinFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 2*latticeTheta N) r
    let G := fun p : ℝ ↦ Complex.exp ((κ:ℂ)*(s:ℂ)*acqSquareLeftLine p)*acqSquareLeftWeight t N p
    F (c-acqSquareLeftLine v) / F (c+acqSquareLeftLine u) = G u*G v := by
  intro t c n r F G
  let L (x : ℝ) := F (c+acqSquareLeftLine x)
  let E := Complex.exp ((log r:ℂ)*c)
  have hL (x : ℝ) : L x*G x = E := logGammaMellinFactor_square_left_mul hN κ s x
  have hL₀ (x : ℝ) : L x ≠ 0 := by
    have h : L x*G x ≠ 0 := (hL x).trans_ne (Complex.exp_ne_zero _)
    exact (mul_ne_zero_iff.mp h).1
  have hz : |(acqSquareLeftLine v).re| < latticeTheta N := by
    unfold acqSquareLeftLine latticeTheta
    norm_num [Complex.add_re,Complex.mul_re,Complex.div_ofNat_re]
    linarith [sqrt_nonneg (N:ℝ)]
  have hR : L v*F (c-acqSquareLeftLine v) = E^2 := logGammaMellinFactor_square_reflect_mul n r _ hz
  apply (div_eq_iff (hL₀ u)).mpr
  apply mul_left_cancel₀ (hL₀ v)
  change L v*F (c-acqSquareLeftLine v) = L v*(G u*G v*L u)
  rw [hR,show L v*(G u*G v*L u) = (L u*G u)*(L v*G v) by ring,hL,hL,pow_two]

end HalfSpaceKPZ.Polymer
