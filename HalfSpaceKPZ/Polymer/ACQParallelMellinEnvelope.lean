module

public import HalfSpaceKPZ.Polymer.ACQParallelMellin
public import HalfSpaceKPZ.Polymer.GammaVerticalPowerBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds

/-! # Vertical decay on parallel log-gamma contours -/

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private theorem norm_sq_homogeneousMellin_eq (d : ℕ) (γ r a x y : ℝ) (ha : 0 < a)
    (hx : 0 < x) :
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖^2 =
      exp (2*log r*x)*(gammaVerticalPowerNorm a (γ-x) y/gammaVerticalPowerNorm a x y)^d *
        (1+y^2/a^2)^((d:ℝ)*(γ-2*x)) := by
  intro F
  let B := 1+y^2/a^2
  have hB : 0 < B := by unfold B; positivity
  let V (t : ℝ) := ‖Complex.Gamma ((t:ℂ)+(y:ℂ)*Complex.I)‖
  have hV (t : ℝ) (ht : 0 < t) : 0 < V t := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simpa [Complex.add_re,Complex.mul_re] using ht))
  have hArg : (γ:ℂ)-((x:ℂ)+(y:ℂ)*Complex.I) = conj (((γ-x:ℝ):ℂ)+(y:ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im]
  have hR : gammaVerticalPowerNorm a (γ-x) y/gammaVerticalPowerNorm a x y * B^(γ-2*x) =
      (V (γ-x)/V x)^2 := by
    unfold gammaVerticalPowerNorm
    change (V (γ-x)/V a)^2*B^(a-(γ-x))/((V x/V a)^2*B^(a-x))*B^(γ-2*x) = _
    rw [show B^(a-x) = B^(a-(γ-x))*B^(γ-2*x) by rw [← rpow_add hB]; congr 1; ring]
    field_simp [(hV a ha).ne',(hV x hx).ne', (rpow_pos_of_pos hB (a-(γ-x))).ne',
      (rpow_pos_of_pos hB (γ-2*x)).ne']
  have hPow : B^((d:ℝ)*(γ-2*x)) = (B^(γ-2*x))^d := by
    rw [mul_comm,rpow_mul hB.le,rpow_natCast]
  unfold F logGammaMellinFactor
  simp only [prod_const,card_univ,Fintype.card_fin,Complex.ofReal_zero,sub_zero,hArg,
    Complex.Gamma_conj,norm_mul,norm_pow,Complex.norm_conj,norm_inv]
  rw [hPow,mul_assoc (exp (2*log r*x)),← mul_pow,hR]
  change (‖Complex.exp ((log r:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))‖*V (γ-x)^d*(V x)⁻¹^d)^2 = _
  simp only [mul_pow,Complex.norm_exp,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero,div_eq_mul_inv,← exp_natCast_mul]
  ring_nf

private theorem shifted_quadratic_comparable (a y t : ℝ) (ha : 0 < a) :
    let B (z : ℝ) := 1+z^2/a^2
    B (y+t) ≤ 2*B t*B y ∧ B y ≤ 2*B t*B (y+t) := by
  intro B
  have h (u v : ℝ) : B (u+v) ≤ 2*B v*B u := by
    unfold B
    have hsq : (u/a+v/a)^2 ≤ 2*(u/a)^2+2*(v/a)^2 := by nlinarith only [sq_nonneg (u/a-v/a)]
    simp only [div_pow,← add_div] at hsq
    nlinarith only [hsq,show 0 ≤ (u^2/a^2)*(v^2/a^2) by positivity]
  exact ⟨h y t,by simpa only [add_neg_cancel_right,neg_sq,B] using h (y+t) (-t)⟩

/-- The ratio of the two homogeneous Mellin factors on a fixed positive
offset has a common inverse-quadratic vertical envelope once `d*δ ≥ 1`.
The constant may grow polynomially in the imaginary offset. -/
theorem exists_homogeneousMellin_parallel_ratio_envelope (d : ℕ) {a b δ γ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hγ : b+δ < γ) (hd : 1 ≤ (d:ℝ)*δ)
    (r : ℝ) :
    ∃ g C : ℝ → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ (∀ t, 0 ≤ C t) ∧
      Integrable (fun t : ℝ ↦ C t*exp (-π*|t|)) ∧
      Tendsto (fun n : ℕ ↦ g (-(n:ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ g (n:ℝ)) atTop (𝓝 0) ∧
      ∀ x ∈ Set.Icc a b, ∀ y t : ℝ,
        let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
        ‖F (((x:ℂ)+(y:ℂ)*Complex.I)+((δ:ℂ)+(t:ℂ)*Complex.I))/F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C t*g y := by
  let l := min a (γ-(b+δ))
  have hl : 0 < l := lt_min ha (sub_pos.mpr hγ)
  obtain ⟨m,hm⟩ := exists_nat_gt (γ-l)
  obtain ⟨L,U,hL,hU,hΓ⟩ := exists_gammaVerticalPowerNorm_bounds l hl m
  let B (y : ℝ) := 1+y^2/l^2
  let V (x y : ℝ) := gammaVerticalPowerNorm l x y
  let g (y : ℝ) := (B y)⁻¹
  let M := (d:ℝ)*(γ+2*(b+δ))
  have hM : 0 ≤ M := by
    unfold M
    have hb : 0 < b+δ := by linarith
    have hg : 0 < γ := hb.trans hγ
    positivity
  let D (t : ℝ) := exp (2*log r*δ)*((U/L)/(L/U))^d*(2*B t)^M
  let C (t : ℝ) := sqrt (D t)
  have hB (y : ℝ) : 0 < B y := by unfold B; positivity
  have hB₁ (y : ℝ) : 1 ≤ B y := by unfold B; exact le_add_of_nonneg_right (by positivity)
  have hgI : Integrable g := by
    convert integrable_inv_one_add_mul_sq (inv_ne_zero hl.ne') using 1
    ext y
    simp only [g,B,mul_pow,div_eq_mul_inv,inv_pow,mul_comm ((l^2)⁻¹)]
  have hAtTop : Tendsto g atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (show 0 < l^2 by positivity)
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ hp)
  have hPos : Tendsto (fun n : ℕ ↦ g (n:ℝ)) atTop (𝓝 0) := hAtTop.comp tendsto_natCast_atTop_atTop
  have hNeg : Tendsto (fun n : ℕ ↦ g (-(n:ℝ))) atTop (𝓝 0) := by simpa only [g,B,neg_sq] using hPos
  have hCI : Integrable (fun t : ℝ ↦ C t*exp (-π*|t|)) := by
    obtain ⟨k,hk⟩ := exists_nat_gt M
    let A := exp (2*log r*δ)*((U/L)/(L/U))^d
    let E := 2*(1+(l^2)⁻¹)
    have hA : 0 ≤ A := by unfold A; positivity
    have hD (t : ℝ) : D t = A*(2*B t)^M := rfl
    have hC₁ : Measurable C := by
      unfold C D B
      fun_prop
    let K := sqrt A*E^k
    have hK : 0 ≤ K := by unfold K E; positivity
    have hI := (integrable_one_add_abs_pow_mul_exp_neg_abs (2*k) Real.pi_pos).const_mul K
    refine hI.mono' (hC₁.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sqrt_nonneg _) (exp_nonneg _)),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    rw [hD,Real.sqrt_mul hA]
    have h₀ : 1 ≤ 2*B t := by linarith [hB₁ t]
    have h₁ : 2*B t ≤ E*(1+|t|)^2 := by
      unfold E B
      have ht : t^2 ≤ (1+|t|)^2 := by nlinarith [abs_nonneg t,sq_abs t]
      have hB' : 1+t^2/l^2 ≤ (1+(l^2)⁻¹)*(1+|t|)^2 := by
        rw [div_eq_mul_inv,add_mul,one_mul]
        exact add_le_add (by nlinarith [abs_nonneg t]) (by
          simpa only [mul_comm ((l^2)⁻¹)] using mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (l^2)⁻¹))
      nlinarith only [mul_le_mul_of_nonneg_left hB' (show (0:ℝ) ≤ 2 by positivity)]
    have hC' : sqrt ((2*B t)^M) ≤ (E*(1+|t|)^2)^k := by
      have hR : 1 ≤ (2*B t)^M := by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le h₀ hM
      have hS : sqrt ((2*B t)^M) ≤ (2*B t)^M := by
        apply nonneg_le_nonneg_of_sq_le_sq (by linarith)
        nlinarith [sq_sqrt (show 0 ≤ (2*B t)^M by positivity),mul_nonneg (by linarith : 0 ≤ (2*B t)^M) (sub_nonneg.mpr hR)]
      refine hS.trans ?_
      rw [← rpow_natCast]
      exact (rpow_le_rpow_of_exponent_le h₀ hk.le).trans
        (rpow_le_rpow (by positivity) h₁ (Nat.cast_nonneg _))
    refine (mul_le_mul_of_nonneg_left hC' (sqrt_nonneg _)).trans_eq ?_
    rw [mul_pow,← pow_mul]
    unfold K
    ring
  refine ⟨g,C,hgI,fun y ↦ ⟨(inv_pos.mpr (hB y)).le,inv_le_one_of_one_le₀ (hB₁ y)⟩,
    fun _ ↦ sqrt_nonneg _,hCI,hNeg,hPos,?_⟩
  intro x hx y t F
  have hX : 0 < x := ha.trans_le hx.1
  have hXδ : 0 < x+δ := by positivity
  have hXγ : x < γ := by linarith [hx.2]
  have hXδγ : x+δ < γ := by linarith [hx.2]
  have hBounds (z : ℝ) (hz : z ∈ Set.Icc a (b+δ)) (u : ℝ) :
      L/U ≤ V (γ-z) u/V z u ∧ V (γ-z) u/V z u ≤ U/L := by
    have hz₁ : z ∈ Set.Icc l (l+(m:ℝ)) := ⟨(min_le_left _ _).trans hz.1,by linarith [hz.2]⟩
    have hz₂ : γ-z ∈ Set.Icc l (l+(m:ℝ)) :=
      ⟨(min_le_right _ _).trans (by linarith [hz.2]),by linarith [hz.1]⟩
    have h₁ := hΓ z hz₁ u
    have h₂ := hΓ (γ-z) hz₂ u
    exact ⟨div_le_div₀ (hL.le.trans h₂.1) h₂.1 (hL.trans_le h₁.1) h₁.2,
      div_le_div₀ hU.le h₂.2 hL h₁.1⟩
  have hAt (z : ℝ) (hz : z ∈ Set.Icc a (b+δ)) (u : ℝ) :
      exp (2*log r*z)*(L/U)^d*B u^((d:ℝ)*(γ-2*z)) ≤ ‖F ((z:ℂ)+(u:ℂ)*Complex.I)‖^2 ∧
        ‖F ((z:ℂ)+(u:ℂ)*Complex.I)‖^2 ≤ exp (2*log r*z)*(U/L)^d*B u^((d:ℝ)*(γ-2*z)) := by
    have h := hBounds z hz u
    rw [norm_sq_homogeneousMellin_eq d γ r l z u hl (ha.trans_le hz.1)]
    change _ ≤ exp (2*log r*z)*(V (γ-z) u/V z u)^d*B u^((d:ℝ)*(γ-2*z)) ∧ _
    have hr : 0 ≤ V (γ-z) u/V z u := (div_nonneg hL.le hU.le).trans h.1
    have hP : 0 ≤ B u^((d:ℝ)*(γ-2*z)) := (rpow_pos_of_pos (hB u) _).le
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hL.le hU.le) h.1 _) (exp_pos _).le) hP,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr h.2 _) (exp_pos _).le) hP⟩
  have hA := (hAt x ⟨hx.1,by linarith [hx.2]⟩ y).1
  have hA' := (hAt (x+δ) ⟨by linarith [hx.1],by linarith [hx.2]⟩ (y+t)).2
  let p := (d:ℝ)*(γ-2*(x+δ))
  have hp : |p| ≤ M := by
    unfold p M
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    gcongr
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hXδ]
  have hP : B (y+t)^p ≤ (2*B t)^M*B y^p := by
    have h := shifted_quadratic_comparable l y t hl
    have hT : 1 ≤ 2*B t := by linarith [hB₁ t]
    by_cases hp₀ : 0 ≤ p
    · calc
        _ ≤ (2*B t*B y)^p := rpow_le_rpow (hB _).le h.1 hp₀
        _ = (2*B t)^p*B y^p := mul_rpow (by positivity) (hB _).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hT ((le_abs_self _).trans hp)) (by positivity)
    · have hneg : 0 ≤ -p := by linarith
      have hq : B y^(-p) ≤ (2*B t)^(-p)*B (y+t)^(-p) := by
        rw [← mul_rpow (by positivity) (hB _).le]
        exact rpow_le_rpow (hB _).le h.2 hneg
      have hq' : B (y+t)^p ≤ (2*B t)^(-p)*B y^p := by
        have hInv (u : ℝ) : B u^p = (B u^(-p))⁻¹ := by rw [rpow_neg (hB _).le,inv_inv]
        rw [hInv (y+t),hInv y,← div_eq_mul_inv]
        apply (le_div_iff₀ (show 0 < B y^(-p) by positivity)).mpr
        calc
          _ ≤ (B (y+t)^(-p))⁻¹*((2*B t)^(-p)*B (y+t)^(-p)) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
          _ = _ := by field_simp [(rpow_pos_of_pos (hB (y+t)) (-p)).ne']
      exact hq'.trans (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_exponent_le hT ((neg_le_abs _).trans hp)) (by positivity))
  have he : ((x:ℂ)+(y:ℂ)*Complex.I)+((δ:ℂ)+(t:ℂ)*Complex.I) =
      ((x+δ:ℝ):ℂ)+((y+t:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he]
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  simp only [← pow_two]
  rw [norm_div,div_pow,mul_pow,sq_sqrt (show 0 ≤ D t by unfold D; positivity)]
  have hLow : 0 < exp (2*log r*x)*(L/U)^d*B y^((d:ℝ)*(γ-2*x)) := by positivity
  refine (div_le_div₀ (by positivity) hA' hLow hA).trans ?_
  have hPower : B y^((d:ℝ)*(γ-2*x)) = B y^p*B y^(2*(d:ℝ)*δ) := by
    rw [← rpow_add (hB _)]
    congr 1
    unfold p
    ring
  have hS : exp (2*log r*(x+δ)) = exp (2*log r*x)*exp (2*log r*δ) := by rw [mul_add,exp_add]
  rw [hPower,hS]
  have hDen : B y^(- (2*(d:ℝ)*δ)) ≤ (g y)^2 := by
    have h := rpow_le_rpow_of_exponent_le (hB₁ y) (show -(2*(d:ℝ)*δ) ≤ -2 by linarith)
    simpa only [rpow_neg (hB y).le,rpow_ofNat, g,inv_pow] using h
  calc
    _ ≤ exp (2*log r*x)*exp (2*log r*δ)*(U/L)^d*((2*B t)^M*B y^p)/
        (exp (2*log r*x)*(L/U)^d*(B y^p*B y^(2*(d:ℝ)*δ))) := by gcongr
    _ = D t*B y^(-(2*(d:ℝ)*δ)) := by
      unfold D
      rw [div_pow (U/L) (L/U),rpow_neg (hB y).le]
      field_simp [exp_ne_zero, pow_ne_zero d (div_ne_zero hL.ne' hU.ne'), (rpow_pos_of_pos (hB y) p).ne',
        (rpow_pos_of_pos (hB y) (2*(d:ℝ)*δ)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hDen (by unfold D; positivity)

/-- Both positive real lines may be moved together at fixed offset
through the Gamma strip. This is the exact determinant identity for
one fixed vector of imaginary offsets. -/
theorem integral_homogeneousMellinDetIntegrand_parallel_shift (d m : ℕ) {a b δ γ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hγ : b+δ < γ) (hd : 1 ≤ (d:ℝ)*δ)
    (r : ℝ) (s : Fin (m+1) → ℂ) (hs : ∀ j, (s j).re = δ) :
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    (∫ y : Fin (m+1) → ℝ, parallelMellinDetIntegrand F s (finiteVerticalPoint (fun _ ↦ b) y)) =
      ∫ y : Fin (m+1) → ℝ, parallelMellinDetIntegrand F s (finiteVerticalPoint (fun _ ↦ a) y) := by
  intro F
  obtain ⟨g,C,hg,hg₀,hC,_,hLo,hHi,hRatio⟩ := exists_homogeneousMellin_parallel_ratio_envelope d ha hab hδ hγ hd r
  let J (x : ℝ) := ∫ y : Fin (m+1) → ℝ, parallelMellinDetIntegrand F s (finiteVerticalPoint (fun _ ↦ x) y)
  have hStep (x z : ℝ) (hx : a ≤ x) (hz : z ≤ b) (hxz : x ≤ z) (hgap : z-x < δ) : J z = J x := by
    refine integral_parallelMellinDetIntegrand_shift hxz hgap F s hs ?_ (C := fun j ↦ C (s j).im)
      (fun j ↦ hC _) hg (fun y ↦ (hg₀ y).1) hLo hHi ?_
    · intro v hv
      exact homogeneousMellin_holomorphic_ne_zero_on_positive_strip γ r
        (ha.trans_le (hx.trans hv.1)) (hv.2.trans_lt (by linarith))
    · intro j u hu y
      have hs' : s j = (δ:ℂ)+((s j).im:ℂ)*Complex.I := by
        apply Complex.ext <;> simp [hs,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      rw [hs']
      simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] using
        hRatio u ⟨hx.trans hu.1,hu.2.trans hz⟩ y (s j).im
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/δ)
  have hN₀ : 0 < (N:ℝ) := (div_nonneg (sub_nonneg.mpr hab) hδ.le).trans_lt hN
  let p := (b-a)/(N:ℝ)
  let x (k : ℕ) := a+(k:ℝ)*p
  have hp₀ : 0 ≤ p := div_nonneg (sub_nonneg.mpr hab) hN₀.le
  have hpδ : p < δ := by
    apply (div_lt_iff₀ hN₀).mpr
    simpa only [mul_comm δ] using (div_lt_iff₀ hδ).mp hN
  have hA : x 0 = a := by simp [x]
  have hB : x N = b := by unfold x p; field_simp [hN₀.ne']; ring
  have hNext (k : ℕ) : x (k+1) = x k+p := by unfold x; push_cast; ring
  have hInc (k j : ℕ) (hkj : k ≤ j) : x k ≤ x j := by
    unfold x
    gcongr
  have hJ (j : ℕ) (hj : j ≤ N) : J (x j) = J a := by
    induction j with
    | zero => rw [hA]
    | succ j ih =>
      refine (hStep (x j) (x (j+1)) ?_ ?_ (hInc j (j+1) (Nat.le_succ j)) ?_).trans
        (ih ((Nat.le_succ j).trans hj))
      · rw [← hA]
        exact hInc 0 j (Nat.zero_le j)
      · rw [← hB]
        exact hInc (j+1) N hj
      · rw [hNext,add_sub_cancel_left]
        exact hpδ
  simpa only [hB,J] using hJ N le_rfl

end HalfSpaceKPZ.Polymer
