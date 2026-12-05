module

public import HalfSpaceKPZ.Polymer.ACQSquareSaddle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-! # Global Gamma ratio bounds on the vertical saddle lines -/

public section

open Filter Finset Real Set
open scoped Topology ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private theorem hasDerivAt_log_ratio (y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun v : ℝ ↦ log (1+y^2/v^2)) (-2*y^2/(x*(x^2+y^2))) x := by
  have hp : 0 < 1+y^2/x^2 := add_pos_of_pos_of_nonneg one_pos (by positivity)
  have hs : HasDerivAt (fun v : ℝ ↦ v^2) (2*x) x := by
    simpa using (hasDerivAt_id x).fun_pow 2
  have hD : HasDerivAt (fun v : ℝ ↦ 1+y^2/v^2) (-(y^2*(2*x))/(x^2)^2) x := by
    simpa only [zero_mul,zero_sub] using
      (((hasDerivAt_const x (y^2)).fun_div hs (pow_ne_zero _ hx.ne')).const_add 1)
  have h : HasDerivAt (fun v : ℝ ↦ log (1+y^2/v^2)) ((-(y^2*(2*x))/(x^2)^2)/(1+y^2/x^2)) x := hD.log hp.ne'
  convert h using 1
  field_simp [hx.ne',show x^2+y^2 ≠ 0 by positivity,hp.ne']

private theorem convexOn_log_ratio (y : ℝ) : ConvexOn ℝ (Ioi (0:ℝ)) (fun v ↦ log (1+y^2/v^2)) := by
  have hD : DifferentiableOn ℝ (fun v : ℝ ↦ log (1+y^2/v^2)) (Ioi 0) :=
    fun _ hx ↦ (hasDerivAt_log_ratio y hx).differentiableAt.differentiableWithinAt
  have hM : MonotoneOn (deriv (fun v : ℝ ↦ log (1+y^2/v^2))) (interior (Ioi 0)) := by
    rw [isOpen_Ioi.interior_eq]
    intro x hx z hz hxz
    simp only [(hasDerivAt_log_ratio y hx).deriv,(hasDerivAt_log_ratio y hz).deriv,neg_mul,neg_div]
    apply neg_le_neg
    have hx₀ : 0 < x := hx
    have hz₀ : 0 < z := hz
    have hle : x*(x^2+y^2) ≤ z*(z^2+y^2) := by gcongr
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
  exact hM.convexOn_of_deriv (convex_Ioi _) hD.continuousOn (hD.mono interior_subset)

private theorem log_ratio_halfstep_bound (y : ℝ) {x : ℝ} (hx : 0 < x) :
    2*(log (1+y^2/(x+1/2)^2)-log (1+y^2/x^2)) ≤
      log (1+y^2/(x+1/2+1)^2)-log (1+y^2/(x+1/2)^2) := by
  have h := (convexOn_log_ratio y).slope_mono_adjacent hx (show x+1/2+1 ∈ Ioi (0:ℝ) by simpa using
    (show 0 < x+1/2+1 by linarith)) (show x < x+1/2 by linarith) (show x+1/2 < x+1/2+1 by linarith)
  rw [show x+1/2-x = 1/2 by ring,show x+1/2+1-(x+1/2) = 1 by ring,div_one] at h
  linarith

private theorem gammaSeq_ratio_normalized {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    {n : ℕ} (hn : 0 < n) :
    Complex.GammaSeq z n / Complex.GammaSeq (z+1/2) n *
      (Complex.GammaSeq (w+1/2) n / Complex.GammaSeq w n) =
        ∏ k ∈ range (n+1), ((z+1/2+k)*(w+k))/((z+k)*(w+1/2+k)) := by
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' (k : ℕ) : 0 < (z+(k:ℂ)).re := by simp only [Complex.add_re,Complex.natCast_re]; positivity
  have hw' (k : ℕ) : 0 < (w+(k:ℂ)).re := by simp only [Complex.add_re,Complex.natCast_re]; positivity
  have hzp (k : ℕ) : 0 < (z+1/2+(k:ℂ)).re := by
    simp only [Complex.add_re,Complex.natCast_re,Complex.div_ofNat_re,Complex.one_re]
    positivity
  have hwp (k : ℕ) : 0 < (w+1/2+(k:ℂ)).re := by
    simp only [Complex.add_re,Complex.natCast_re,Complex.div_ofNat_re,Complex.one_re]
    positivity
  have hP (a : ℂ) (h : ∀ k : ℕ, 0 < (a+(k:ℂ)).re) : (∏ k ∈ range (n+1), (a+(k:ℂ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _ hk
    exact (h k).ne' (by rw [hk,Complex.zero_re])
  have hPow : (n:ℂ)^z*(n:ℂ)^(w+1/2) = (n:ℂ)^(z+1/2)*(n:ℂ)^w := by
    rw [← Complex.cpow_add _ _ hne,← Complex.cpow_add _ _ hne]
    congr 1
    ring
  rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib]
  unfold Complex.GammaSeq
  have hfact : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  let A := (n:ℂ)^z
  let B := (n:ℂ)^w
  let C := (n:ℂ)^(z+1/2)
  let D := (n:ℂ)^(w+1/2)
  let P := ∏ k ∈ range (n+1), (z+(k:ℂ))
  let Q := ∏ k ∈ range (n+1), (w+(k:ℂ))
  let R := ∏ k ∈ range (n+1), (z+1/2+(k:ℂ))
  let S := ∏ k ∈ range (n+1), (w+1/2+(k:ℂ))
  have hN (a : ℂ) : (n:ℂ)^a ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
  have hB : B ≠ 0 := hN w
  have hC : C ≠ 0 := hN _
  have hP₀ : P ≠ 0 := hP z hz'
  have hQ₀ : Q ≠ 0 := hP w hw'
  have hR₀ : R ≠ 0 := hP _ hzp
  have hS₀ : S ≠ 0 := hP _ hwp
  change (A*n.factorial/P)/(C*n.factorial/R)*((D*n.factorial/S)/(B*n.factorial/Q)) = R*Q/(P*S)
  calc
    _ = (A*D*(R*Q))/(C*B*(P*S)) := by field_simp [hfact,hB,hC,hP₀,hQ₀,hR₀,hS₀]
    _ = _ := by
      rw [show A*D = C*B from hPow]
      exact mul_div_mul_left _ _ (mul_ne_zero hC hB)

private theorem norm_vertical_gamma_ratio_factor_pow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖(((x+1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)*(x:ℂ)/
        (((x:ℂ)+(y:ℂ)*Complex.I)*((x+1/2:ℝ):ℂ))‖^4 =
      exp (2*(log (1+y^2/(x+1/2)^2)-log (1+y^2/x^2))) := by
  have hv : 0 < x+1/2 := by positivity
  have hL : 0 < 1+y^2/x^2 := by positivity
  have hU : 0 < 1+y^2/(x+1/2)^2 := by positivity
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Complex.sq_norm,Complex.normSq_div,Complex.normSq_mul,
    Complex.normSq_mul,Complex.normSq_add_mul_I,Complex.normSq_add_mul_I,Complex.normSq_ofReal,Complex.normSq_ofReal]
  rw [two_mul,exp_add,exp_sub,exp_log hU,exp_log hL,← pow_two]
  field_simp [hx.ne',hv.ne',show x^2+y^2 ≠ 0 by positivity]

/-- The Gamma quotient on a vertical line, normalized by its value at the
real point of that line. -/
@[expose] noncomputable def acqVerticalGammaRatio (u y : ℝ) : ℂ :=
  Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I) / Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I+1/2) *
    (Complex.Gamma ((u:ℂ)+1/2) / Complex.Gamma u)

/-- A global vertical-line bound for the normalized half-step Gamma ratio.
Convexity gives a telescoping majorant for its finite Euler products. -/
theorem norm_acqVerticalGammaRatio_pow_four_le {u : ℝ} (hu : 0 < u) (y : ℝ) :
    ‖acqVerticalGammaRatio u y‖^4 ≤ (1+y^2/(u+1/2)^2)⁻¹ := by
  let z := (u:ℂ)+(y:ℂ)*Complex.I
  let w := (u:ℂ)
  have hz : 0 < z.re := by simpa [z,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im] using hu
  have hw : 0 < w.re := hu
  have hza : 0 < (z+1/2).re := by simp only [Complex.add_re,Complex.div_ofNat_re,Complex.one_re]; positivity
  let p (n : ℕ) := Complex.GammaSeq z n/Complex.GammaSeq (z+1/2) n *
      (Complex.GammaSeq (w+1/2) n/Complex.GammaSeq w n)
  have hp : Tendsto p atTop (𝓝 (acqVerticalGammaRatio u y)) := by
    unfold p acqVerticalGammaRatio
    exact ((Complex.GammaSeq_tendsto_Gamma z).div (Complex.GammaSeq_tendsto_Gamma (z+1/2))
      (Complex.Gamma_ne_zero_of_re_pos hza)).mul
        ((Complex.GammaSeq_tendsto_Gamma (w+1/2)).div (Complex.GammaSeq_tendsto_Gamma w)
          (Complex.Gamma_ne_zero_of_re_pos hw))
  let f (x : ℝ) := log (1+y^2/x^2)
  have hf : Tendsto (fun n : ℕ ↦ f (u+1/2+(n+1))) atTop (𝓝 0) := by
    have hl : Tendsto (fun n : ℕ ↦ u+1/2+(n+1)) atTop atTop := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (tendsto_atTop_add_const_left atTop (u+1/2)
          (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))))
    have hD : Tendsto (fun n : ℕ ↦ y^2/(u+1/2+(n+1))^2) atTop (𝓝 0) := by
      simpa only [pow_two] using (hl.atTop_mul_atTop₀ hl).const_div_atTop (y*y)
    have he : Tendsto (fun n : ℕ ↦ 1+y^2/(u+1/2+(n+1))^2) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hD
    have h := (continuousAt_log one_ne_zero).tendsto.comp he
    rw [log_one] at h
    exact h
  have hExp : Tendsto (fun n : ℕ ↦ exp (f (u+1/2+(n+1))-f (u+1/2))) atTop
      (𝓝 ((1+y^2/(u+1/2)^2)⁻¹)) := by
    have he := Real.continuous_exp.continuousAt.tendsto.comp (hf.sub_const (f (u+1/2)))
    rw [zero_sub,exp_neg,show f (u+1/2) = log (1+y^2/(u+1/2)^2) from rfl,
      exp_log (by positivity : 0 < 1+y^2/(u+1/2)^2)] at he
    exact he
  refine le_of_tendsto_of_tendsto (hp.norm.pow 4) hExp ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [show p n = _ from gammaSeq_ratio_normalized hz hw hn,norm_prod,← Finset.prod_pow]
  calc
    _ ≤ ∏ k ∈ range (n+1), exp (f (u+1/2+k+1)-f (u+1/2+k)) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro k _
      let x : ℝ := u+k
      have hx : 0 < x := by unfold x; positivity
      have hZ : z+(k:ℂ) = (x:ℂ)+(y:ℂ)*Complex.I := by unfold z x; push_cast; ring
      have hZa : z+1/2+(k:ℂ) = ((x+1/2:ℝ):ℂ)+(y:ℂ)*Complex.I := by unfold z x; push_cast; ring
      have hW : w+(k:ℂ) = (x:ℂ) := by unfold w x; push_cast; ring
      have hWa : w+1/2+(k:ℂ) = ((x+1/2:ℝ):ℂ) := by unfold w x; push_cast; ring
      rw [hZ,hZa,hW,hWa,norm_vertical_gamma_ratio_factor_pow hx]
      apply exp_le_exp.mpr
      rw [show u+1/2+(k:ℝ) = x+1/2 by unfold x; ring]
      exact log_ratio_halfstep_bound y hx
    _ = _ := by
      rw [← exp_sum]
      congr 1
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_assoc,add_zero] using
        Finset.sum_range_sub (fun k : ℕ ↦ f (u+1/2+k)) (n+1)

/-- The same estimate gives a squared inverse-quadratic majorant after
raising the ratio to the side length of the lattice square. -/
theorem norm_acqVerticalGammaRatio_pow_le {u : ℝ} (hu : 0 < u) (y : ℝ) {m k : ℕ}
    (hk : 8*k ≤ m) :
    ‖acqVerticalGammaRatio u y‖^m ≤ ((1+(k:ℝ)*y^2/(u+1/2)^2)⁻¹)^2 := by
  let q := ‖acqVerticalGammaRatio u y‖
  let a := y^2/(u+1/2)^2
  have hq₀ : 0 ≤ q := norm_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have hBound : q^4 ≤ (1+a)⁻¹ := norm_acqVerticalGammaRatio_pow_four_le hu y
  have hq : q ≤ 1 := by
    by_contra! hq
    have hOne : (1+a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (not_lt_of_ge (hBound.trans hOne)) (one_lt_pow₀ hq (by decide))
  have hBern : 1+(k:ℝ)*a ≤ (1+a)^k := one_add_mul_le_pow (by linarith) k
  calc
    _ ≤ q^(8*k) := pow_le_pow_of_le_one hq₀ hq hk
    _ = ((q^4)^k)^2 := by rw [← pow_mul,← pow_mul]; congr 1; omega
    _ ≤ (((1+a)⁻¹)^k)^2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hBound _) _
    _ = (((1+a)^k)⁻¹)^2 := by rw [inv_pow]
    _ ≤ ((1+(k:ℝ)*a)⁻¹)^2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hBern) _
    _ = _ := by unfold a; rw [mul_div_assoc]

/-- The square kernel's Gamma ratio with its logarithmic normalization. -/
@[expose] noncomputable def acqSquareGammaRatio (r : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-2*z*(log r:ℂ)) *
    (Complex.Gamma ((r:ℂ)+1/2+z)/Complex.Gamma ((r:ℂ)+1/2-z))

/-- On the left saddle line the quotient normalized at the real point is
the half-step Gamma ratio with unbounded imaginary coordinate. -/
theorem norm_acqSquareGammaRatio_left_eq {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ‖acqSquareGammaRatio r (-1/4+(y:ℂ)*Complex.I)‖ =
      ‖acqSquareGammaRatio r (-1/4)‖*‖acqVerticalGammaRatio (r+1/4) y‖ := by
  let u := r+1/4
  have hu : 0 < u := by unfold u; positivity
  have huv : 0 < u+1/2 := by positivity
  have hpos : ‖Complex.Gamma (u:ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hu)
  have hposa : ‖Complex.Gamma ((u:ℂ)+1/2)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simpa only [Complex.add_re,Complex.ofReal_re,Complex.div_ofNat_re,Complex.one_re] using huv))
  have ht (v : ℝ) : ‖acqSquareGammaRatio r (-1/4+(v:ℂ)*Complex.I)‖ =
      exp (log r/2)*(‖Complex.Gamma ((u:ℂ)+(v:ℂ)*Complex.I)‖ /
      ‖Complex.Gamma ((u:ℂ)+(v:ℂ)*Complex.I+1/2)‖) := by
    have h₁ : (r:ℂ)+1/2+(-1/4+(v:ℂ)*Complex.I) = (u:ℂ)+(v:ℂ)*Complex.I := by
      unfold u
      push_cast
      ring
    have h₂ : (r:ℂ)+1/2-(-1/4+(v:ℂ)*Complex.I) = conj ((u:ℂ)+(v:ℂ)*Complex.I+1/2) := by
      unfold u
      simp only [map_add,map_mul,Complex.conj_ofReal,map_div₀,map_one,map_ofNat,Complex.conj_I]
      push_cast
      ring
    rw [acqSquareGammaRatio,norm_mul,norm_div,h₁,h₂,Complex.Gamma_conj,Complex.norm_conj,Complex.norm_exp]
    congr 2
    norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_ofNat_re,
      Complex.div_ofNat_im,Complex.I_re,Complex.I_im]
    ring
  have hzero := ht 0
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at hzero
  rw [ht y,hzero,acqVerticalGammaRatio,norm_mul,norm_div,norm_div]
  let E := exp (log r/2)
  let A := ‖Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I)‖ / ‖Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I+1/2)‖
  let P := ‖Complex.Gamma (u:ℂ)‖
  let Q := ‖Complex.Gamma ((u:ℂ)+1/2)‖
  have hInv : P/Q*(Q/P) = 1 := by
    have hP : P ≠ 0 := hpos
    have hQ : Q ≠ 0 := hposa
    field_simp [hP,hQ]
  change E*A = E*(P/Q)*(A*(Q/P))
  rw [show E*(P/Q)*(A*(Q/P)) = E*A*(P/Q*(Q/P)) by ring,hInv,mul_one]

end HalfSpaceKPZ.Polymer
