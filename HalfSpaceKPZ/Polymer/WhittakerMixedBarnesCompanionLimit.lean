module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesProductBounds
public import HalfSpaceKPZ.Polymer.WhittakerRectangularBarnesLimit
import HalfSpaceKPZ.Polymer.WhittakerBaxterApproximation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The large-shape limit of the companion mixed Barnes integral -/

public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private noncomputable def barnesEulerFactor (s : ℂ) (N : ℕ) : ℂ :=
  Complex.exp (-(log (N:ℝ):ℂ)*s)*Complex.Gamma ((N:ℂ)+1+s)/Complex.Gamma ((N:ℂ)+1)

private theorem barnesEulerFactor_products_tendsto_one {p q : ℕ} (s : Fin p → ℂ) (r : Fin q → ℂ) :
    Tendsto (fun N ↦ (∏ i, barnesEulerFactor (s i) N)/(∏ j, barnesEulerFactor (r j) N))
      atTop (𝓝 1) := by
  have hs : Tendsto (fun N ↦ ∏ i, barnesEulerFactor (s i) N) atTop (𝓝 1) := by
    simpa only [prod_const_one,barnesEulerFactor] using tendsto_finsetProd (univ : Finset (Fin p)) (fun i _ ↦
      tendsto_whittakerGammaRatio (s i))
  have hr : Tendsto (fun N ↦ ∏ j, barnesEulerFactor (r j) N) atTop (𝓝 1) := by
    simpa only [prod_const_one,barnesEulerFactor] using tendsto_finsetProd (univ : Finset (Fin q)) (fun j _ ↦
      tendsto_whittakerGammaRatio (r j))
  have h := hs.div hr (by norm_num : (1:ℂ) ≠ 0)
  rw [div_one] at h
  refine h.congr fun N ↦ ?_
  exact Pi.div_apply _ _ N

private noncomputable def barnesEulerScale (n : ℕ) (s : ℂ) (N : ℕ) : ℂ :=
  Complex.Gamma ((N:ℂ)+1)^n * Complex.exp ((log (N:ℝ):ℂ)*s)

private theorem barnesEulerScale_ne_zero (n : ℕ) (s : ℂ) (N : ℕ) :
    barnesEulerScale n s N ≠ 0 := by
  have hN : Complex.Gamma ((N:ℂ)+1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re,Complex.natCast_re,Complex.one_re]
    positivity)
  exact mul_ne_zero (pow_ne_zero _ hN) (Complex.exp_ne_zero _)

private theorem gamma_prod_eq_euler (N : ℕ) {p : ℕ} (s : Fin p → ℂ) :
    (∏ i, Complex.Gamma ((N:ℂ)+1+s i)) =
      barnesEulerScale p (∑ i, s i) N * (∏ i, barnesEulerFactor (s i) N) := by
  have hN : Complex.Gamma ((N:ℂ)+1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re,Complex.natCast_re,Complex.one_re]
    positivity)
  unfold barnesEulerScale barnesEulerFactor
  rw [prod_div_distrib,prod_mul_distrib,← Complex.exp_sum,← mul_sum,prod_const,card_univ,Fintype.card_fin]
  rw [neg_mul,Complex.exp_neg]
  field_simp [hN,Complex.exp_ne_zero]

private theorem gamma_prod_div_euler (N : ℕ) {q n : ℕ} (s : Fin (n+q) → ℂ) (r : Fin q → ℂ) :
    ((∏ i, Complex.Gamma ((N:ℂ)+1+s i))/(∏ j, Complex.Gamma ((N:ℂ)+1+r j)))/
      barnesEulerScale n ((∑ i, s i)-(∑ j, r j)) N =
        (∏ i, barnesEulerFactor (s i) N)/(∏ j, barnesEulerFactor (r j) N) := by
  rw [gamma_prod_eq_euler N s,gamma_prod_eq_euler N r]
  have hS : barnesEulerScale (n+q) (∑ i, s i) N =
      barnesEulerScale q (∑ j, r j) N*barnesEulerScale n ((∑ i, s i)-(∑ j, r j)) N := by
    unfold barnesEulerScale
    rw [pow_add,mul_sub,Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]
  rw [hS]
  simp only [div_eq_mul_inv,mul_inv]
  have hQ := barnesEulerScale_ne_zero q (∑ j, r j) N
  have hE := barnesEulerScale_ne_zero n ((∑ i, s i)-(∑ j, r j)) N
  field_simp [hQ,hE]

private theorem tendsto_gamma_ratio_normalized {n : ℕ} (s : Fin (n+1) → ℂ) (r : ℂ) :
    Tendsto (fun N : ℕ ↦ ((∏ i, Complex.Gamma ((N:ℂ)+1+s i))/Complex.Gamma ((N:ℂ)+1+r))/
      barnesEulerScale n ((∑ i, s i)-r) N) atTop (𝓝 1) := by
  let b : Fin 1 → ℂ := fun _ ↦ r
  refine (barnesEulerFactor_products_tendsto_one s b).congr fun N ↦ ?_
  simpa only [b,Fin.prod_univ_one,Fin.sum_univ_one] using (gamma_prod_div_euler N s b).symm

/-- The complex normalization for sending the final companion shape to
the right through its integer translates. -/
noncomputable def mixedBarnesCompanionScale {n : ℕ} (a : Fin (n+3) → ℂ) (N : ℕ) : ℂ :=
  barnesEulerScale n ((n:ℂ)*(a (Fin.last (n+2))-1)-(∑ i : Fin (n+2), a i.castSucc)) N

theorem mixedBarnesCompanionScale_ne_zero {n : ℕ} (a : Fin (n+3) → ℂ) (N : ℕ) :
    mixedBarnesCompanionScale a N ≠ 0 := barnesEulerScale_ne_zero _ _ _

private theorem companion_split_last {n : ℕ} (a : Fin (n+3) → ℂ) (β z : Fin (n+1) → ℂ) (N : ℕ) :
    mixedBarnesCompanionProduct (Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+N)) β z =
      mixedBarnesProduct (fun i : Fin (n+2) ↦ a i.castSucc) β z *
        ((∏ j, Complex.Gamma ((N:ℂ)+a (Fin.last (n+2))-z j)) /
          Complex.Gamma ((N:ℂ)+a (Fin.last (n+2))+(∑ j : Fin (n+2), a j.castSucc)-(∑ j, z j))) := by
  let u := Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+N)
  have hU (x : ℂ) : mixedBarnesCoordinateFactor u β x =
      mixedBarnesCoordinateFactor (fun i : Fin (n+2) ↦ a i.castSucc) β x *
      Complex.Gamma ((N:ℂ)+a (Fin.last (n+2))-x) := by
    unfold mixedBarnesCoordinateFactor
    rw [Fin.prod_univ_castSucc (fun j ↦ Complex.Gamma (u j-x))]
    simp only [u,Function.update_of_ne (Fin.castSucc_ne_last _),Function.update_self,
      add_comm (a (Fin.last (n+2))) (N:ℂ)]
    ring
  have hS : (∑ j, u j)-(∑ j, z j) =
      (N:ℂ)+a (Fin.last (n+2))+(∑ j : Fin (n+2), a j.castSucc)-(∑ j, z j) := by
    rw [Fin.sum_univ_castSucc u]
    simp only [u,Function.update_of_ne (Fin.castSucc_ne_last _),Function.update_self]
    ring
  change mixedBarnesCompanionProduct u β z = _
  simp only [mixedBarnesCompanionProduct,mixedBarnesProduct,hU,hS,prod_mul_distrib,div_eq_mul_inv]
  ring

private theorem tendsto_companion_kernel_ratio {n : ℕ} (a : Fin (n+3) → ℂ) (z : Fin (n+1) → ℂ) :
    Tendsto (fun N : ℕ ↦ ((∏ j, Complex.Gamma ((N:ℂ)+a (Fin.last (n+2))-z j)) /
          Complex.Gamma ((N:ℂ)+a (Fin.last (n+2))+(∑ j : Fin (n+2), a j.castSucc)-(∑ j, z j)))/
      mixedBarnesCompanionScale a N) atTop (𝓝 1) := by
  let A := a (Fin.last (n+2))
  let B := ∑ j : Fin (n+2), a j.castSucc
  let s (j : Fin (n+1)) := A-1-z j
  let r := A-1+B-(∑ j, z j)
  have hs : (∑ j, s j)-r = (n:ℂ)*(A-1)-B := by
    simp only [s,r,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have hs' (N : ℕ) (j : Fin (n+1)) : (N:ℂ)+1+s j = (N:ℂ)+A-z j := by unfold s; ring
  have hr' (N : ℕ) : (N:ℂ)+1+r = (N:ℂ)+A+B-(∑ j, z j) := by unfold r; ring
  have h := tendsto_gamma_ratio_normalized s r
  simp_rw [hs,hs',hr'] at h
  exact h


private theorem companionScale_re_norm {n : ℕ} (a : Fin (n+3) → ℂ) (N : ℕ) :
    ‖mixedBarnesCompanionScale (fun i ↦ ((a i).re:ℂ)) N‖ = ‖mixedBarnesCompanionScale a N‖ := by
  have hRe (f : Fin (n+2) → ℂ) : (∑ i, f i).re = ∑ i, (f i).re := by
    simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM f univ
  simp only [mixedBarnesCompanionScale,barnesEulerScale,norm_mul,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_im,Complex.natCast_im,Complex.ofReal_re,Complex.natCast_re,
    Complex.sub_re,Complex.one_re,hRe,zero_mul,sub_zero]

private theorem companion_kernel_ratio_norm_bound {n : ℕ} (a : Fin (n+3) → ℂ) {δ : ℝ}
    (ha : ∀ i, δ < (a i).re) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ y : Fin (n+1) → ℝ,
      let z := finiteVerticalPoint (fun _ ↦ δ) y
      ‖((∏ j, Complex.Gamma ((N:ℂ)+a (Fin.last (n+2))-z j)) /
          Complex.Gamma ((N:ℂ)+a (Fin.last (n+2))+(∑ j : Fin (n+2), a j.castSucc)-(∑ j, z j))) /
          mixedBarnesCompanionScale a N‖ ≤
        C*(1+∑ j, |y j|)^k*exp (π/2*(∑ j, |y j|)) := by
  let m := n+1
  let A := a (Fin.last (n+2))
  let B := ∑ j : Fin (n+2), a j.castSucc
  let U := A+B-((m:ℝ)*δ:ℝ)
  let c := A.re-δ
  let d := U.re
  have hc : 0 < c := sub_pos.mpr (ha _)
  have hd : 0 < d := by
    have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (n+3)))) univ_nonempty (fun j _ ↦ ha j)
    have hRe : (∑ j, a j).re = ∑ j, (a j).re := by
      simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM a univ
    have hd' : d = (∑ j, (a j).re)-(m:ℝ)*δ := by
      rw [← hRe,Fin.sum_univ_castSucc a]
      simp only [d,U,B,A,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
      ring
    rw [hd']
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    simp only [m]
    push_cast at h ⊢
    linarith
  let R (N : ℕ) :=
    (Complex.Gamma ((N+c:ℝ):ℂ)^m/Complex.Gamma ((N+d:ℝ):ℂ))/mixedBarnesCompanionScale a N
  have hR : Tendsto (fun N ↦ ‖R N‖) atTop (𝓝 1) := by
    let b (i : Fin (n+3)) := ((a i).re:ℂ)
    let zz (_ : Fin (n+1)) := (δ:ℂ)
    have h := (tendsto_companion_kernel_ratio b zz).norm
    rw [norm_one] at h
    refine h.congr fun N ↦ ?_
    have hB : (∑ j : Fin (n+2), b j.castSucc) = (B.re:ℂ) := by
      have hRe : B.re = ∑ j : Fin (n+2), (a j.castSucc).re := by
        simpa only [B,Complex.reCLM_apply] using map_sum Complex.reCLM (fun j : Fin (n+2) ↦ a j.castSucc) univ
      rw [hRe,Complex.ofReal_sum]
    have hA : (N:ℂ)+b (Fin.last (n+2))-(δ:ℂ) = ((N+c:ℝ):ℂ) := by
      simp only [b,c,A]
      push_cast
      ring
    have hZ : (∑ j, zz j) = ((m:ℝ)*δ:ℝ) := by
      simp only [zz,m,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
    have hD : (N:ℂ)+b (Fin.last (n+2))+(B.re:ℂ)-((m:ℝ)*δ:ℝ) = ((N+d:ℝ):ℂ) := by
      simp only [b,d,U,A,Complex.sub_re,Complex.add_re,Complex.ofReal_re]
      push_cast
      ring
    simp only [zz,hA,hB,prod_const,card_univ,Fintype.card_fin,R,m,norm_div]
    rw [hZ,hD,companionScale_re_norm a N]
  obtain ⟨C,hC,k,hK⟩ := exists_norm_Gamma_inv_complex_shift_bound
    (a := d) (b := d) (M := |U.im|) hd le_rfl (abs_nonneg _)
  let D := ‖Complex.Gamma (d:ℂ)‖
  have hD : 0 < D := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hd))
  refine ⟨2*D*C,by positivity,k,?_⟩
  filter_upwards [hR.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with N hN y
  dsimp only
  let z := finiteVerticalPoint (fun _ : Fin (n+1) ↦ δ) y
  let Y := ∑ j, y j
  let v := U.im-Y
  let W := ∑ j, |y j|
  have hShape (j : Fin (n+1)) : (N:ℂ)+A-z j =
      ((N+c:ℝ):ℂ)+(↑(A.im-y j):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [c,z,finiteVerticalPoint,Complex.mul_re,Complex.mul_im]
    ring
  have hSum : (∑ j, z j) = ((m:ℝ)*δ:ℝ)+(Y:ℂ)*Complex.I := by
    unfold z finiteVerticalPoint
    rw [sum_add_distrib,← sum_mul]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,m,Y]
    push_cast
    ring
  have hTotal : (N:ℂ)+A+B-(∑ j, z j) = ((N+d:ℝ):ℂ)+(v:ℂ)*Complex.I := by
    rw [hSum]
    apply Complex.ext <;> simp [v,d,U,Complex.mul_re,Complex.mul_im]
    ring
  have hArg : (d:ℂ)+(v:ℂ)*Complex.I = U+(↑(-Y):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [v,d,Complex.mul_re,Complex.mul_im]
    ring
  have hn (j : Fin (n+1)) : ‖Complex.Gamma ((N:ℂ)+A-z j)‖ ≤ ‖Complex.Gamma ((N+c:ℝ):ℂ)‖ := by
    rw [hShape]
    exact norm_Gamma_vertical_le (by positivity) _
  have hNum : (∏ j, ‖Complex.Gamma ((N:ℂ)+A-z j)‖) ≤ ‖Complex.Gamma ((N+c:ℝ):ℂ)‖^m := by
    simpa only [prod_const,card_univ,Fintype.card_fin,m] using
      prod_le_prod₀ (s := (univ : Finset (Fin (n+1)))) (f := fun j ↦ ‖Complex.Gamma ((N:ℂ)+A-z j)‖)
        (g := fun _ ↦ ‖Complex.Gamma ((N+c:ℝ):ℂ)‖) (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hn j)
  have hV := norm_Gamma_real_div_vertical_le hd (show d ≤ (N:ℝ)+d by linarith [Nat.cast_nonneg (α := ℝ) N]) v
  have hVy : ‖Complex.Gamma ((N+d:ℝ):ℂ)/Complex.Gamma ((N:ℂ)+A+B-(∑ j, z j))‖ ≤
      D*(C*(1+W)^k*exp (π/2*W)) := by
    rw [hTotal]
    refine hV.trans ?_
    rw [div_eq_mul_inv,norm_mul,hArg]
    apply mul_le_mul_of_nonneg_left _ hD.le
    have hb := hK U ⟨le_rfl,le_rfl⟩ le_rfl (-Y)
    rw [abs_neg,show (π*|Y|)/2 = π/2*|Y| by ring] at hb
    refine hb.trans ?_
    have hy : |Y| ≤ W := Finset.abs_sum_le_sum_abs _ _
    gcongr
  have hDen : ‖Complex.Gamma ((N+d:ℝ):ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.ofReal_re]; positivity))
  change ‖((∏ j, Complex.Gamma ((N:ℂ)+A-z j)) /
    Complex.Gamma ((N:ℂ)+A+B-(∑ j, z j))) / mixedBarnesCompanionScale a N‖ ≤ _
  calc
    _ ≤ ‖R N‖ * ‖Complex.Gamma ((N+d:ℝ):ℂ)/Complex.Gamma ((N:ℂ)+A+B-(∑ j, z j))‖ := by
      simp only [R,norm_prod,norm_div,norm_pow]
      rw [show ‖Complex.Gamma ((N+c:ℝ):ℂ)‖^m / ‖Complex.Gamma ((N+d:ℝ):ℂ)‖ /
          ‖mixedBarnesCompanionScale a N‖ *
          (‖Complex.Gamma ((N+d:ℝ):ℂ)‖ / ‖Complex.Gamma ((N:ℂ)+A+B-(∑ j, z j))‖) =
          ‖Complex.Gamma ((N+c:ℝ):ℂ)‖^m /
          ‖Complex.Gamma ((N:ℂ)+A+B-(∑ j, z j))‖ / ‖mixedBarnesCompanionScale a N‖ by
            simp only [div_eq_mul_inv]; field_simp [hDen]]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hNum (norm_nonneg _)) (norm_nonneg _)
    _ ≤ 2*(D*(C*(1+W)^k*exp (π/2*W))) := mul_le_mul hN.le hVy (norm_nonneg _) (by norm_num)
    _ = _ := by unfold W; ring

/-- After removing the Euler normalization, moving the final companion
shape to infinity yields the mixed Barnes integral of the remaining shapes. -/
theorem tendsto_mixedBarnesCompanionIntegral_shift_last {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ) :
    Tendsto (fun N : ℕ ↦ mixedBarnesCompanionIntegral
      (Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+N)) β δ /
      mixedBarnesCompanionScale a N) atTop
      (𝓝 (mixedBarnesIntegral (fun i : Fin (n+2) ↦ a i.castSucc) β δ)) := by
  let l := Fin.last (n+2)
  let a₀ (i : Fin (n+2)) := a i.castSucc
  let aN (N : ℕ) := Function.update a l (a l+N)
  let z := finiteVerticalPoint (fun _ : Fin (n+1) ↦ δ)
  let F (y : Fin (n+1) → ℝ) := mixedBarnesProduct a₀ β (z y)
  let G (N : ℕ) (y : Fin (n+1) → ℝ) := mixedBarnesCompanionProduct (aN N) β (z y) / mixedBarnesCompanionScale a N
  let W (y : Fin (n+1) → ℝ) := ∑ j, |y j|
  obtain ⟨C,hC,k,hK⟩ := companion_kernel_ratio_norm_bound a ha hδ
  obtain ⟨D,hD,j,hJ⟩ := mixedBarnesProduct_envelope a₀ β hδ (fun i ↦ ha i.castSucc) hβ
  let H (y : Fin (n+1) → ℝ) := (D*C)*(1+W y)^(j+k)*exp (π/2*(-3*W y))
  have hH : Integrable H := BarnesProductEnvelope.integrable_bound _ (by norm_num : (0:ℝ)<3) _ (by positivity)
  have hM : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable (G N) volume := Filter.Eventually.of_forall fun N ↦ by
    have hA (i : Fin (n+3)) : δ < (aN N i).re := by
      by_cases hi : i=l
      · subst i
        simp only [aN,Function.update_self,Complex.add_re,Complex.natCast_re]
        exact (ha l).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · simpa only [aN,Function.update_of_ne hi] using ha i
    exact ((integrable_mixedBarnesCompanionProduct _ β hδ hA hβ).div_const (mixedBarnesCompanionScale a N)).aestronglyMeasurable
  have hBound : ∀ᶠ N in atTop, ∀ᵐ y ∂volume, ‖G N y‖ ≤ H y := by
    filter_upwards [hK] with N hN
    refine ae_of_all _ fun y ↦ ?_
    simp only [G,aN,l,companion_split_last,mul_div_assoc,norm_mul]
    refine (mul_le_mul (hJ y) (hN y) (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only [H,W]
    push_cast
    have he : π/2*(-3*(∑ i, |y i|)) =
        π/2*((↑n-(↑n+2)-2)*(∑ i, |y i|))+π/2*(∑ i, |y i|) := by ring
    rw [pow_add,he,exp_add]
    ring
  have hPt : ∀ᵐ y ∂volume, Tendsto (fun N ↦ G N y) atTop (𝓝 (F y)) := by
    refine ae_of_all _ fun y ↦ ?_
    have h := (tendsto_companion_kernel_ratio a (z y)).const_mul (F y)
    simpa only [G,aN,l,companion_split_last,F,a₀,mul_div_assoc,mul_one] using h
  have h := tendsto_integral_filter_of_dominated_convergence H hM hBound hH hPt
  let E : ℂ := ((2*(π:ℂ))^(n+1))*(((n+1).factorial:ℕ):ℂ)
  have h' := h.mul_const E⁻¹
  refine h'.congr fun N ↦ ?_
  simp only [mixedBarnesCompanionIntegral,G,aN,l,E,div_eq_mul_inv,integral_mul_const]
  ring


/-- The common Gamma product for the mixed and companion Barnes formulas. -/
@[expose] noncomputable def mixedBarnesGammaValue {p m : ℕ} (a : Fin p → ℂ) (β : Fin m → ℂ) : ℂ :=
  (∏ i, ∏ j, Complex.Gamma (a i+β j)*Complex.Gamma (a i-β j)) /
    (∏ q ∈ spectrumPairs p, Complex.Gamma (a q.1+a q.2))

theorem mixedBarnesGammaValue_ne_zero {p m : ℕ} {a : Fin p → ℂ} {β : Fin m → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ) :
    mixedBarnesGammaValue a β ≠ 0 := by
  unfold mixedBarnesGammaValue
  apply div_ne_zero
  · apply prod_ne_zero_iff.mpr
    intro i _
    apply prod_ne_zero_iff.mpr
    intro j _
    apply mul_ne_zero <;> apply Complex.Gamma_ne_zero_of_re_pos
    · simp only [Complex.add_re]; linarith [ha i,(abs_lt.mp (hβ j)).1]
    · simp only [Complex.sub_re]; linarith [ha i,(abs_lt.mp (hβ j)).2]
  · apply prod_ne_zero_iff.mpr
    intro q _
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.add_re]
    linarith [ha q.1,ha q.2]

private theorem prod_spectrumPairs_last {p : ℕ} {M : Type*} [CommMonoid M]
    (F : Fin (p+1) → Fin (p+1) → M) (hF : ∀ x y, F x y = F y x) :
    (∏ q ∈ spectrumPairs (p+1), F q.1 q.2) =
      (∏ q ∈ spectrumPairs p, F q.1.castSucc q.2.castSucc) *
        (∏ j : Fin p, F j.castSucc (Fin.last p)) := by
  let l := Fin.last p
  rw [← prod_filter_mul_prod_filter_not (spectrumPairs (p+1)) (fun q ↦ q.1=l ∨ q.2=l)]
  have hL := prod_incident_spectrumPairs l F hF
  rw [prod_erase_univ_succAbove] at hL
  simp only [l,Fin.succAbove_last] at hL
  rw [hL,mul_comm]
  have hR := prod_other_spectrumPairs_insertNth l (fun x y : Fin (p+1) ↦ F x y)
    (fun j : Fin p ↦ j.castSucc) l
  have hI : l.insertNth l (fun j : Fin p ↦ j.castSucc) = id := by
    funext j
    refine Fin.succAboveCases l ?_ (fun k ↦ ?_) j
    · rw [Fin.insertNth_apply_same,id_eq]
    · rw [Fin.insertNth_apply_succAbove]
      exact (Fin.succAbove_last_apply k).symm
  rw [hI] at hR
  apply congrArg₂ (·*·)
  · exact hR
  · exact prod_congr rfl fun j _ ↦ hF _ _

private theorem mixedBarnesGammaValue_split_last {p m : ℕ} (a : Fin (p+1) → ℂ) (β : Fin m → ℂ) :
    mixedBarnesGammaValue a β = mixedBarnesGammaValue (fun i : Fin p ↦ a i.castSucc) β *
      ((∏ j, Complex.Gamma (a (Fin.last p)+β j)*Complex.Gamma (a (Fin.last p)-β j)) /
        ∏ i : Fin p, Complex.Gamma (a i.castSucc+a (Fin.last p))) := by
  unfold mixedBarnesGammaValue
  rw [Fin.prod_univ_castSucc,prod_spectrumPairs_last (fun i j ↦ Complex.Gamma (a i+a j))
    (fun _ _ ↦ by rw [add_comm]),div_mul_div_comm]

private theorem mixedBarnesGammaValue_increment_last {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ) :
    mixedBarnesGammaValue (Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+1)) β =
      ((∏ j, ((a (Fin.last (n+2)))^2-(β j)^2))/
        (∏ j : Fin (n+2), (a j.castSucc+a (Fin.last (n+2)))))*mixedBarnesGammaValue a β := by
  let A := a (Fin.last (n+2))
  have h₁ (j : Fin (n+1)) : Complex.Gamma (A+1+β j)*Complex.Gamma (A+1-β j) =
      (A^2-(β j)^2)*(Complex.Gamma (A+β j)*Complex.Gamma (A-β j)) := by
    have hP : A+β j ≠ 0 := fun h ↦ by
      have he := congrArg Complex.re h
      simp only [Complex.add_re,Complex.zero_re] at he
      linarith [ha (Fin.last (n+2)),(abs_lt.mp (hβ j)).1]
    have hM : A-β j ≠ 0 := fun h ↦ by
      have he := congrArg Complex.re h
      simp only [Complex.sub_re,Complex.zero_re] at he
      linarith [ha (Fin.last (n+2)),(abs_lt.mp (hβ j)).2]
    rw [show A+1+β j = (A+β j)+1 by ring,show A+1-β j = (A-β j)+1 by ring,
      Complex.Gamma_add_one _ hP,Complex.Gamma_add_one _ hM]
    ring
  have h₂ (i : Fin (n+2)) : Complex.Gamma (a i.castSucc+(A+1)) =
      (a i.castSucc+A)*Complex.Gamma (a i.castSucc+A) := by
    have hN : a i.castSucc+A ≠ 0 := fun h ↦ by
      have he := congrArg Complex.re h
      simp only [Complex.add_re,Complex.zero_re] at he
      linarith [ha (Fin.last (n+2)),ha i.castSucc]
    rw [← add_assoc,Complex.Gamma_add_one _ hN]
  rw [mixedBarnesGammaValue_split_last (Function.update a (Fin.last (n+2)) (A+1)),
    mixedBarnesGammaValue_split_last a]
  simp only [Function.update_of_ne (Fin.castSucc_ne_last _),Function.update_self]
  change mixedBarnesGammaValue (fun i : Fin (n+2) ↦ a i.castSucc) β *
    ((∏ j, Complex.Gamma (A+1+β j)*Complex.Gamma (A+1-β j)) /
      ∏ j : Fin (n+2), Complex.Gamma (a j.castSucc+(A+1))) = _
  simp_rw [h₁,h₂,prod_mul_distrib,div_eq_mul_inv,mul_inv]
  unfold A
  ring

private theorem tendsto_mixedBarnesGammaValue_shift_last {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) :
    Tendsto (fun N : ℕ ↦ mixedBarnesGammaValue
      (Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+N)) β /
      mixedBarnesCompanionScale a N) atTop
      (𝓝 (mixedBarnesGammaValue (fun i : Fin (n+2) ↦ a i.castSucc) β)) := by
  let A := a (Fin.last (n+2))
  let B := ∑ j : Fin (n+2), a j.castSucc
  let s : Fin ((n+1)+(n+1)) → ℂ := Fin.addCases (fun j ↦ A-1+β j) (fun j ↦ A-1-β j)
  let r (i : Fin (n+2)) := a i.castSucc+A-1
  have hs : (∑ j, s j)-(∑ j, r j) = (n:ℂ)*(A-1)-B := by
    rw [Fin.sum_univ_add]
    simp only [s,r,B,Fin.addCases_left,Fin.addCases_right]
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have hG (N : ℕ) : (∏ j, Complex.Gamma ((N:ℂ)+1+s j)) =
      ∏ j, Complex.Gamma (A+N+β j)*Complex.Gamma (A+N-β j) := by
    rw [Fin.prod_univ_add,← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    simp only [s,Fin.addCases_left,Fin.addCases_right]
    congr 1 <;> congr 1 <;> ring
  have hR (N : ℕ) : (∏ j, Complex.Gamma ((N:ℂ)+1+r j)) =
      ∏ j : Fin (n+2), Complex.Gamma (a j.castSucc+(A+N)) := by
    apply prod_congr rfl
    intro j _
    congr 1
    unfold r
    ring
  have hEuler {p : ℕ} (s₀ : Fin p → ℂ) (hp : p=n+(n+2)) (N : ℕ) :
      ((∏ i, Complex.Gamma ((N:ℂ)+1+s₀ i))/(∏ j, Complex.Gamma ((N:ℂ)+1+r j)))/
        barnesEulerScale n ((∑ i, s₀ i)-(∑ j, r j)) N =
          (∏ i, barnesEulerFactor (s₀ i) N)/(∏ j, barnesEulerFactor (r j) N) := by
    subst p
    exact gamma_prod_div_euler N s₀ r
  have h := (barnesEulerFactor_products_tendsto_one s r).const_mul
    (mixedBarnesGammaValue (fun i : Fin (n+2) ↦ a i.castSucc) β)
  rw [mul_one] at h
  refine h.congr fun N ↦ ?_
  rw [← hEuler s (by omega),hs,hG,hR,mixedBarnesGammaValue_split_last (Function.update a _ _)]
  simp only [Function.update_of_ne (Fin.castSucc_ne_last _),Function.update_self,A,
    mixedBarnesCompanionScale,B,mul_div_assoc]

/-- The companion evaluation follows from the mixed formula at the
same spectral width, using the last-shape recurrence and its limit. -/
theorem mixedBarnesCompanionIntegral_eq_gamma_of_mixed {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ)
    (hMix : mixedBarnesIntegral (fun i : Fin (n+2) ↦ a i.castSucc) β δ =
      mixedBarnesGammaValue (fun i : Fin (n+2) ↦ a i.castSucc) β) :
    mixedBarnesCompanionIntegral a β δ = mixedBarnesGammaValue a β := by
  let l := Fin.last (n+2)
  let aN (N : ℕ) := Function.update a l (a l+N)
  let F (N : ℕ) := mixedBarnesCompanionIntegral (aN N) β δ
  let G (N : ℕ) := mixedBarnesGammaValue (aN N) β
  let C := mixedBarnesCompanionIntegral a β δ / mixedBarnesGammaValue a β
  have hZero : aN 0 = a := by simp [aN]
  have hN (N : ℕ) (i : Fin (n+3)) : δ < (aN N i).re := by
    by_cases hi : i=l
    · subst i
      simp only [aN,Function.update_self,Complex.add_re,Complex.natCast_re]
      exact (ha l).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · simpa only [aN,Function.update_of_ne hi] using ha i
  have hStep (N : ℕ) :
      Function.update (aN N) l (aN N l+1) = aN (N+1) := by
    simp only [aN,Function.update_self,Nat.cast_add,Nat.cast_one,add_assoc]
    rw [Function.update_idem]
  have hFG (N : ℕ) : F N = C*G N := by
    induction N with
    | zero =>
      unfold F G C
      rw [hZero,div_mul_cancel₀ _ (mixedBarnesGammaValue_ne_zero hδ ha hβ)]
    | succ N ih =>
      have hF := mixedBarnesCompanionIntegral_increment_last_of_strip (aN N) β hδ (hN N) hβ
      have hG := mixedBarnesGammaValue_increment_last (aN N) β hδ (hN N) hβ
      rw [hStep] at hF hG
      change F (N+1) = C*G (N+1)
      rw [show F (N+1) = _ from hF,show G (N+1) = _ from hG]
      change mixedBarnesCompanionIntegral (aN N) β δ = C*mixedBarnesGammaValue (aN N) β at ih
      rw [ih]
      ring
  have hF := tendsto_mixedBarnesCompanionIntegral_shift_last a β hδ ha hβ
  rw [hMix] at hF
  have hG := (tendsto_mixedBarnesGammaValue_shift_last a β).const_mul C
  let V := mixedBarnesGammaValue (fun i : Fin (n+2) ↦ a i.castSucc) β
  have hV : V ≠ 0 := mixedBarnesGammaValue_ne_zero hδ (fun i ↦ ha i.castSucc) hβ
  have hEq : V = C*V := tendsto_nhds_unique hF (hG.congr fun N ↦ by
    change C*(G N/mixedBarnesCompanionScale a N) = F N/mixedBarnesCompanionScale a N
    rw [hFG,mul_div_assoc])
  have hC : 1 = C := mul_right_cancel₀ hV (by simpa only [one_mul] using hEq)
  have h := (div_eq_iff (mixedBarnesGammaValue_ne_zero hδ ha hβ)).mp hC.symm
  simpa only [one_mul] using h

end HalfSpaceKPZ.Polymer
