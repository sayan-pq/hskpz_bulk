module

public import HalfSpaceKPZ.Polymer.WhittakerGammaDecay
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-! # Two-sided Gamma norm bounds for a fractional real shift -/

public section

open Filter Finset Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem convexOn_log_gamma_norm_factor (y : ℝ) :
    ConvexOn ℝ (Set.Ioi (0:ℝ)) (fun x : ℝ ↦ log (1+y^2/x^2)) := by
  let f (x : ℝ) := log (1+y^2/x^2)
  have hD {x : ℝ} (hx : 0 < x) : HasDerivAt f (-2*y^2/(x*(x^2+y^2))) x := by
    have hp : 0 < 1+y^2/x^2 := by positivity
    have hs : HasDerivAt (fun v : ℝ ↦ v^2) (2*x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    have h : HasDerivAt (fun v : ℝ ↦ 1+y^2/v^2) (-(y^2*(2*x))/(x^2)^2) x := by
      simpa only [zero_mul,zero_sub] using
        (((hasDerivAt_const x (y^2)).fun_div hs (pow_ne_zero _ hx.ne')).const_add 1)
    convert h.log hp.ne' using 1
    field_simp [hx.ne',show x^2+y^2 ≠ 0 by positivity,hp.ne']
  have hDo : DifferentiableOn ℝ f (Set.Ioi 0) :=
    fun x hx ↦ (hD hx).differentiableAt.differentiableWithinAt
  have hM : MonotoneOn (deriv f) (interior (Set.Ioi 0)) := by
    rw [isOpen_Ioi.interior_eq]
    intro x hx z hz hxz
    simp only [(hD hx).deriv,(hD hz).deriv,neg_mul,neg_div]
    apply neg_le_neg
    have hx₀ : 0 < x := hx
    have hz₀ : 0 < z := hz
    have hle : x*(x^2+y^2) ≤ z*(z^2+y^2) := by gcongr
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
  exact hM.convexOn_of_deriv (convex_Ioi _) hDo.continuousOn (hDo.mono interior_subset)

private theorem norm_GammaSeq_vertical_formula (x y : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ =
      (n:ℝ)^x*n.factorial /
        ∏ k ∈ range (n+1), ‖(((x+k:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ := by
  unfold Complex.GammaSeq
  rw [norm_div,norm_mul,norm_prod,Complex.norm_natCast]
  have hPow : ‖(n:ℂ)^((x:ℂ)+(y:ℂ)*Complex.I)‖ = (n:ℝ)^x := by
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
    simp [Complex.add_re,Complex.mul_re]
  rw [hPow]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [Complex.ofReal_add,Complex.ofReal_natCast]
  congr 1
  ring

private theorem gammaSeq_normalized_norm (x y : ℝ) (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ / ‖Complex.GammaSeq (x:ℂ) n‖ =
      ∏ k ∈ range (n+1), (x+k) / ‖(((x+k:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ := by
  have hpos (k : ℕ) : 0 < x+k := by positivity
  have hnorm (k : ℕ) : 0 < ‖(((x+k:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ := by
    have he : ((((x+k:ℝ):ℂ)+(y:ℂ)*Complex.I)).re = x+k := by simp [Complex.add_re,Complex.mul_re]
    have h := Complex.re_le_norm ((((x+k:ℝ):ℂ)+(y:ℂ)*Complex.I))
    rw [he] at h
    exact (hpos k).trans_le h
  have hB : (∏ k ∈ range (n+1), (x+k)) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ (hpos k).ne'
  have hD : (∏ k ∈ range (n+1), ‖(((x+k:ℝ):ℂ)+(y:ℂ)*Complex.I)‖) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ (hnorm k).ne'
  have hA : (n:ℝ)^x*n.factorial ≠ 0 := by positivity
  rw [norm_GammaSeq_vertical_formula x y hn,
    show (x:ℂ) = (x:ℂ)+((0:ℝ):ℂ)*Complex.I by simp, norm_GammaSeq_vertical_formula x 0 hn]
  simp only [Complex.ofReal_zero,zero_mul,add_zero]
  simp_rw [Complex.norm_of_nonneg (hpos _).le]
  rw [prod_div_distrib]
  field_simp

private theorem vertical_norm_sq_factor (x y : ℝ) (hx : 0 < x) :
    ((x/‖(x:ℂ)+(y:ℂ)*Complex.I‖)^2) = exp (-log (1+y^2/x^2)) := by
  rw [div_pow,Complex.sq_norm,Complex.normSq_add_mul_I,exp_neg,exp_log (by positivity)]
  field_simp [hx.ne',show x^2+y^2 ≠ 0 by positivity]

/-- The quotient of the normalized vertical Gamma norms has the sharp
polynomial power for a real shift of size at most one. The lower bookend
differs from the upper one by a factor depending only on the real parts. -/
theorem gamma_vertical_normalized_ratio_sq_bounds {u δ : ℝ} (hu : 0 < u) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (y : ℝ) :
    let v := u+δ
    let Q := (‖Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I)‖ / Real.Gamma u)/
      (‖Complex.Gamma ((v:ℂ)+(y:ℂ)*Complex.I)‖ / Real.Gamma v)
    let w := exp (-δ*log (1+y^2/u^2))
    (u/v)^2*w ≤ Q^2 ∧ Q^2 ≤ w := by
  intro v Q w
  rcases hδ₀.eq_or_lt with h | hδ
  · subst δ
    have hq : ‖Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I)‖/Real.Gamma u ≠ 0 := by
      apply div_ne_zero
      · exact norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by
          simpa [Complex.add_re,Complex.mul_re] using hu))
      · exact (Real.Gamma_pos_of_pos hu).ne'
    simp [v,Q,w,hq,hu.ne']
  have hv : 0 < v := by unfold v; linarith
  let f (x : ℝ) := log (1+y^2/x^2)
  have hc : ConvexOn ℝ (Set.Ioi (0:ℝ)) f := convexOn_log_gamma_norm_factor y
  let p (a : ℝ) (n : ℕ) := ‖Complex.GammaSeq ((a:ℂ)+(y:ℂ)*Complex.I) n‖/
    ‖Complex.GammaSeq (a:ℂ) n‖
  have hp (a : ℝ) (ha : 0 < a) : Tendsto (p a) atTop
      (𝓝 (‖Complex.Gamma ((a:ℂ)+(y:ℂ)*Complex.I)‖/Real.Gamma a)) := by
    have hG : ‖Complex.Gamma (a:ℂ)‖ = Real.Gamma a := by
      rw [Complex.Gamma_ofReal,Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le]
    rw [← hG]
    exact ((Complex.GammaSeq_tendsto_Gamma _).norm).div ((Complex.GammaSeq_tendsto_Gamma _).norm)
      (hG ▸ (Real.Gamma_pos_of_pos ha).ne')
  have hpos : 0 < ‖Complex.Gamma ((v:ℂ)+(y:ℂ)*Complex.I)‖/Real.Gamma v := by
    apply div_pos _ (Real.Gamma_pos_of_pos hv)
    exact norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa [Complex.add_re,Complex.mul_re] using hv))
  have hQ : Tendsto (fun n ↦ (p u n/p v n)^2) atTop (𝓝 (Q^2)) :=
    ((hp u hu).div (hp v hv) hpos.ne').pow 2
  let P (n : ℕ) := ∑ k ∈ range (n+1), (f (v+k)-f (u+k))
  have hP : Tendsto (fun n ↦ exp (P n)) atTop (𝓝 (Q^2)) := by
    apply hQ.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold p P
    rw [gammaSeq_normalized_norm u y hu hn,gammaSeq_normalized_norm v y hv hn,← prod_div_distrib,
      ← Finset.prod_pow,Real.exp_sum]
    apply prod_congr rfl
    intro k _
    rw [div_pow,vertical_norm_sq_factor _ _ (by positivity),vertical_norm_sq_factor _ _ (by positivity),
      ← exp_sub]
    congr 1
    ring
  have hup (k : ℕ) : f (v+k)-f (u+k) ≤ δ*(f (u+k+1)-f (u+k)) := by
    have hk : 0 < u+(k:ℝ) := by positivity
    have hk' : 0 < u+(k:ℝ)+1 := by positivity
    have h := @hc.2 (u+(k:ℝ)) hk (u+(k:ℝ)+1) hk' (1-δ) δ
      (sub_nonneg.mpr hδ₁) hδ₀ (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      show (1-δ)*(u+(k:ℝ))+δ*(u+(k:ℝ)+1) = v+k by unfold v; ring] at h
    linarith
  have hlo (k : ℕ) : δ*(f (u+k+1)-f (u+k)) ≤ f (v+k+1)-f (u+k+1) := by
    have hk : 0 < u+(k:ℝ) := by positivity
    have hk' : 0 < v+(k:ℝ)+1 := by positivity
    have h := hc.slope_mono_adjacent (show u+(k:ℝ) ∈ Set.Ioi 0 from hk)
      (show v+(k:ℝ)+1 ∈ Set.Ioi 0 from hk')
      (by linarith : u+(k:ℝ) < u+(k:ℝ)+1) (by unfold v; linarith : u+(k:ℝ)+1 < v+(k:ℝ)+1)
    rw [show u+(k:ℝ)+1-(u+(k:ℝ)) = 1 by ring,
      show v+(k:ℝ)+1-(u+(k:ℝ)+1) = δ by unfold v; ring,div_one] at h
    simpa only [mul_comm δ] using (le_div_iff₀ hδ).mp h
  have hf (j : ℕ) : f (u+j) ≥ 0 := log_nonneg (by linarith [show 0 ≤ y^2/(u+(j:ℝ))^2 by positivity])
  have hF (n : ℕ) : ∑ k ∈ range n, (f (u+k+1)-f (u+k)) = f (u+n)-f u := by
    simpa only [Nat.cast_succ,Nat.cast_zero,add_zero,add_assoc] using Finset.sum_range_sub (fun k : ℕ ↦ f (u+k)) n
  have hUp (n : ℕ) : P n ≤ δ*(f (u+(n+1:ℕ))-f u) := by
    unfold P
    calc
      _ ≤ ∑ k ∈ range (n+1), δ*(f (u+k+1)-f (u+k)) := sum_le_sum fun k _ ↦ hup k
      _ = _ := by rw [← mul_sum,hF]
  have hLo (n : ℕ) : -δ*f u + f v-f u ≤ P n := by
    unfold P
    rw [sum_range_succ']
    simp only [Nat.cast_zero,add_zero,Nat.cast_succ]
    calc
      _ ≤ δ*(f (u+n)-f u)+f v-f u := by nlinarith [mul_nonneg hδ₀ (hf n)]
      _ = (∑ k ∈ range n, δ*(f (u+k+1)-f (u+k)))+(f v-f u) := by rw [← mul_sum,hF]; ring
      _ ≤ _ := by
        apply add_le_add_left
        exact sum_le_sum fun k _ ↦ by simpa only [add_assoc] using hlo k
  have hS : exp (-δ*f u+f v-f u) ≤ Q^2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hP (Eventually.of_forall fun n ↦ exp_le_exp.mpr (hLo n))
  refine ⟨?_,?_⟩
  · refine le_trans ?_ hS
    rw [sub_eq_add_neg,add_assoc,exp_add,exp_add,exp_neg]
    simp only [f,w,exp_log (show 0 < 1+y^2/u^2 by positivity),exp_log (show 0 < 1+y^2/v^2 by positivity)]
    have he : (u/v)^2 ≤ (1+y^2/v^2)*(1+y^2/u^2)⁻¹ := by
      field_simp [hu.ne',hv.ne',show 0 < 1+y^2/u^2 by positivity]
      nlinarith [sq_le_sq' (by linarith) (show u ≤ v by unfold v; linarith)]
    convert mul_le_mul_of_nonneg_left he (exp_pos (-δ*log (1+y^2/u^2))).le using 1
    ring
  · have ht : Tendsto (fun n : ℕ ↦ u+((n+1:ℕ):ℝ)) atTop atTop := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
        (tendsto_atTop_add_const_left atTop u
          (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))))
    have hD : Tendsto (fun n : ℕ ↦ y^2/(u+((n+1:ℕ):ℝ))^2) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht).const_div_atTop _
    have hE : Tendsto (fun n : ℕ ↦ 1+y^2/(u+((n+1:ℕ):ℝ))^2) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hD
    have hF0 : Tendsto (fun n : ℕ ↦ f (u+((n+1:ℕ):ℝ))) atTop (𝓝 0) := by
      simpa only [f,Function.comp_def,log_one] using (continuousAt_log one_ne_zero).tendsto.comp hE
    have hW : Tendsto (fun n : ℕ ↦ exp (δ*(f (u+(n+1:ℕ))-f u))) atTop (𝓝 w) := by
      simpa only [f,w,Function.comp_def,zero_sub,mul_neg,neg_mul] using
        (continuous_exp.continuousAt.tendsto.comp ((hF0.sub_const (f u)).const_mul δ))
    exact le_of_tendsto_of_tendsto hP hW (Eventually.of_forall fun n ↦ exp_le_exp.mpr (hUp n))

end HalfSpaceKPZ.Polymer
