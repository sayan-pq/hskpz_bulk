module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaFourier
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Pointwise Gaussian convergence of the free paired characteristic functions -/

noncomputable section

public section

open Filter Finset Real
open Complex (I)
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem freeLogGammaPairCF_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < freeLogGammaPairCF a u := by
  have hz : Complex.Gamma ((a:ℂ)+(u:ℂ)*I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using ha)
  exact pow_pos (div_pos (norm_pos_iff.mpr hz) (Real.Gamma_pos_of_pos ha)) 2

private theorem norm_GammaSeq_at_freePair (a u : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq ((a:ℂ)+(u:ℂ)*I) n‖ = (n:ℝ)^a*n.factorial /
      ∏ k ∈ range (n+1), ‖(((a+k:ℝ):ℂ)+(u:ℂ)*I)‖ := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold Complex.GammaSeq
  rw [norm_div,norm_mul,norm_prod,Complex.norm_natCast]
  have hpow : ‖(n:ℂ)^((a:ℂ)+(u:ℂ)*I)‖ = (n:ℝ)^a := by
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos hN]
    simp [Complex.add_re,Complex.mul_re]
  rw [hpow]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [Complex.ofReal_add,Complex.ofReal_natCast]
  congr 1
  ring

private theorem tendsto_freeLogGammaPairCF_product {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (fun n : ℕ => ∏ k ∈ range (n+1), (1+u^2/(a+k)^2)⁻¹) atTop
      (𝓝 (freeLogGammaPairCF a u)) := by
  let Q (n : ℕ) := (‖Complex.GammaSeq ((a:ℂ)+(u:ℂ)*I) n‖/‖Complex.GammaSeq (a:ℂ) n‖)^2
  have hG : ‖Complex.Gamma (a:ℂ)‖ = Real.Gamma a := by
    rw [Complex.Gamma_ofReal,Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le]
  have hq : Tendsto Q atTop (𝓝 (freeLogGammaPairCF a u)) := by
    rw [freeLogGammaPairCF,← hG]
    exact (((Complex.GammaSeq_tendsto_Gamma _).norm).div ((Complex.GammaSeq_tendsto_Gamma _).norm)
      (hG ▸ (Real.Gamma_pos_of_pos ha).ne')).pow 2
  apply hq.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hpos (k : ℕ) : 0 < a+k := by positivity
  have hD (k : ℕ) : 0 < ‖(((a+k:ℝ):ℂ)+(u:ℂ)*I)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith [hpos k]
  unfold Q
  rw [norm_GammaSeq_at_freePair a u hn,
    show (a:ℂ) = (a:ℂ)+((0:ℝ):ℂ)*I by simp,norm_GammaSeq_at_freePair a 0 hn]
  simp only [Complex.ofReal_zero,zero_mul,add_zero]
  simp_rw [Complex.norm_of_nonneg (hpos _).le]
  have hA : (n:ℝ)^a*n.factorial ≠ 0 := by positivity
  have hB : (∏ k ∈ range (n+1), (a+k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => (hpos k).ne'
  have hE : (∏ k ∈ range (n+1), ‖(((a+k:ℝ):ℂ)+(u:ℂ)*I)‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => (hD k).ne'
  rw [show ((n:ℝ)^a * n.factorial / (∏ k ∈ range (n+1), ‖(((a+k:ℝ):ℂ)+(u:ℂ)*I)‖)) /
      ((n:ℝ)^a * n.factorial / ∏ k ∈ range (n+1), (a+k)) =
        (∏ k ∈ range (n+1), (a+k)) / ∏ k ∈ range (n+1), ‖(((a+k:ℝ):ℂ)+(u:ℂ)*I)‖ by
    field_simp [hA,hB,hE]]
  rw [← Finset.prod_div_distrib,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro k _
  rw [div_pow,Complex.sq_norm,Complex.normSq_add_mul_I]
  field_simp [(hpos k).ne',show (a+(k:ℝ))^2+u^2 ≠ 0 by positivity]

private theorem tendsto_sum_log_freeLogGammaPairCF {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+1), log (1+u^2/(a+k)^2)) atTop
      (𝓝 (-log (freeLogGammaPairCF a u))) := by
  have h := ((tendsto_freeLogGammaPairCF_product ha u).log (freeLogGammaPairCF_pos ha u).ne').neg
  apply h.congr
  intro n
  rw [Real.log_prod (fun k _ => by positivity)]
  simp only [Real.log_inv,Finset.sum_neg_distrib,neg_neg]

/-- Sharp rational bounds on the negative logarithm of the paired
characteristic function, without an asymptotic expansion of complex Gamma. -/
theorem bounds_neg_log_freeLogGammaPairCF {a : ℝ} (ha : 1 < a) (u : ℝ) :
    u^2/(1+u^2/a^2)/a ≤ -log (freeLogGammaPairCF a u) ∧
      -log (freeLogGammaPairCF a u) ≤ u^2/(a-1) := by
  have ha₀ : 0 < a := by linarith
  let c := u^2/(1+u^2/a^2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hre₀ : Tendsto (fun n : ℕ => (a+(n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop))
  have hre₁ : Tendsto (fun n : ℕ => (a+(n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
  have hpos (k : ℕ) : 1 < a+k := ha.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hLoc (k : ℕ) : c*((a+k)⁻¹-(a+k+1)⁻¹) ≤ log (1+u^2/(a+k)^2) ∧
      log (1+u^2/(a+k)^2) ≤ u^2*((a+k-1)⁻¹-(a+k)⁻¹) := by
    let y := a+(k:ℝ)
    have hy₁ : 1 < y := hpos k
    have hy : 0 < y := by linarith
    have hz : 0 < 1+u^2/y^2 := by positivity
    have hay : a ≤ y := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hd : u^2/y^2 ≤ u^2/a^2 :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (pow_le_pow_left₀ ha₀.le hay _)
    have hL : c/y^2 ≤ 1-(1+u^2/y^2)⁻¹ := by
      have he : 1-(1+u^2/y^2)⁻¹ = (u^2/(1+u^2/y^2))/y^2 := by
        field_simp [hy.ne',hz.ne']; ring
      rw [he]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hz (by linarith)) (by positivity)
    have hlow : y⁻¹-(y+1)⁻¹ ≤ (y^2)⁻¹ := by
      have he : y⁻¹-(y+1)⁻¹ = (y*(y+1))⁻¹ := by
        field_simp [hy.ne',show y+1 ≠ 0 by positivity]; ring
      rw [he]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith)
    have hupp : (y^2)⁻¹ ≤ (y-1)⁻¹-y⁻¹ := by
      have he : (y-1)⁻¹-y⁻¹ = ((y-1)*y)⁻¹ := by
        field_simp [hy.ne',show y-1 ≠ 0 by linarith]; ring
      rw [he]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith)
    refine ⟨?_,?_⟩
    · exact ((mul_le_mul_of_nonneg_left hlow hc).trans (by simpa only [div_eq_mul_inv] using hL)).trans
        (one_sub_inv_le_log_of_pos hz)
    · exact (log_le_sub_one_of_pos hz).trans (by
        simp only [add_sub_cancel_left,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hupp (sq_nonneg u))
  have hs₀ : Tendsto (fun n : ℕ => c*(a⁻¹-(a+(n:ℝ)+1)⁻¹)) atTop (𝓝 (c/a)) := by
    simpa only [sub_zero,div_eq_mul_inv] using (tendsto_const_nhds.sub hre₀).const_mul c
  have hs₁ : Tendsto (fun n : ℕ => u^2*((a-1)⁻¹-(a+(n:ℝ))⁻¹)) atTop (𝓝 (u^2/(a-1))) := by
    simpa only [sub_zero,div_eq_mul_inv] using (tendsto_const_nhds.sub hre₁).const_mul (u^2)
  constructor
  · apply le_of_tendsto_of_tendsto hs₀ (tendsto_sum_log_freeLogGammaPairCF ha₀ u)
    exact Eventually.of_forall fun n => by
      have hs := Finset.sum_le_sum (s := range (n+1)) (fun k _ => (hLoc k).1)
      rw [← Finset.mul_sum] at hs
      have he := Finset.sum_range_sub' (fun k : ℕ => (a+(k:ℝ))⁻¹) (n+1)
      simp only [Nat.cast_succ,Nat.cast_zero,add_zero,← add_assoc] at he
      rwa [show (∑ k ∈ range (n+1), ((a+(k:ℝ))⁻¹-(a+k+1)⁻¹)) = _ from he] at hs
  · apply le_of_tendsto_of_tendsto (tendsto_sum_log_freeLogGammaPairCF ha₀ u) hs₁
    exact Eventually.of_forall fun n => by
      have hs := Finset.sum_le_sum (s := range (n+1)) (fun k _ => (hLoc k).2)
      rw [← Finset.mul_sum] at hs
      have he := Finset.sum_range_sub' (fun k : ℕ => (a+(k:ℝ)-1)⁻¹) (n+1)
      simp only [Nat.cast_succ,Nat.cast_zero,add_zero,← add_assoc,add_sub_cancel_right] at he
      rwa [show (∑ k ∈ range (n+1), ((a+(k:ℝ)-1)⁻¹-(a+k)⁻¹)) = _ from he] at hs

/-- One paired lattice increment has characteristic exponent asymptotic to
`-u^2/a` at shape `a`. -/
theorem tendsto_freeLogGammaPairCF_neg_log_mul (u : ℝ) :
    Tendsto (fun a : ℝ => a*(-log (freeLogGammaPairCF a u))) atTop (𝓝 (u^2)) := by
  have hz := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have h₀ : Tendsto (fun a : ℝ => u^2/(1+u^2/a^2)) atTop (𝓝 (u^2)) := by
    have h := hz.const_mul (u^2)
    have hc₀ : Tendsto (fun _ : ℝ => u^2) atTop (𝓝 (u^2)) := tendsto_const_nhds
    have h' := hc₀.div (h.const_add 1) (by simp : (1+u^2*0^2:ℝ) ≠ 0)
    change Tendsto (fun a : ℝ => u^2/(1+u^2*a⁻¹^2)) atTop (𝓝 (u^2/(1+u^2*0^2))) at h'
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,div_one,inv_one,mul_one,
      inv_pow,div_eq_mul_inv] using h'
  have ht : Tendsto (fun a : ℝ => (a-1)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have h₁ : Tendsto (fun a : ℝ => u^2*(1+(a-1)⁻¹)) atTop (𝓝 (u^2)) := by
    simpa only [add_zero,mul_one] using (ht.const_add 1).const_mul (u^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁ ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
    have h := mul_le_mul_of_nonneg_left (bounds_neg_log_freeLogGammaPairCF ha u).1 (by linarith)
    rw [mul_comm a,div_mul_cancel₀ _ (by linarith : a ≠ 0)] at h
    exact h
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
    have h := mul_le_mul_of_nonneg_left (bounds_neg_log_freeLogGammaPairCF ha u).2 (by linarith)
    exact h.trans_eq (by field_simp [show a-1 ≠ 0 by linarith]; ring)

/-- If `m/a → d/2`, the characteristic functions of `m` free pairs
converge pointwise to those of a Gaussian with variance `d`. -/
theorem tendsto_freeLogGammaPairCF_pow {J : Type*} {l : Filter J} (a : J → ℝ) (m : J → ℕ)
    (ha : Tendsto a l atTop) {d : ℝ} (hm : Tendsto (fun j => (m j:ℝ)/a j) l (𝓝 (d/2))) (u : ℝ) :
    Tendsto (fun j => freeLogGammaPairCF (a j) u^(m j)) l (𝓝 (exp (-d*u^2/2))) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (hm.mul ((tendsto_freeLogGammaPairCF_neg_log_mul u).comp ha)).neg
  have h' : -(d/2*u^2) = -d*u^2/2 := by ring
  rw [h'] at h
  apply h.congr'
  filter_upwards [ha.eventually_gt_atTop (0:ℝ)] with j hj
  change exp (-((m j:ℝ)/a j*(a j*(-log (freeLogGammaPairCF (a j) u))))) = _
  rw [show -((m j:ℝ)/a j*(a j*(-log (freeLogGammaPairCF (a j) u)))) =
    (m j:ℝ)*log (freeLogGammaPairCF (a j) u) by field_simp [hj.ne'],
    Real.exp_natCast_mul,Real.exp_log (freeLogGammaPairCF_pos hj u)]

end HalfSpaceKPZ.Polymer
