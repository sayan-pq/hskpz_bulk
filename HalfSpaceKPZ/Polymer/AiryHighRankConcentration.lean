module

public import HalfSpaceKPZ.Polymer.AiryHighRankBounds
public import HalfSpaceKPZ.Polymer.AiryTraceAsymptotic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Sharp one-time Airy rank concentration -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_airyTrace_rank_cutoff {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ (∫ x in Ioi (-(c*((k+1:ℕ):ℝ)^(2/3:ℝ))), airyKernel x x)/
      ((k+1:ℕ):ℝ)) atTop (𝓝 ((2/(3*π))*(c*sqrt c))) := by
  have h := (tendsto_airyKernel_negative_trace_div_scale.comp
    (tendsto_scaled_airyRank_atTop hc)).mul_const (c*sqrt c)
  refine h.congr fun k ↦ ?_
  have hk : (0:ℝ) < ((k+1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Function.comp_apply,scaled_rank_sqrt_product hc.le hk]
  field_simp [(sqrt_pos_of_pos hc).ne']

private theorem hasDerivAt_airyCountRate_zero (a : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ (exp θ-1)*a-θ) (a-1) 0 := by
  convert ((((hasDerivAt_exp (0:ℝ)).sub_const 1).mul_const a).sub (hasDerivAt_id _)) using 1
  · rfl
  · rw [exp_zero,one_mul]

private theorem exists_airyCountRate_neg_of_lt_one {a : ℝ} (ha : a < 1) :
    ∃ θ : ℝ, 0 < θ ∧ (exp θ-1)*a-θ < 0 := by
  have h := (hasDerivAt_airyCountRate_zero a).tendsto_slope_zero_right.eventually_lt_const
    (sub_neg.mpr ha)
  obtain ⟨θ,hθ,h⟩ := (eventually_mem_nhdsWithin.and h).exists
  have hθ : 0 < θ := hθ
  simp only [zero_add,exp_zero,sub_self,zero_mul,sub_zero,smul_eq_mul] at h
  refine ⟨θ,hθ,lt_of_not_ge fun h₀ ↦ ?_⟩
  exact h.not_ge (mul_nonneg (inv_nonneg.mpr hθ.le) h₀)

private theorem exists_airyCountRate_neg_of_one_lt {a : ℝ} (ha : 1 < a) :
    ∃ θ : ℝ, θ < 0 ∧ (exp θ-1)*a-θ < 0 := by
  have h := (hasDerivAt_airyCountRate_zero a).tendsto_slope_zero_left.eventually_const_lt
    (sub_pos.mpr ha)
  obtain ⟨θ,hθ,h⟩ := (eventually_mem_nhdsWithin.and h).exists
  have hθ : θ < 0 := hθ
  simp only [zero_add,exp_zero,sub_self,zero_mul,sub_zero,smul_eq_mul] at h
  refine ⟨θ,hθ,lt_of_not_ge fun h₀ ↦ ?_⟩
  exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hθ.le) h₀)

/-- Each pair of fixed negative cutoffs strictly straddling the classical
Airy rank location has exponentially small one-time error, uniformly in time. -/
theorem airyRankedProcessLaw_highRank_exponential_bounds_of_cutoffs {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hlo' : (2/(3*π))*(lo*sqrt lo) < 1) (hhi' : 1 < (2/(3*π))*(hi*sqrt hi)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℝ,
      airyRankedProcessLaw.real {x | x (k,s) ≤ -(hi*((k+1:ℕ):ℝ)^(2/3:ℝ))} ≤
        exp (-c*((k+1:ℕ):ℝ)) ∧
      airyRankedProcessLaw.real {x | -(lo*((k+1:ℕ):ℝ)^(2/3:ℝ)) < x (k,s)} ≤
        exp (-c*((k+1:ℕ):ℝ)) := by
  let l := ((2/(3*π))*(lo*sqrt lo)+1)/2
  let h := ((2/(3*π))*(hi*sqrt hi)+1)/2
  have hl₁ : (2/(3*π))*(lo*sqrt lo) < l := by unfold l; linarith only [hlo']
  have hl₂ : l < 1 := by unfold l; linarith only [hlo']
  have hh₁ : h < (2/(3*π))*(hi*sqrt hi) := by unfold h; linarith only [hhi']
  have hh₂ : 1 < h := by unfold h; linarith only [hhi']
  obtain ⟨p,hp,hp'⟩ := exists_airyCountRate_neg_of_lt_one hl₂
  obtain ⟨q,hq,hq'⟩ := exists_airyCountRate_neg_of_one_lt hh₂
  let c := min (p-(exp p-1)*l) (q-(exp q-1)*h)
  have hc : 0 < c := lt_min (by linarith only [hp']) (by linarith only [hq'])
  refine ⟨c,hc,?_⟩
  filter_upwards [(tendsto_airyTrace_rank_cutoff hlo).eventually_lt_const hl₁,
    (tendsto_airyTrace_rank_cutoff hhi).eventually_const_lt hh₁] with k hL hH
  intro s
  let K : ℝ := ((k+1:ℕ):ℝ)
  have hK : 0 < K := Nat.cast_pos.mpr (by omega)
  have hk : (k:ℝ) ≤ K := Nat.cast_le.mpr (Nat.le_succ k)
  let u := -(lo*K^(2/3:ℝ))
  let v := -(hi*K^(2/3:ℝ))
  let A (x : ℝ) := ∫ y in Ioi x, airyKernel y y
  have hAu : A u ≤ l*K := (div_le_iff₀ hK).mp hL.le
  have hAv : h*K ≤ A v := (le_div_iff₀ hK).mp hH.le
  have h₀ : exp q ≤ 1 := exp_le_one_iff.mpr hq.le
  have h₁ : 1 ≤ exp p := one_le_exp_iff.mpr hp.le
  have hl := (airyRankedProcessLaw_oneTime_tilt_tail_trace k s v (exp q) (exp p)
    (exp_nonneg _) h₀ h₁).1
  have hh := (airyRankedProcessLaw_oneTime_tilt_tail_trace k s u (exp q) (exp p)
    (exp_nonneg _) h₀ h₁).2
  constructor
  · refine le_of_mul_le_mul_right ?_ (pow_pos (exp_pos q) k)
    refine hl.trans ?_
    rw [← exp_natCast_mul,← exp_add]
    apply exp_le_exp.mpr
    have hQ := mul_le_mul_of_nonpos_left hAv (sub_nonpos.mpr h₀)
    have hD := mul_le_mul_of_nonneg_right (min_le_right (p-(exp p-1)*l)
      (q-(exp q-1)*h)) hK.le
    have hR := mul_le_mul_of_nonpos_right hk hq.le
    change (exp q-1)*A v ≤ -c*K+(k:ℝ)*q
    linarith only [hQ,hD,hR]
  · refine le_of_mul_le_mul_right ?_ (pow_pos (exp_pos p) (k+1))
    refine hh.trans ?_
    rw [← exp_natCast_mul,← exp_add]
    apply exp_le_exp.mpr
    have hP := mul_le_mul_of_nonneg_left hAu (sub_nonneg.mpr h₁)
    have hD := mul_le_mul_of_nonneg_right (min_le_left (p-(exp p-1)*l)
      (q-(exp q-1)*h)) hK.le
    change (exp p-1)*A u ≤ -c*K+K*p
    linarith only [hP,hD]

/-- The classical scale of the Airy ranks in the canonical edge normalization. -/
@[expose] def airyClassicalRankConstant : ℝ := ((3*π)/2)^(2/3:ℝ)

theorem airyClassicalRankConstant_pos : 0 < airyClassicalRankConstant := by
  unfold airyClassicalRankConstant
  positivity

theorem airyClassicalRankConstant_sqrt_product :
    airyClassicalRankConstant*sqrt airyClassicalRankConstant = (3*π)/2 := by
  simpa only [airyClassicalRankConstant,one_mul,sqrt_one] using
    scaled_rank_sqrt_product (c := 1) zero_le_one (show 0 < (3*π)/2 by positivity)

/-- Every fixed band about the classical Airy rank has exponentially small
one-time complement, uniformly in the observation point. -/
theorem airyRankedProcessLaw_highRank_exponential_bounds_of_classical_band {lo hi : ℝ}
    (hlo : 0 < lo) (hlo' : lo < airyClassicalRankConstant) (hhi' : airyClassicalRankConstant < hi) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℝ,
      airyRankedProcessLaw.real {x | x (k,s) ≤ -(hi*((k+1:ℕ):ℝ)^(2/3:ℝ))} ≤
        exp (-c*((k+1:ℕ):ℝ)) ∧
      airyRankedProcessLaw.real {x | -(lo*((k+1:ℕ):ℝ)^(2/3:ℝ)) < x (k,s)} ≤
        exp (-c*((k+1:ℕ):ℝ)) := by
  have hhi := airyClassicalRankConstant_pos.trans hhi'
  have hR : (2/(3*π))*(airyClassicalRankConstant*sqrt airyClassicalRankConstant) = 1 := by
    rw [airyClassicalRankConstant_sqrt_product]
    field_simp [pi_ne_zero]
  have hpos : (0:ℝ) < 2/(3*π) := by positivity
  have hLo : lo*sqrt lo < airyClassicalRankConstant*sqrt airyClassicalRankConstant :=
    mul_lt_mul hlo' (sqrt_le_sqrt hlo'.le) (sqrt_pos_of_pos hlo) airyClassicalRankConstant_pos.le
  have hHi : airyClassicalRankConstant*sqrt airyClassicalRankConstant < hi*sqrt hi :=
    mul_lt_mul hhi' (sqrt_le_sqrt hhi'.le) (sqrt_pos_of_pos airyClassicalRankConstant_pos) hhi.le
  apply airyRankedProcessLaw_highRank_exponential_bounds_of_cutoffs hlo hhi
  · rw [← hR]
    exact mul_lt_mul_of_pos_left hLo hpos
  · rw [← hR]
    exact mul_lt_mul_of_pos_left hHi hpos

end HalfSpaceKPZ.Polymer
