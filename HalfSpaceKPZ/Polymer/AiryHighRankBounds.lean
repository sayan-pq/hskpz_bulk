module

public import HalfSpaceKPZ.Polymer.AiryRankedOneTimeTails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exponentially summable one-time Airy rank bounds -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem scaled_rank_sqrt_product {c k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) :
    (c*k^(2/3:ℝ))*Real.sqrt (c*k^(2/3:ℝ)) = (c*Real.sqrt c)*k := by
  rw [Real.sqrt_mul hc,Real.sqrt_eq_rpow (x := k^(2/3:ℝ)),← Real.rpow_mul hk.le]
  have h := (Real.rpow_add hk (2/3) ((2/3)*(1/2))).symm
  rw [show (2/3:ℝ)+(2/3)*(1/2) = 1 by norm_num,Real.rpow_one] at h
  linear_combination c*Real.sqrt c*h

theorem tendsto_scaled_airyRank_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ c*((k+1:ℕ):ℝ)^(2/3:ℝ)) atTop atTop := by
  have h : Tendsto (fun k : ℕ ↦ ((k+1:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
  exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp h).const_mul_atTop hc

/-- For all sufficiently high ranks, uniformly at every fixed observation
time, the location lies between two negative multiples of rank to the
two-thirds power, with exponentially summable error probabilities. -/
theorem exists_airyRankedProcessLaw_highRank_exponential_bounds :
    ∃ lo hi c : ℝ, 0 < lo ∧ 0 < hi ∧ 0 < c ∧
      ∀ᶠ k : ℕ in atTop, ∀ s : ℝ,
        airyRankedProcessLaw.real {x | x (k,s) ≤ -hi*((k+1:ℕ):ℝ)^(2/3:ℝ)} ≤
          Real.exp (-c*((k+1:ℕ):ℝ)) ∧
        airyRankedProcessLaw.real {x | -lo*((k+1:ℕ):ℝ)^(2/3:ℝ) < x (k,s)} ≤
          Real.exp (-c*((k+1:ℕ):ℝ)) := by
  obtain ⟨a,b,ha,hb,hTrace⟩ := exists_airyKernel_negative_trace_bounds
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let lo := min 1 (L/(4*(b+1)))
  let hi := max 1 (4*L/a)
  let c := L/2
  have hlo : 0 < lo := lt_min zero_lt_one (div_pos hL (by positivity))
  have hhi : 0 < hi := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨lo,hi,c,hlo,hhi,half_pos hL,?_⟩
  have hloB : b*(lo*Real.sqrt lo) ≤ L/2 := by
    have hS : √lo ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (min_le_left _ _)
    have h₁ : lo*(b+1) ≤ L/4 := by
      have hm : lo ≤ L/(4*(b+1)) := min_le_right _ _
      have h := (le_div_iff₀ (by positivity : 0 < 4*(b+1))).mp hm
      linarith only [h]
    have h₂ : b*(lo*Real.sqrt lo) ≤ b*lo :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hlo.le hS) hb.le
    linarith only [h₁,h₂,hlo.le,hL]
  have hhiB : 4*L ≤ a*(hi*Real.sqrt hi) := by
    have hS : 1 ≤ √hi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_max_left _ _)
    have h₁ : 4*L ≤ hi*a := (div_le_iff₀ ha).mp (le_max_right _ _)
    have h₂ : a*hi ≤ a*(hi*Real.sqrt hi) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hhi.le hS) ha.le
    linarith only [h₁,h₂]
  filter_upwards [(tendsto_scaled_airyRank_atTop hlo).eventually_ge_atTop 2,
    (tendsto_scaled_airyRank_atTop hhi).eventually_ge_atTop 2] with k hklo hkhi
  intro s
  let K : ℝ := (k+1:ℕ)
  have hK : 0 < K := Nat.cast_pos.mpr (by omega)
  let u := lo*K^(2/3:ℝ)
  let v := hi*K^(2/3:ℝ)
  have hLo := (hTrace v hkhi).1
  have hHi := (hTrace u hklo).2
  have hLo' : 4*L*K ≤ ∫ x in Set.Ioi (-v), airyKernel x x := by
    have e : v*√v = (hi*√hi)*K := scaled_rank_sqrt_product hhi.le hK
    calc
      _ ≤ (a*(hi*√hi))*K := mul_le_mul_of_nonneg_right hhiB hK.le
      _ = a*v*√v := by rw [mul_assoc a,← e,← mul_assoc]
      _ ≤ _ := hLo
  have hHi' : (∫ x in Set.Ioi (-u), airyKernel x x) ≤ c*K := by
    have e : u*√u = (lo*√lo)*K := scaled_rank_sqrt_product hlo.le hK
    calc
      _ ≤ b*u*√u := hHi
      _ = (b*(lo*√lo))*K := by rw [mul_assoc b,e,← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hloB hK.le
  have hSmall := (airyRankedProcessLaw_oneTime_tail_trace k s (-v)).1
  have hLarge := (airyRankedProcessLaw_oneTime_tail_trace k s (-u)).2
  have eLow : Real.exp (-c*K)*(1/2:ℝ)^k =
      Real.exp (-c*K-L*(k:ℝ)) := by
    have e : (1/2:ℝ) = Real.exp (-L) := by unfold L; rw [Real.exp_neg,Real.exp_log two_pos]; norm_num
    rw [e,← Real.exp_natCast_mul,← Real.exp_add]
    congr 1
    ring
  have eUp : Real.exp (-c*K)*(2:ℝ)^(k+1) = Real.exp (c*K) := by
    have e : (2:ℝ) = Real.exp L := (Real.exp_log two_pos).symm
    rw [e,← Real.exp_natCast_mul,← Real.exp_add]
    congr 1
    unfold c K
    ring
  have hsmall : airyRankedProcessLaw.real {x | x (k,s) ≤ -v} ≤ Real.exp (-c*K) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos (by norm_num : (0:ℝ)<1/2) k)
    refine hSmall.trans ?_
    rw [eLow]
    apply Real.exp_le_exp.mpr
    have hK₁ : (k:ℝ) ≤ K := by unfold K; push_cast; linarith
    have h := mul_le_mul_of_nonneg_left hK₁ hL.le
    unfold c
    nlinarith only [hLo',h,mul_nonneg hL.le hK.le]
  have hlarge : airyRankedProcessLaw.real {x | -u < x (k,s)} ≤ Real.exp (-c*K) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos (by norm_num : (0:ℝ)<2) (k+1))
    exact hLarge.trans (eUp.symm ▸ Real.exp_le_exp.mpr hHi')
  simpa only [v,u,neg_mul] using And.intro hsmall hlarge

end HalfSpaceKPZ.Polymer
