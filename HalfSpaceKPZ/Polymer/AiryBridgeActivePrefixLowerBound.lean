module

public import HalfSpaceKPZ.Polymer.AiryTwoParticleLowerProbability
public import HalfSpaceKPZ.Polymer.AiryBridgeComponentTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A lower bound for active vertices in the first Airy bridge slab -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The number of active vertices among the first `k+1` ranks in the
first slab of the graph with `2*k` ranks and time mesh one. -/
@[expose] def airyBridgeFirstSlabActivePrefixCount (k : ℕ) (δ : ℝ)
    (f : ℕ → C(ℝ,ℝ)) : ℕ := by
  classical
  let z := (airyBridgeAiryExterior (2*k-1) 1 0 1 f).1
  exact (univ.filter fun i : Fin (k+1) ↦
    ∃ j : Fin (2*k-1), (i.val=j.val ∨ i.val=j.val+1) ∧ airyBridgeCloseEdge δ z 0 j).card

private theorem two_lt_active_prefix_of_pair {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (f : ℕ → C(ℝ,ℝ))
    (hF : Antitone (fun i : ℕ ↦ f i 0))
    (hPair : ∃ i j : Fin (k+1), i ≠ j ∧ f i.val 0 ∈ Icc 0 δ ∧ f j.val 0 ∈ Icc 0 δ) :
    1 < airyBridgeFirstSlabActivePrefixCount k δ f := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := hPair
  wlog hlt : i < j generalizing i j with H
  · exact H j i hij.symm hj hi (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  have hi0 : i.val < k := by
    have h := j.isLt
    have h' : i.val < j.val := hlt
    omega
  have hStep : i.val+1 ≤ j.val := hlt
  let p : Fin (2*k-1) := ⟨i.val, by omega⟩
  have hLeft : f i.val 0 - f (i.val+1) 0 ≤ δ := by
    have h := hF hStep
    linarith only [h,hi.2,hj.1]
  have hClose : airyBridgeCloseEdge δ (airyBridgeAiryExterior (2*k-1) 1 0 1 f).1 0 p := by
    apply Or.inl
    simp only [airyBridgeAiryExterior, Fin.val_castSucc, Fin.val_zero, Nat.cast_zero,
      zero_mul, add_zero, Fin.val_succ, p]
    rw [abs_of_nonneg (sub_nonneg.mpr (hF (Nat.le_succ _)))]
    exact hLeft
  let i' : Fin (k+1) := ⟨i.val+1, by omega⟩
  unfold airyBridgeFirstSlabActivePrefixCount
  apply Finset.one_lt_card_iff.mpr
  refine ⟨i,i',?_,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨mem_univ _,p,Or.inl rfl,hClose⟩
  · exact Finset.mem_filter.mpr ⟨mem_univ _,p,Or.inr rfl,hClose⟩
  · intro he
    have hh := congrArg (fun z : Fin (k+1) ↦ z.val) he
    dsimp only [i'] at hh
    omega

private theorem airyBridgeFirstSlabActivePrefixCount_lower :
    ∃ c ε D : ℝ, 0 < c ∧ 0 < ε ∧ 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      c*δ^4 ≤ parabolicAiryRankedPathLaw.real {f | 1 < airyBridgeFirstSlabActivePrefixCount k δ f} +
        D/(2:ℝ)^(k+2) := by
  obtain ⟨c,ε,D,hc,hε,hD,h⟩ := exists_airyRankedProcessLaw_two_near_origin_ge
  refine ⟨c,ε,D,hc,hε,hD,?_⟩
  intro k hk δ hδ hδε
  let E : Set (ℕ × ℝ → ℝ) := {x | ∃ i j : Fin (k+1), i ≠ j ∧
    x (i.val,0) ∈ Icc 0 δ ∧ x (j.val,0) ∈ Icc 0 δ}
  let F (f : ℕ → C(ℝ,ℝ)) (p : ℕ × ℝ) := f p.1 p.2+p.2^2
  let Z := {f | 1 < airyBridgeFirstSlabActivePrefixCount k δ f}
  have mF : Measurable F := Measurable.of_eval fun p ↦
    (((continuous_apply p.1).eval_const p.2).add continuous_const).measurable
  have mE : MeasurableSet E := by
    let S (i j : Fin (k+1)) : Set (ℕ × ℝ → ℝ) :=
      {x | i ≠ j ∧ x (i.val,0) ∈ Icc 0 δ ∧ x (j.val,0) ∈ Icc 0 δ}
    rw [show E = ⋃ i, ⋃ j, S i j by ext x; simp [E,S]]
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro j
    by_cases h : i = j
    · simp [S,h]
    · rw [show S i j = {x : ℕ × ℝ → ℝ | x (i.val,0) ∈ Icc 0 δ} ∩
          {x : ℕ × ℝ → ℝ | x (j.val,0) ∈ Icc 0 δ} by
        ext x
        exact ⟨fun hx ↦ ⟨hx.2.1,hx.2.2⟩,fun hx ↦ ⟨h,hx.1,hx.2⟩⟩]
      exact ((measurable_pi_apply (i.val,(0:ℝ))) measurableSet_Icc).inter
        ((measurable_pi_apply (j.val,(0:ℝ))) measurableSet_Icc)
  have he : airyRankedProcessLaw.real E = parabolicAiryRankedPathLaw.real (F ⁻¹' E) := by
    rw [← parabolicAiryRankedPathLaw_map_restoredEvaluation, map_measureReal_apply mF mE]
  have hSub : ∀ᵐ f ∂parabolicAiryRankedPathLaw, f ∈ F ⁻¹' E → f ∈ Z := by
    filter_upwards [ae_parabolicAiryRankedPathLaw_strict_order] with f hf hE
    apply two_lt_active_prefix_of_pair hk f (hf 0).antitone
    simpa [E,F] using hE
  have hM := ENNReal.toReal_mono (measure_ne_top parabolicAiryRankedPathLaw Z) (measure_mono_ae hSub)
  change parabolicAiryRankedPathLaw.real (F ⁻¹' E) ≤ parabolicAiryRankedPathLaw.real Z at hM
  rw [← he] at hM
  exact (h (k+1) 0 δ hδ hδε).trans (add_le_add hM le_rfl)

/-- The printed exponential estimate of DV Proposition 7.4 fails at
`α=1`, `γ=2`, and `m=√k` for the first slab and first rank window. -/
theorem not_airyBridgeFirstSlabActivePrefixCount_gamma_two_exp_sqrt :
    ¬ ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ᶠ k : ℕ in atTop,
      parabolicAiryRankedPathLaw.real {f | 1 < airyBridgeFirstSlabActivePrefixCount k
        ((k:ℝ)^(-(5/6:ℝ))) f} ≤ C*exp (-d*sqrt (k:ℝ)) := by
  rintro ⟨C,d,hC,hd,hUpper⟩
  obtain ⟨c,ε,D,hc,hε,hD,hLower⟩ := airyBridgeFirstSlabActivePrefixCount_lower
  let K (k : ℕ) : ℝ := k
  let δ (k : ℕ) := (K k)^(-(5/6:ℝ))
  let p (k : ℕ) := (K k)^(10/3:ℝ)
  have hK : Tendsto K atTop atTop := tendsto_natCast_atTop_atTop
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/6)).comp hK
  have hDecay₁ : Tendsto (fun k ↦ p k * (C*exp (-d*sqrt (K k)))) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20/3) d hd).comp
      (tendsto_sqrt_atTop.comp hK)
    have he (k : ℕ) : (sqrt (K k))^(20/3:ℝ) = p k := by
      rw [sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg (α := ℝ) k)]
      unfold p K
      norm_num
    have hEq (k : ℕ) : p k * (C*exp (-d*sqrt (K k))) =
        C*((sqrt (K k))^(20/3:ℝ)*exp (-d*sqrt (K k))) := by rw [he]; ring
    simpa only [Function.comp_def, mul_zero] using
      (ht.const_mul C).congr (fun k ↦ (hEq k).symm)
  have hDecay₂ : Tendsto (fun k ↦ p k * (D/(2:ℝ)^(k+2))) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10/3) (log 2)
      (log_pos (by norm_num))).comp hK
    have hEq (k : ℕ) : p k * (D/(2:ℝ)^(k+2)) =
        (D/4)*((K k)^(10/3:ℝ)*exp (-(log 2)*K k)) := by
      have he : exp (-(log 2)*K k) = ((2:ℝ)^k)⁻¹ := by
        rw [show -(log 2)*K k = -(K k*log 2) by ring,exp_neg]
        change (exp ((k:ℝ)*log 2))⁻¹ = _
        rw [exp_natCast_mul,exp_log (by norm_num)]
      rw [he, pow_add, show (2:ℝ)^2=4 by norm_num]
      unfold p
      ring
    simpa only [Function.comp_def, mul_zero] using
      (ht.const_mul (D/4)).congr (fun k ↦ (hEq k).symm)
  have hBound : ∀ᶠ k : ℕ in atTop,
      c ≤ p k * (C*exp (-d*sqrt (K k)) + D/(2:ℝ)^(k+2)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ), hδ.eventually_lt_const hε, hUpper] with k hk hδ₀ hU
    have hK₀ : 0 < K k := Nat.cast_pos.mpr (by omega)
    have hδpos : 0 < δ k := rpow_pos_of_pos hK₀ _
    have he : p k * (δ k)^4 = 1 := by
      unfold p δ
      rw [← rpow_natCast ((K k)^(-(5/6:ℝ))) 4,← rpow_mul hK₀.le,← rpow_add hK₀]
      norm_num
    have hL := (hLower k hk (δ k) hδpos hδ₀.le).trans (add_le_add hU (le_refl (D/(2:ℝ)^(k+2))))
    have hM := mul_le_mul_of_nonneg_left hL (show 0 ≤ p k from rpow_nonneg hK₀.le _)
    change p k*(c*(δ k)^4) ≤ _ at hM
    rwa [mul_left_comm (p k) c,he,mul_one] at hM
  have ht := hDecay₁.add hDecay₂
  have ht' : Tendsto (fun k ↦ p k * (C*exp (-d*sqrt (K k)) + D/(2:ℝ)^(k+2))) atTop (𝓝 0) := by
    simpa only [mul_add,add_zero] using ht
  exact hc.not_ge (ge_of_tendsto ht' hBound)


/-- The first rank window of the single-slab graph gives an explicit
counterexample to the parameter range of DV Proposition 7.4. -/
theorem not_airyBridgeFirstSlabActivePrefixCount_dv_seven_four :
    ¬ ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ k : ℕ, 1 ≤ k →
      parabolicAiryRankedPathLaw.real
        {f | sqrt (k:ℝ)*(k:ℝ)^((1:ℝ)-3*2/4) <
          (airyBridgeFirstSlabActivePrefixCount k ((k:ℝ)^(-(1/3:ℝ)-2/4)) f : ℝ)} ≤
        C*exp (-d*sqrt (k:ℝ)) := by
  rintro ⟨C,d,hC,hd,h⟩
  refine not_airyBridgeFirstSlabActivePrefixCount_gamma_two_exp_sqrt ⟨C,d,hC,hd,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : sqrt (k:ℝ)*(k:ℝ)^((1:ℝ)-3*2/4) = 1 := by
    rw [sqrt_eq_rpow,← rpow_add hk₀]
    norm_num
  have hh := h k hk
  rw [he, show -(1/3:ℝ)-2/4 = -(5/6:ℝ) by norm_num] at hh
  convert hh using 1
  congr 1
  ext f
  exact_mod_cast (Iff.rfl : 1 < airyBridgeFirstSlabActivePrefixCount k ((k:ℝ)^(-(5/6:ℝ))) f ↔ _)

/-- The counterexample also works when the deviation parameter is
restricted to positive integers. -/
theorem not_airyBridgeFirstSlabActivePrefixCount_dv_seven_four_nat :
    ¬ ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, 1 ≤ m →
      (m:ℝ) ≤ sqrt (k:ℝ) →
      parabolicAiryRankedPathLaw.real
        {f | (m:ℝ)*(k:ℝ)^((1:ℝ)-3*2/4) <
          (airyBridgeFirstSlabActivePrefixCount k ((k:ℝ)^(-(1/3:ℝ)-2/4)) f : ℝ)} ≤
        C*exp (-d*(m:ℝ)) := by
  rintro ⟨C,d,hC,hd,h⟩
  refine not_airyBridgeFirstSlabActivePrefixCount_dv_seven_four
    ⟨C*exp d,d,by positivity,hd,?_⟩
  intro k hk
  let m := ⌊sqrt (k:ℝ)⌋₊
  have hM : (m:ℝ) ≤ sqrt (k:ℝ) := Nat.floor_le (sqrt_nonneg _)
  have hm : 1 ≤ m := Nat.le_floor (by
    rw [Nat.cast_one,← sqrt_one]
    exact sqrt_le_sqrt (by exact_mod_cast hk))
  have h' := h k hk m hm hM
  have hExp : -d*(m:ℝ) ≤ d+(-d*sqrt (k:ℝ)) := by
    have hFloor : sqrt (k:ℝ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [mul_le_mul_of_nonneg_left hFloor.le hd.le]
  calc
    _ ≤ _ := (measureReal_mono (s₂ := {f | (m:ℝ)*(k:ℝ)^((1:ℝ)-3*2/4) <
        (airyBridgeFirstSlabActivePrefixCount k ((k:ℝ)^(-(1/3:ℝ)-2/4)) f : ℝ)}) (by
      intro f hf
      exact (mul_le_mul_of_nonneg_right hM (rpow_nonneg (Nat.cast_nonneg k) _)).trans_lt hf)).trans h'
    _ ≤ C*exp (d+(-d*sqrt (k:ℝ))) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hExp) hC.le
    _ = _ := by rw [exp_add,mul_assoc]

end HalfSpaceKPZ.Polymer
