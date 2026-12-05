module

public import HalfSpaceKPZ.Polymer.AiryHighRankConcentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Numerical scales in the DV bridge estimate -/

noncomputable section
public section

open Filter Real Set
open scoped Topology Nat

namespace HalfSpaceKPZ.Polymer

/-- A sufficiently large constant in the lower bound on gamma places the
rank above any fixed threshold and gives a squared-logarithm margin. -/
theorem exists_dv_bridge_log_scale (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 3 ≤ k → ∀ γ : ℝ,
      c*log (log (k:ℝ))/log (k:ℝ) ≤ γ → γ ≤ 2 →
        N ≤ k ∧ (log (k:ℝ))^2 ≤ (k:ℝ)^(γ/12) := by
  let M := max N 3
  let L := log (log (3:ℝ))
  have hlog3 : 1 < log (3:ℝ) := (lt_log_iff_exp_lt (by norm_num)).mpr exp_one_lt_three
  have hL : 0 < L := log_pos hlog3
  let c := max 24 (2*log (M:ℝ)/L+1)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num : (0:ℝ) < 24) (le_max_left _ _)
  refine ⟨c,hc,?_⟩
  intro k hk γ hγ hγ₂
  have hK : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hK₀ : (0:ℝ) < k := by linarith
  have hLog₁ : 1 < log (k:ℝ) := hlog3.trans_le (log_le_log (by norm_num) hK)
  have hLog := zero_lt_one.trans hLog₁
  have hLL : L ≤ log (log (k:ℝ)) :=
    log_le_log (zero_lt_one.trans hlog3) (log_le_log (by norm_num) hK)
  have hScale := (div_le_iff₀ hLog).mp hγ
  have hkN : N ≤ k := by
    by_contra! h
    have hkM : k ≤ M := h.le.trans (le_max_left _ _)
    have hM : log (k:ℝ) ≤ log (M:ℝ) := log_le_log hK₀ (by exact_mod_cast hkM)
    have hC : 2*log (M:ℝ) < c*L := by
      calc
        _ < 2*log (M:ℝ)+L := lt_add_of_pos_right _ hL
        _ = (2*log (M:ℝ)/L+1)*L := by field_simp
        _ ≤ c*L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le
    have h₁ := mul_le_mul_of_nonneg_left hLL hc.le
    have h₂ := mul_le_mul_of_nonneg_right hγ₂ hLog.le
    linarith only [hScale,hC,hM,h₁,h₂]
  refine ⟨hkN,?_⟩
  have h : 2*log (log (k:ℝ)) ≤ (γ/12)*log (k:ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left 24 (2*log (M:ℝ)/L+1))
      (hL.le.trans hLL)
    linarith only [hScale,h₁]
  rw [← exp_log hLog, ← exp_natCast_mul, Real.rpow_def_of_pos hK₀]
  apply exp_le_exp.mpr
  simpa only [Nat.cast_ofNat, log_exp, mul_comm (γ/12)] using h

/-- A polynomial factor in rank is absorbed by the exponential error
once the component scale is above the squared logarithm of the rank. -/
theorem eventually_dv_bridge_absorb_poly {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ A : ℝ, (log (k:ℝ))^2 ≤ A →
      C*(k:ℝ)^2*exp (-c*A) ≤ exp (-(c/2)*A) := by
  have hLog : Tendsto (fun k : ℕ ↦ log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C,
    hLog.eventually_ge_atTop (6/c), eventually_ge_atTop (1:ℕ)] with k hk hL hk₁
  intro A hA
  have hk₀ : (0:ℝ) < k := Nat.cast_pos.mpr (zero_lt_one.trans_le hk₁)
  have hln : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast hk₁)
  have h₁ : 6 ≤ c*log (k:ℝ) := (div_le_iff₀' hc).mp hL
  have h₂ : 6*log (k:ℝ) ≤ c*A := by
    calc
      _ ≤ (c*log (k:ℝ))*log (k:ℝ) := mul_le_mul_of_nonneg_right h₁ hln
      _ = c*(log (k:ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA hc.le
  calc
    _ ≤ (k:ℝ)*(k:ℝ)^2*exp (-c*A) := by gcongr
    _ = exp (3*log (k:ℝ)-c*A) := by
      rw [sub_eq_add_neg, exp_add, ← neg_mul]
      rw [show exp (3*log (k:ℝ)) = (k:ℝ)^3 from
        (exp_natCast_mul 3 (log (k:ℝ))).trans (by rw [exp_log hk₀])]
      ring
    _ ≤ _ := exp_le_exp.mpr (by linarith only [h₂])

/-- A fixed relative height leaves a macroscopic gap between the lower
wall at rank twice the block size and the cut anchor near five quarters. -/
theorem exists_dv_bridge_wall_level :
    ∃ lo g : ℝ, 0 < lo ∧ lo < airyClassicalRankConstant ∧ 0 < g ∧
      lo*(2:ℝ)^(2/3:ℝ)-airyClassicalRankConstant*(5/4:ℝ)^(2/3:ℝ) = g := by
  let x := (2:ℝ)^(2/3:ℝ)
  let y := (5/4:ℝ)^(2/3:ℝ)
  have hx : 0 < x := rpow_pos_of_pos (by norm_num) _
  have hy : 0 < y := rpow_pos_of_pos (by norm_num) _
  have he : y < x := rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  let κ := airyClassicalRankConstant
  have hκ : 0 < κ := airyClassicalRankConstant_pos
  let lo := κ*((x+y)/(2*x))
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hlo' : lo < κ := by
    apply mul_lt_of_lt_one_right hκ
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hGap : κ*y < lo*x := by
    have h : lo*x = κ*((x+y)/2) := by dsimp [lo]; field_simp
    rw [h]
    exact mul_lt_mul_of_pos_left (by linarith) hκ
  exact ⟨lo,lo*x-κ*y,hlo,hlo',sub_pos.mpr hGap,rfl⟩

/-- The lower-wall anchor margin dominates the allowance for its
parabolic interpolation and all endpoint lifts. -/
theorem eventually_dv_bridge_anchor_margin {g : ℝ} (hg : 0 < g) :
    ∀ᶠ k : ℕ in atTop, ∀ A : ℝ, (log (k:ℝ))^2 ≤ A → A ≤ (k:ℝ)^(1/6:ℝ) →
      1+A+2*(k:ℝ)^((2/3):ℝ)/A^4 ≤ g*(k:ℝ)^(2/3:ℝ) := by
  have hK : Tendsto (fun k : ℕ ↦ (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun k : ℕ ↦ (k:ℝ)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hK
  have hL := (tendsto_log_atTop.comp hK).eventually_ge_atTop (max 1 (4/g))
  filter_upwards [hL,hR.eventually_ge_atTop (4/g),eventually_ge_atTop (1:ℕ)] with k hL hR hk
  intro A hA₀ hA₁
  change max 1 (4/g) ≤ log (k:ℝ) at hL
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le h₁
  have hL₁ : 1 ≤ log (k:ℝ) := (le_max_left _ _).trans hL
  have hA : 1 ≤ A :=
    (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL₁ 2 :
      1 ≤ (log (k:ℝ))^2).trans hA₀
  have hAB : 4/g ≤ A^4 := by
    calc
      _ ≤ log (k:ℝ) := (le_max_right _ _).trans hL
      _ ≤ (log (k:ℝ))^2 := by
        simpa only [pow_one] using pow_le_pow_right₀ hL₁ (by norm_num : (1:ℕ) ≤ 2)
      _ ≤ A := hA₀
      _ ≤ A^4 := by simpa only [pow_one] using
        pow_le_pow_right₀ hA (by norm_num : (1:ℕ) ≤ 4)
  have hB : 2*(k:ℝ)^(1/6:ℝ) ≤ (g/2)*(k:ℝ)^(2/3:ℝ) := by
    calc
      _ ≤ ((g/2)*(k:ℝ)^(1/2:ℝ))*(k:ℝ)^(1/6:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hk₀.le _)
        have h := (div_le_iff₀' hg).mp hR
        linarith
      _ = _ := by rw [mul_assoc,← rpow_add hk₀]; congr 2; norm_num
  have hC : 2*(k:ℝ)^(2/3:ℝ)/A^4 ≤ (g/2)*(k:ℝ)^(2/3:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_le_iff₀' hg).mp hAB
    calc
      _ ≤ ((g/2)*A^4)*(k:ℝ)^(2/3:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [h]) (rpow_nonneg hk₀.le _)
      _ = _ := by ring
  have hD : 1+A ≤ 2*(k:ℝ)^(1/6:ℝ) := by
    linarith only [hA₁,one_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 1/6)]
  linarith only [hB,hC,hD]

/-- The anchor has rank at most five quarters of the observed block,
with enough space above it to find a wide cut. -/
theorem eventually_dv_bridge_anchor_rank :
    ∀ᶠ k : ℕ in atTop, ∀ A : ℝ, A ≤ (k:ℝ)^(1/6:ℝ) →
      ∀ n : ℕ, n+1 = 2*k →
        ∃ u : Fin (n+1), k-1+4*⌊A/4⌋₊ ≤ u.val ∧
          ((u.val+1:ℕ):ℝ) ≤ (5/4:ℝ)*(k:ℝ) := by
  have hK : Tendsto (fun k : ℕ ↦ (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun k : ℕ ↦ (k:ℝ)^(5/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/6)).comp hK
  filter_upwards [hR.eventually_ge_atTop 8,eventually_ge_atTop (8:ℕ)] with k hR hk
  intro A hA n hn
  have hKp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hK₈ : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hKr : (k:ℝ)^(1/6:ℝ) ≤ (k:ℝ)/8 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
    calc
      _ ≤ (k:ℝ)^(1/6:ℝ)*(k:ℝ)^(5/6:ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hKp,show (1/6:ℝ)+5/6 = 1 by norm_num,rpow_one]
  have hDiv : (k:ℝ)/8 ≤ ((k/4:ℕ):ℝ) := by
    have he := Nat.mod_add_div k 4
    have he' : ((k%4:ℕ):ℝ)+4*((k/4:ℕ):ℝ) = (k:ℝ) := by exact_mod_cast he
    have hh : ((k%4:ℕ):ℝ) < (4:ℝ) := by exact_mod_cast Nat.mod_lt k (by decide : 0 < 4)
    linarith only [he',hh,hK₈]
  have hf : 4*⌊A/4⌋₊ ≤ k/4 := by
    by_cases hA₀ : 0 ≤ A
    · have h := Nat.floor_le (show 0 ≤ A/4 by positivity)
      have he : (4:ℝ)*(⌊A/4⌋₊:ℝ) ≤ ((k/4:ℕ):ℝ) := by linarith [hA.trans (hKr.trans hDiv)]
      exact_mod_cast he
    · simp [Nat.floor_of_nonpos (by linarith : A/4 ≤ 0)]
  let u : Fin (n+1) := ⟨k+k/4-1, by have := Nat.div_le_self k 4; omega⟩
  refine ⟨u, ?_, ?_⟩
  · change k-1+4*⌊A/4⌋₊ ≤ k+k/4-1
    omega
  · have he : u.val+1 = k+k/4 := by dsimp only [u]; omega
    rw [he,Nat.cast_add]
    have h := Nat.div_mul_le_self k 4
    have h' : ((k/4:ℕ):ℝ)*4 ≤ (k:ℝ) := by exact_mod_cast h
    linarith

/-- The logarithmic rigidity threshold is covered by the squared-log
margin on the component scale. -/
theorem eventually_dv_bridge_log_rigidity (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ k : ℕ in atTop, B*log (2*(k:ℝ)+1) ≤ (log (k:ℝ))^2 := by
  have hLog : Tendsto (fun k : ℕ ↦ log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (2*B),eventually_ge_atTop (3:ℕ)] with k hLog hk
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hKp : (0:ℝ) < k := by linarith
  have hK : 2*(k:ℝ)+1 ≤ (k:ℝ)^2 := by nlinarith only [hk', sq_nonneg ((k:ℝ)-3)]
  calc
    _ ≤ B*log ((k:ℝ)^2) := mul_le_mul_of_nonneg_left (log_le_log (by positivity) hK) hB
    _ = (2*B)*log (k:ℝ) := by rw [log_pow]; push_cast; ring
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hLog (log_nonneg (by linarith))

/-- The interpolation lift uses a fraction of the deterministic
macroscopic gap left by the wall and anchor. -/
theorem dv_bridge_anchor_inequality {k n : ℕ} (hn : n+1 = 2*k) (hk : 0 < k)
    (u : Fin (n+1)) (hu : ((u.val+1:ℕ):ℝ) ≤ (5/4:ℝ)*(k:ℝ))
    {lo g A γ T : ℝ} (hlo : 0 ≤ lo)
    (hGap : lo*(2:ℝ)^(2/3:ℝ)-airyClassicalRankConstant*(5/4:ℝ)^(2/3:ℝ) = g)
    (hA : 0 ≤ A) (heA : A = (k:ℝ)^(γ/12)) (hT₀ : 0 ≤ T) (hT : T ≤ 1)
    (hMargin : 1+A+2*(k:ℝ)^(2/3:ℝ)/A^4 ≤ g*(k:ℝ)^(2/3:ℝ)) :
    -lo*((n+2:ℕ):ℝ)^(2/3:ℝ)+T^2+
        ((n+1-u.val:ℕ):ℝ)*((k:ℝ)^(-(1/3:ℝ)-γ/4)/A) ≤
      -(airyClassicalRankConstant*((u.val+1:ℕ):ℝ)^(2/3:ℝ))-A := by
  have hK : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hDiff : g*(k:ℝ)^(2/3:ℝ) ≤ lo*((n+2:ℕ):ℝ)^(2/3:ℝ) -
      airyClassicalRankConstant*((u.val+1:ℕ):ℝ)^(2/3:ℝ) := by
    have hr : 0 ≤ (2/3:ℝ) := by norm_num
    have hs : 2*(k:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show 2*k ≤ n+2 by omega)
    have hl := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hs hr) hlo
    have hh := mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hu hr)
      airyClassicalRankConstant_pos.le
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hK.le] at hl
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 5/4) hK.le] at hh
    rw [← hGap,sub_mul]
    linarith only [hl,hh]
  have hLift : ((n+1-u.val:ℕ):ℝ)*((k:ℝ)^(-(1/3:ℝ)-γ/4)/A) ≤
      2*(k:ℝ)^(2/3:ℝ)/A^4 := by
    have hN : ((n+1-u.val:ℕ):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show n+1-u.val ≤ 2*k by omega)
    calc
      _ ≤ (2*(k:ℝ))*((k:ℝ)^(-(1/3:ℝ)-γ/4)/A) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by
        have hPow : ((k:ℝ)^(γ/12))^4 = (k:ℝ)^(γ/3) := by
          rw [← rpow_mul_natCast hK.le]
          congr 1
          push_cast
          ring
        rw [heA,hPow,← rpow_sub hK,mul_div_assoc,← rpow_sub hK]
        nth_rw 1 [← rpow_one (k:ℝ)]
        rw [mul_assoc,← rpow_add hK]
        congr 2
        ring
  have hT₂ : T^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hT₀ hT 2
  linarith only [hMargin,hDiff,hLift,hT₂]

end HalfSpaceKPZ.Polymer
