module

public import HalfSpaceKPZ.Probability.OrderedChaosMoment
public import HalfSpaceKPZ.Probability.SHEEndpointBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summable moment bounds for increments of the SHE series -/

noncomputable section

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

private theorem timeGapIntegral_le_mul_of_le {β ε T : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hε : 0 < ε) (hT : ε ≤ T)
    (n : ℕ) {d : ℝ} (hd : ε ≤ d) (hdT : d ≤ T) :
    timeGapIntegral β (List.replicate n (1/2)) d ≤
      (ε^(β-1) / T^(β-1)) * timeGapIntegral β (List.replicate n (1/2)) T := by
  have hd₀ := hε.trans_le hd
  have hT₀ := hε.trans_le hT
  let c := Real.Gamma (1/2) ^ n * Real.Gamma β / Real.Gamma ((n:ℝ)/2 + β)
  have hc : 0 ≤ c := by
    have hG₁ := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/2 by norm_num)
    have hG₂ := Real.Gamma_pos_of_pos hβ
    have hG₃ := Real.Gamma_pos_of_pos (show 0 < (n:ℝ)/2 + β by positivity)
    dsimp only [c]
    positivity
  rw [timeGapIntegral_replicate_half_eq hβ hd₀, timeGapIntegral_replicate_half_eq hβ hT₀]
  change d^((n:ℝ)/2 + β - 1) * c ≤ (ε^(β-1) / T^(β-1)) * (T^((n:ℝ)/2 + β - 1) * c)
  rw [show (n:ℝ)/2+β-1 = (n:ℝ)/2+(β-1) by ring, Real.rpow_add hd₀, Real.rpow_add hT₀]
  have hp₁ := Real.rpow_le_rpow hd₀.le hdT (show 0 ≤ (n:ℝ)/2 by positivity)
  have hp₂ := Real.rpow_le_rpow_of_nonpos hε hd (sub_nonpos.mpr hβ₁)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hp₁ hp₂ (Real.rpow_nonneg hd₀.le _) (Real.rpow_nonneg hT₀.le _)) hc).trans_eq ?_
  field_simp [ (Real.rpow_pos_of_pos hT₀ (β-1)).ne' ]

private theorem scaledFullChainKernel_two_le {ε d : ℝ} (hε : 0 < ε) (hd : ε ≤ d) (x y : ℝ) :
    scaledFullChainKernel 2 d x y ≤ (√(4*Real.pi*ε))⁻¹ := by
  have hd' := hε.trans_le hd
  have hp : 0 < 4*Real.pi*ε := by positivity
  have hmono : 4*Real.pi*ε ≤ 2*Real.pi*(2*d) := by
    calc
      _ ≤ 4*Real.pi*d := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  rw [scaledFullChainKernel, heatKernel_apply, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hd'.le]
  have hexp : Real.exp (-(y-x)^2 / (2*(2*d))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (mul_le_of_le_one_right (by positivity) hexp).trans
    (inv_anti₀ (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hmono))

private theorem sq_weightedChainProfile_uniform_le {q ε T : ℝ}
    (hβ : 0 < 2*q+1/2) (hβ₁ : 2*q+1/2 ≤ 1) (hε : 0 < ε)
    (n : ℕ) (a b : SpaceTime) (hba : ε ≤ b.2-a.2) (hT : b.2-a.2 ≤ T) :
    (∫ z, weightedChainProfile q n a b z ^ 2) ≤
      heatKernelSquareMass 4 ^ (n+1) * ((√(4*Real.pi*ε))⁻¹ * (ε^((2*q+1/2)-1) / T^((2*q+1/2)-1))) *
        timeGapIntegral (2*q+1/2) (List.replicate n (1/2)) T := by
  have hba' := hε.trans_le hba
  have hT' := hba'.trans_le hT
  rw [(integrable_sq_weightedChainProfile hβ n a b (sub_pos.mp hba')).2]
  have hs : 0 ≤ heatKernelSquareMass 4 ^ (n+1) := by unfold heatKernelSquareMass; positivity
  have hgap : 0 ≤ timeGapIntegral (2*q+1/2) (List.replicate n (1/2)) (b.2-a.2) := by
    rw [← (integrable_timeGapChain hβ n (sub_pos.mp hba')).2]
    exact integral_nonneg (timeGapChain_nonneg _ _ _ _)
  have h₁ := scaledFullChainKernel_two_le hε hba a.1 b.1
  have h₂ := timeGapIntegral_le_mul_of_le hβ hβ₁ hε (hba.trans hT) n hba hT
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul h₁ h₂ hgap (by positivity)).trans_eq (by ring)) hs

private theorem summable_sqrt_pow_mul_timeGapIntegral {β T A : ℝ} (hβ : 0 < β) (hT : 0 < T) (hA : 0 ≤ A) :
    Summable (fun n ↦ √(A^n * timeGapIntegral β (List.replicate n (1/2)) T)) := by
  let V (n : ℕ) := A^n * timeGapIntegral β (List.replicate n (1/2)) T
  have hV (n : ℕ) : 0 ≤ V n := by
    apply mul_nonneg (pow_nonneg hA n)
    rw [← sub_zero T, ← (integrable_timeGapChain hβ n (show (0:ℝ) < T from hT)).2]
    exact integral_nonneg (timeGapChain_nonneg _ _ _ _)
  have hS : Summable (fun n ↦ (2:ℝ)^n * V n) :=
    (summable_pow_mul_timeGapIntegral_replicate_half (2*A) (by positivity) hβ hT).congr fun n ↦ by
      rw [mul_pow, mul_assoc]
  have hGeo := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n ↦ Real.sqrt_nonneg (V n)) ?_ (hGeo.add hS)
  intro n
  let k := (2:ℝ)^n
  have hk : 0 < k := by dsimp only [k]; positivity
  have hk' : k * (1/2:ℝ)^n = 1 := by dsimp only [k]; rw [← mul_pow]; norm_num
  have hk₂ : (k * √(V n))^2 = k^2 * V n := by rw [mul_pow, Real.sq_sqrt (hV n)]
  apply le_of_mul_le_mul_left _ hk
  change k * √(V n) ≤ k * ((1/2:ℝ)^n + k * V n)
  rw [mul_add, hk', ← mul_assoc, ← pow_two, ← hk₂]
  nlinarith only [sq_nonneg (k * √(V n) - 1/2)]

/-- The weighted norms of every endpoint difference have a summable common
envelope on time intervals with duration in a fixed positive compact interval. -/
theorem exists_summable_norm_kernelChainTest_sub_le {p : ℝ → ℝ → ℝ → ℝ} {ε T q D : ℝ}
    (h : GaussianKernelBound p T) (hε : 0 < ε) (hεT : ε ≤ T)
    (hq : 0 < 2*q+1/2) (hq₁ : 2*q+1/2 ≤ 1) (hD : 0 ≤ D) :
    ∃ A : ℕ → ℝ, Summable A ∧ (∀ n, 0 ≤ A n) ∧ ∀ {C : ℝ}, 0 ≤ C → ∀ a b c : SpaceTime,
      (hab : a.2 < b.2) → (hac : a.2 < c.2) →
      ε ≤ b.2-a.2 → ε ≤ c.2-a.2 → b.2-a.2 ≤ T → c.2-a.2 ≤ T →
      TerminalIncrementBound p T C q b c →
      ∀ (h₁ : GaussianKernelBound p (b.2-a.2)) (h₂ : GaussianKernelBound p (c.2-a.2)) (n : ℕ),
        D^n * ‖kernelChainTest h₂ hac n - kernelChainTest h₁ hab n‖ ≤ C * A n := by
  let L := heatKernelSquareMass 4
  let V := (√(4*Real.pi*ε))⁻¹ * (ε^((2*q+1/2)-1) / T^((2*q+1/2)-1))
  let K := (D*(2*h.constant))^2 * L
  let I (n : ℕ) := timeGapIntegral (2*q+1/2) (List.replicate n (1/2)) T
  let A (n : ℕ) := √(4*L*V) * √(K^n * I n)
  have hL : 0 ≤ L := by dsimp only [L,heatKernelSquareMass]; positivity
  have hV : 0 ≤ V := by
    have hT := hε.trans_le hεT
    dsimp only [V]
    positivity
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hL
  have hA : Summable A := (summable_sqrt_pow_mul_timeGapIntegral hq (hε.trans_le hεT) hK).mul_left _
  refine ⟨A,hA,fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    fun {C} hC a b c hab hac hb₀ hc₀ hb hc hOne h₁ h₂ n ↦ ?_⟩
  have hIn := norm_sq_kernelChainTest_sub_le h hC hq a b c hab hac hb hc hOne n h₁ h₂
  have hB := sq_weightedChainProfile_uniform_le hq hq₁ hε n a b hb₀ hb
  have hC' := sq_weightedChainProfile_uniform_le hq hq₁ hε n a c hc₀ hc
  have hS := hIn.trans (mul_le_mul_of_nonneg_left (add_le_add hB hC') (by positivity))
  have hI : 0 ≤ I n := by
    rw [show I n = timeGapIntegral (2*q+1/2) (List.replicate n (1/2)) (T-0) by simp [I],
      ← (integrable_timeGapChain hq (n := n) (hε.trans_le hεT)).2]
    exact integral_nonneg (timeGapChain_nonneg _ _ _ _)
  apply (sq_le_sq₀ (by positivity) (by dsimp only [A]; positivity)).mp
  have hAn : A n ^ 2 = (4*L*V) * (K^n * I n) := by
    change (√(4*L*V) * √(K^n * I n))^2 = _
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [mul_pow (D^n), mul_pow C, hAn]
  refine (mul_le_mul_of_nonneg_left hS (sq_nonneg (D^n))).trans_eq ?_
  change (D^n)^2 * (2 * (C * (2*h.constant)^n)^2 * (L^(n+1) * V * I n + L^(n+1) * V * I n)) = _
  simp only [pow_succ L, K, mul_pow, ← pow_mul]
  ring

/-- The full infinite chaos sums satisfy the terminal increment estimate in
every even Lp space, uniformly when their time durations stay bounded away
from zero. -/
theorem exists_lp_sheChaosKernel_sub_le {p : ℝ → ℝ → ℝ → ℝ} {ε T q : ℝ}
    (h : GaussianKernelBound p T) (hε : 0 < ε) (hεT : ε ≤ T)
    (hq : 0 < 2*q+1/2) (hq₁ : 2*q+1/2 ≤ 1) (m : ℕ) (hm : m ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {C : ℝ}, 0 ≤ C → ∀ a b c : SpaceTime,
      (hab : a.2 < b.2) → (hac : a.2 < c.2) →
      ε ≤ b.2-a.2 → ε ≤ c.2-a.2 → b.2-a.2 ≤ T → c.2-a.2 ≤ T →
      TerminalIncrementBound p T C q b c →
      ∀ (h₁ : GaussianKernelBound p (b.2-a.2)) (h₂ : GaussianKernelBound p (c.2-a.2)),
      ∃ X : Lp ℝ ((2*m : ℕ) : ℝ≥0∞) whiteNoiseLaw,
        ⇑X =ᵐ[whiteNoiseLaw] ⇑(sheChaosKernel h₂ hac - sheChaosKernel h₁ hab) ∧ ‖X‖ ≤ B * C := by
  obtain ⟨D,hD,hLp⟩ := exists_lp_tsum_orderedWienerIntegral_le m hm
  obtain ⟨A,hA,hA₀,hNorm⟩ := exists_summable_norm_kernelChainTest_sub_le h hε hεT hq hq₁ (zero_le_one.trans hD)
  refine ⟨∑' n, A n, tsum_nonneg hA₀, fun {C} hC a b c hab hac hb₀ hc₀ hb hc hOne h₁ h₂ ↦ ?_⟩
  let g (n : ℕ) := kernelChainTest h₂ hac n - kernelChainTest h₁ hab n
  obtain ⟨X,hX,hXn⟩ := hLp g (fun n ↦ C * A n) (hA.mul_left C)
    (hNorm hC a b c hab hac hb₀ hc₀ hb hc hOne h₁ h₂)
  refine ⟨X, ?_, ?_⟩
  · rw [sheChaosKernel_eq_tsum h₂ hac, sheChaosKernel_eq_tsum h₁ hab,
      ← (summable_norm_sheChaosTerm h₂ hac).of_norm.tsum_sub (summable_norm_sheChaosTerm h₁ hab).of_norm]
    simpa only [g, map_sub, sheChaosTerm] using hX
  · rw [tsum_mul_left] at hXn
    exact hXn.trans_eq (mul_comm _ _)

end HalfSpaceKPZ
