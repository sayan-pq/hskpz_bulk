module

public import HalfSpaceKPZ.Probability.SHEContinuousVersions
public import HalfSpaceKPZ.Probability.SHEMildIntegrand
import HalfSpaceKPZ.Probability.BridgeMomentBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Gaussian decay of the SHE's one-point L² norms -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- On a positive time window the Gaussian spatial bound dominates an
exponential of any fixed slope in the spatial displacement. -/
theorem exists_norm_sheChaosKernel_le_exp_neg_displacement
    {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : SpaceTime) (hab : a.2 < b.2),
      ε ≤ b.2-a.2 → b.2-a.2 ≤ T →
      ‖sheChaosKernel (H (b.2-a.2)) hab‖ ≤ C * Real.exp (-L*|b.1-a.1|) := by
  let M := sheKernelEnvelope (H T).constant T
  let G := (√(2*Real.pi*ε))⁻¹
  let C := M * G * Real.exp (T*L^2/2)
  have hM : 0 ≤ M := add_nonneg (H T).constant_nonneg
    (tsum_nonneg fun _ ↦ chaosEnvelope_nonneg _ _ _)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨C,mul_nonneg (mul_nonneg hM hG) (Real.exp_nonneg _),fun a b hab h₁ h₂ ↦ ?_⟩
  let d := b.2-a.2
  let z := b.1-a.1
  let h := (H T).of_le h₂
  have hd : 0 < d := sub_pos.mpr hab
  rw [sheChaosKernel_congr_bound (h' := h) hab]
  refine (norm_sheChaosKernel_le h hab).trans ?_
  have hComp : sheKernelEnvelope h.constant d ≤ M :=
    sheKernelEnvelope_mono_time (H T).constant hd h₂
  refine (mul_le_mul_of_nonneg_right hComp (heatKernel_nonneg _ _)).trans ?_
  have hT : 0 < T := hε.trans_le hεT
  have hz : -z^2/(2*d) ≤ T*L^2/2 - L*|z| := by
    have h₃ : -z^2/(2*d) ≤ -z^2/(2*T) := by
      simp only [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg z) (by positivity)
        (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    refine h₃.trans ?_
    apply (div_le_iff₀ (by positivity : 0 < 2*T)).mpr
    nlinarith only [sq_nonneg (|z|-T*L), sq_abs z]
  have hBase := heatKernel_le_inv_sqrt_of_time_ge hε
    (show ε ≤ (d.toNNReal:ℝ) by rwa [Real.coe_toNNReal _ hd.le]) 0
  rw [heatKernel_apply, zero_pow (by decide : (2:ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one,
    Real.coe_toNNReal _ hd.le] at hBase
  change M * heatKernel d.toNNReal z ≤ _
  rw [heatKernel_apply, Real.coe_toNNReal _ hd.le]
  have hExp := Real.exp_le_exp.mpr hz
  rw [sub_eq_add_neg, Real.exp_add, ← neg_mul] at hExp
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hBase hExp
    (Real.exp_nonneg _) hG) hM).trans_eq (by dsimp only [C]; ring)

end HalfSpaceKPZ
