module

public import HalfSpaceKPZ.Heat.Boundary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform deterministic Robin derivatives away from zero time -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- The derivative of the real extension at any terminal position. -/
theorem hasDerivAt_robinHeatKernelAtReal (α : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ≥0) (y : ℝ) :
    HasDerivAt (robinHeatKernelAtReal α t x)
      (-( (y-x)/(t:ℝ)) * heatKernel t (y-x) - ((y+x)/(t:ℝ)) * heatKernel t (y+x) -
        2*(α-1/2) * ((α-1/2)*robinCorrection (α-1/2) t (x+y)-heatKernel t (x+y))) y := by
  have h₁ := (hasDerivAt_heatKernel t (y-x)).comp y ((hasDerivAt_id y).sub_const (x:ℝ))
  have h₂ := (hasDerivAt_heatKernel t (y+x)).comp y ((hasDerivAt_id y).add_const (x:ℝ))
  have hR := ((hasDerivAt_robinCorrection (α-1/2) ht ((x:ℝ)+y)).comp y
    ((hasDerivAt_id y).const_add (x:ℝ))).const_mul (2*(α-1/2))
  convert (h₁.add h₂).sub hR using 1
  · funext z
    rfl
  · simp only [mul_one]
    ring

private theorem heatKernel_add_le_mul_heatKernel_window {δ T R : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) {t : ℝ≥0} (ht₁ : δ ≤ (t:ℝ)) (ht₂ : (t:ℝ) ≤ T)
    {z : ℝ} (hz : |z| ≤ R) (w : ℝ) :
    heatKernel t (z+w) ≤ (√(2*Real.pi*(2*T))) * (√(2*Real.pi*δ))⁻¹ *
      Real.exp (R^2/(2*δ)) * heatKernel (2*T).toNNReal w := by
  have hT : 0 < T := hδ.trans_le hδT
  have ht : 0 < (t:ℝ) := hδ.trans_le ht₁
  have hP : (√(2*Real.pi*(t:ℝ)))⁻¹ ≤ (√(2*Real.pi*δ))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left ht₁ (by positivity)))
  have hSq : z^2 ≤ R^2 := (sq_abs z) ▸ pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hSq' : w^2/2-z^2 ≤ (z+w)^2 := by nlinarith only [sq_nonneg (w+2*z)]
  have hE : -(z+w)^2/(2*(t:ℝ)) ≤ R^2/(2*δ) - w^2/(2*(2*T)) := by
    have h₁ := div_le_div_of_nonneg_left (sq_nonneg w) (show 0 < 4*(t:ℝ) by positivity)
      (mul_le_mul_of_nonneg_left ht₂ (by norm_num : (0:ℝ) ≤ 4))
    have h₂ := div_le_div_of_nonneg_left (sq_nonneg z) (show 0 < 2*δ by positivity)
      (mul_le_mul_of_nonneg_left ht₁ (by norm_num : (0:ℝ) ≤ 2))
    have h₃ := div_le_div_of_nonneg_right hSq (show 0 ≤ 2*δ by positivity)
    have h₄ := div_le_div_of_nonneg_right hSq' (show 0 ≤ 2*(t:ℝ) by positivity)
    rw [sub_div, div_div, show 2*(2*(t:ℝ)) = 4*(t:ℝ) by ring] at h₄
    rw [neg_div, show 2*(2*T) = 4*T by ring]
    linarith only [h₁,h₂,h₃,h₄]
  rw [heatKernel_apply,heatKernel_apply, Real.coe_toNNReal _ (by positivity : 0 ≤ 2*T)]
  have hExp := Real.exp_le_exp.mpr hE
  rw [sub_eq_add_neg, Real.exp_add, ← neg_div] at hExp
  refine (mul_le_mul hP hExp (Real.exp_nonneg _) (by positivity)).trans_eq ?_
  have hR : √(2*Real.pi*(2*T)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- The terminal Robin derivative is bounded uniformly on compact spatial
windows and positive time windows. -/
theorem exists_bound_deriv_robinHeatKernelAtReal (α : ℝ) {δ T R : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t x : ℝ≥0) (y : ℝ), δ ≤ (t:ℝ) → (t:ℝ) ≤ T →
      (x:ℝ) ≤ R → |y| ≤ 1 → ‖deriv (robinHeatKernelAtReal α t x) y‖ ≤ C := by
  let a := α-1/2
  let P := (√(2*Real.pi*δ))⁻¹
  let Q := (√(2*Real.pi*(2*T))) * P * Real.exp ((R+1)^2/(2*δ))
  let F (w : ℝ) := Real.exp (-a*w)*heatKernel (2*T).toNNReal w
  let D := Q * ∫ w in Ioi (0:ℝ), F w
  let C := 2*((R+1)/δ*P)+2*|a| * (|a| * D+P)
  have hT : 0 < T := hδ.trans_le hδT
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hF (w : ℝ) : 0 ≤ F w := mul_nonneg (Real.exp_nonneg _) (heatKernel_nonneg _ _)
  have hD : 0 ≤ D := mul_nonneg hQ (integral_nonneg hF)
  refine ⟨C,by dsimp only [C]; positivity,fun t x y h₁ h₂ hx hy ↦ ?_⟩
  have ht : 0 < (t:ℝ) := hδ.trans_le h₁
  have ht' : t ≠ 0 := by exact_mod_cast ht.ne'
  have hz₁ : |y-x| ≤ R+1 := (abs_sub y (x:ℝ)).trans (by rw [abs_of_nonneg x.coe_nonneg]; linarith)
  have hz₂ : |y+x| ≤ R+1 := (abs_add_le y (x:ℝ)).trans (by rw [abs_of_nonneg x.coe_nonneg]; linarith)
  have hB (z : ℝ) : heatKernel t z ≤ P := heatKernel_le_inv_sqrt_of_time_ge hδ h₁ z
  have hC (z : ℝ) (hz : |z| ≤ R+1) : 0 ≤ robinCorrection a t z ∧ robinCorrection a t z ≤ D := by
    refine ⟨integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (heatKernel_nonneg _ _),?_⟩
    unfold robinCorrection
    rw [show D = ∫ w in Ioi (0:ℝ), Q * F w by rw [integral_const_mul]]
    apply integral_mono (integrable_robin_correction ht' a z).integrableOn
      (((integrable_robin_correction (Real.toNNReal_pos.mpr (by positivity : 0 < 2*T)).ne' a 0).congr
        (ae_of_all _ fun w ↦ by simp [F])).const_mul Q).integrableOn
    intro w
    have h := heatKernel_add_le_mul_heatKernel_window hδ hδT h₁ h₂ hz w
    exact (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq (mul_left_comm _ _ _)
  have hBD (z : ℝ) (hz : |z| ≤ R+1) : ‖z/(t:ℝ)*heatKernel t z‖ ≤ (R+1)/δ*P := by
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg ht.le,abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul ((div_le_div_of_nonneg_left (abs_nonneg _) hδ h₁).trans
      (div_le_div_of_nonneg_right hz hδ.le)) (hB z) (heatKernel_nonneg _ _) (by positivity)
  have hE : ‖a*robinCorrection a t (x+y)-heatKernel t (x+y)‖ ≤ |a| * D+P := by
    have hz : |(x:ℝ)+y| ≤ R+1 := by rwa [add_comm]
    have hh := hC ((x:ℝ)+y) hz
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_eq_abs a, Real.norm_of_nonneg hh.1]
      exact mul_le_mul_of_nonneg_left hh.2 (abs_nonneg _)
    · rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact hB _
  rw [(hasDerivAt_robinHeatKernelAtReal α ht' x y).deriv]
  change ‖-((y-x)/(t:ℝ))*heatKernel t (y-x) - ((y+x)/(t:ℝ))*heatKernel t (y+x) -
    2*a*(a*robinCorrection a t (x+y)-heatKernel t (x+y))‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [neg_mul,norm_neg,two_mul]
    exact add_le_add (hBD _ hz₁) (hBD _ hz₂)
  · rw [norm_mul, norm_mul, Real.norm_eq_abs a, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hE (by positivity)

end HalfSpaceKPZ
