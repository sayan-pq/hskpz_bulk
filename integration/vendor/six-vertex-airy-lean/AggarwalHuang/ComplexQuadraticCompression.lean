import Mathlib.Analysis.Complex.Basic

/-!
# Contractive straightening within the two quadratic steep sectors
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

def quadraticDescentCompression (θ : ℝ) (z : ℂ) : ℂ := ⟨θ*z.re,z.im⟩
def quadraticAscentCompression (θ : ℝ) (z : ℂ) : ℂ := ⟨z.re,θ*z.im⟩

theorem quadraticDescentCompression_norm_le {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (z : ℂ) :
    ‖quadraticDescentCompression θ z‖ ≤ ‖z‖ := by
  have hSq : θ^2 ≤ 1 := by nlinarith only [hθ.1,hθ.2]
  have h := mul_le_mul_of_nonneg_right hSq (sq_nonneg z.re)
  have hNorm : ‖quadraticDescentCompression θ z‖^2 ≤ ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [quadraticDescentCompression,Complex.normSq_apply]
    nlinarith only [h]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNorm

theorem quadraticAscentCompression_norm_le {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (z : ℂ) :
    ‖quadraticAscentCompression θ z‖ ≤ ‖z‖ := by
  have hSq : θ^2 ≤ 1 := by nlinarith only [hθ.1,hθ.2]
  have h := mul_le_mul_of_nonneg_right hSq (sq_nonneg z.im)
  have hNorm : ‖quadraticAscentCompression θ z‖^2 ≤ ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [quadraticAscentCompression,Complex.normSq_apply]
    nlinarith only [h]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNorm

theorem quadraticDescentCompression_re_sq_le {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (z : ℂ) :
    ((quadraticDescentCompression θ z)^2).re ≤ (z^2).re := by
  have hSq : θ^2 ≤ 1 := by nlinarith only [hθ.1,hθ.2]
  have h := mul_le_mul_of_nonneg_right hSq (sq_nonneg z.re)
  simp only [pow_two,Complex.mul_re,quadraticDescentCompression]
  nlinarith only [h]

theorem quadraticAscentCompression_re_sq_ge {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (z : ℂ) :
    (z^2).re ≤ ((quadraticAscentCompression θ z)^2).re := by
  have hSq : θ^2 ≤ 1 := by nlinarith only [hθ.1,hθ.2]
  have h := mul_le_mul_of_nonneg_right hSq (sq_nonneg z.im)
  simp only [pow_two,Complex.mul_re,quadraticAscentCompression]
  nlinarith only [h]

@[simp] theorem quadraticDescentCompression_one (z : ℂ) : quadraticDescentCompression 1 z = z := by
  apply Complex.ext <;> simp [quadraticDescentCompression]

@[simp] theorem quadraticAscentCompression_one (z : ℂ) : quadraticAscentCompression 1 z = z := by
  apply Complex.ext <;> simp [quadraticAscentCompression]

@[simp] theorem quadraticDescentCompression_zero (z : ℂ) :
    quadraticDescentCompression 0 z = (z.im:ℂ)*I := by
  apply Complex.ext <;> simp [quadraticDescentCompression]

@[simp] theorem quadraticAscentCompression_zero (z : ℂ) :
    quadraticAscentCompression 0 z = (z.re:ℂ) := by
  apply Complex.ext <;> simp [quadraticAscentCompression]

theorem continuous_quadraticDescentCompression (z : ℂ) : Continuous (fun θ : ℝ => quadraticDescentCompression θ z) := by
  have hEq (θ : ℝ) : quadraticDescentCompression θ z = ((θ*z.re:ℝ):ℂ)+(z.im:ℂ)*I := by
    apply Complex.ext <;> simp [quadraticDescentCompression]
  simp_rw [hEq]
  fun_prop

theorem continuous_quadraticAscentCompression (z : ℂ) : Continuous (fun θ : ℝ => quadraticAscentCompression θ z) := by
  have hEq (θ : ℝ) : quadraticAscentCompression θ z = (z.re:ℂ)+((θ*z.im:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [quadraticAscentCompression]
  simp_rw [hEq]
  fun_prop

end
end AggarwalHuang
