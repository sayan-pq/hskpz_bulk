module

public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Trigonometric

/-! # A real probability law cannot absorb a nonzero independent shift -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory Topology

namespace HalfSpaceKPZ

private theorem ae_cos_eq_one_of_charFun_eq_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (t : ℝ) (h : charFun ν t = 1) : ∀ᵐ x ∂ν, Real.cos (t*x) = 1 := by
  let f (x : ℝ) := Complex.exp ((t*x:ℝ)*Complex.I)
  have hF : Integrable f ν := (integrable_const (1:ℝ)).mono (by fun_prop)
    (ae_of_all _ fun x ↦ by
      have hNorm : ‖f x‖ = 1 := Complex.norm_exp_ofReal_mul_I (t*x)
      rw [hNorm,norm_one])
  have hCos : Integrable (fun x : ℝ ↦ Real.cos (t*x)) ν :=
    (integrable_const (1:ℝ)).mono (by fun_prop)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t*x))
  have hInt : (∫ x, Real.cos (t*x) ∂ν) = 1 := by
    change (∫ x, f x ∂ν) = 1 at h
    rw [← show (∫ x, (f x).re ∂ν) = ∫ x, Real.cos (t*x) ∂ν by
      congr with x
      exact Complex.exp_ofReal_mul_I_re (t*x)]
    simpa [h] using integral_re hF
  have hZero : (∫ x, (1-Real.cos (t*x)) ∂ν) = 0 := by
    rw [integral_sub (integrable_const _) hCos,hInt]
    simp
  have hNonneg : 0 ≤ᵐ[ν] fun x ↦ 1-Real.cos (t*x) :=
    ae_of_all _ fun x ↦ sub_nonneg.mpr (Real.cos_le_one _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hNonneg ((integrable_const _).sub hCos)).mp hZero] with x hx
  exact (sub_eq_zero.mp hx).symm

/-- If convolution by a probability measure fixes a probability measure
on the real line, the convolving law is the point mass at zero. -/
theorem eq_dirac_zero_of_convolution_fix (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ∗ ν = μ) : ν = Measure.dirac 0 := by
  have h₀ : charFun μ 0 = 1 := by simp [charFun_zero]
  have hOpen : IsOpen {t : ℝ | charFun μ t ≠ 0} :=
    (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage continuous_charFun
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hOpen 0 (by simp [h₀])
  let t (n : ℕ) := (r/2)/((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hNonzero (n : ℕ) : charFun μ (t n) ≠ 0 := by
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (ht n)]
    exact (div_le_self (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) n]) :
      t n ≤ r/2).trans_lt (by linarith)
  have hFixed (n : ℕ) : charFun ν (t n) = 1 := by
    have hrw := charFun_conv (μ := μ) (ν := ν) (t n)
    rw [h] at hrw
    exact mul_left_cancel₀ (hNonzero n) (hrw.symm.trans (mul_one _).symm)
  have hAll : ∀ᵐ x ∂ν, ∀ n, Real.cos (t n*x) = 1 :=
    ae_all_iff.mpr fun n ↦ ae_cos_eq_one_of_charFun_eq_one ν _ (hFixed n)
  have hZero : (id : ℝ → ℝ) =ᵐ[ν] fun _ ↦ 0 := by
    filter_upwards [hAll] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ((r/2)*|x|/(2*Real.pi))
    have hp : 0 < 2*Real.pi := by positivity
    have hSmall : |t n*x| < 2*Real.pi := by
      rw [abs_mul,abs_of_pos (ht n)]
      unfold t
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      have hN := (div_lt_iff₀ hp).mp hn
      nlinarith only [hN,hp]
    have hCenter : t n*x = 0 := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hSmall).1
      (abs_lt.mp hSmall).2).mp (hx n)
    exact (mul_eq_zero.mp hCenter).resolve_left (ht n).ne'
  calc
    ν = ν.map id := (Measure.map_id (μ := ν)).symm
    _ = ν.map (fun _ ↦ 0) := Measure.map_congr hZero
    _ = Measure.dirac 0 := by simp [Measure.map_const]

end HalfSpaceKPZ
