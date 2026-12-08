import AggarwalHuang.CurvatureMeshRounding
import Mathlib.MeasureTheory.Measure.Real

/-!
# The finite union bound for local curvature approximations
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

theorem eventually_exp_sqrt_log_le_rpow {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (Real.log (n:ℝ))) ≤ (n:ℝ)^p := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually_gt_atTop (p⁻¹^2+1),eventually_ge_atTop 1] with n hL hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hℓ : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hS := Real.sq_sqrt hℓ
  have hS₀ := Real.sqrt_nonneg (Real.log (n:ℝ))
  have hInv : p⁻¹ ≤ Real.sqrt (Real.log (n:ℝ)) := by
    change p⁻¹^2+1 < Real.log (n:ℝ) at hL
    nlinarith only [hS,hL,hS₀,inv_pos.mpr hp]
  have hCoeff : 1 ≤ p*Real.sqrt (Real.log (n:ℝ)) := by
    simpa only [mul_inv_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_left hInv hp.le
  have hMul := mul_le_mul_of_nonneg_right hCoeff hS₀
  rw [one_mul, mul_assoc,← pow_two,hS] at hMul
  rw [Real.rpow_def_of_pos hn₀,Real.exp_le_exp]
  simpa only [mul_comm] using hMul

theorem eventually_curvatureMeshCount_le (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, curvatureMeshCount A n+1 ≤ n := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hExp := eventually_exp_sqrt_log_le_rpow (p := 1/2) (by norm_num)
  filter_upwards [hExp,hN.eventually_gt_atTop ((A+2)^2+4)] with n hn hLarge
  have hn₀ : 0 < (n:ℝ) := by nlinarith only [hLarge,sq_nonneg (A+2)]
  have hS := Real.sq_sqrt hn₀.le
  have hS₀ := Real.sqrt_nonneg (n:ℝ)
  have hRoot : A+2 ≤ Real.sqrt (n:ℝ) := by nlinarith only [hS,hS₀,hLarge,hA]
  have hE : (curvatureMeshScale n)⁻¹ ≤ Real.sqrt (n:ℝ) := by
    simpa only [curvatureMeshScale,Real.exp_neg,inv_inv,Real.sqrt_eq_rpow] using hn
  have hCeil : (curvatureMeshCount A n:ℝ) < A/curvatureMeshScale n+1 :=
    Nat.ceil_lt_add_one (div_nonneg hA.le (curvatureMeshScale_pos n).le)
  have hM : (curvatureMeshCount A n:ℝ)+1 ≤ (n:ℝ) := by
    have hProd := mul_le_mul_of_nonneg_left hE hA.le
    rw [← div_eq_mul_inv] at hProd
    have hMul := mul_le_mul_of_nonneg_right hRoot hS₀
    have hRoot₁ : 1 ≤ Real.sqrt (n:ℝ) := by linarith only [hRoot,hA]
    nlinarith only [hCeil,hProd,hMul,hRoot₁,hS]
  exact_mod_cast hM

def curvatureLocalApproximationEvent {Ω : Type*} (X : Ω → ℝ → ℝ) (A δ : ℝ)
    (n : ℕ) (s₀ : ℝ) : Set Ω :=
  {ω | ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
    ∀ s ∈ Icc (-A/2) (A/2), |s-s₀| ≤ curvatureMeshScale n →
      |f s-X ω s| < (n:ℝ)^(-(13/15:ℝ)) ∧
      |deriv (deriv f) s+Real.sqrt 2| ≤ δ^(1/6:ℝ)+(Real.log (n:ℝ))^(-(1/3:ℝ))}

def curvatureGlobalApproximationEvent {Ω : Type*} (X : Ω → ℝ → ℝ) (A δ : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
    ∀ s ∈ Icc (-A/2) (A/2), |g s-X ω s| < (n:ℝ)^(-(13/15:ℝ)) ∧
      |deriv (deriv g) s+Real.sqrt 2| ≤ δ^(1/8:ℝ)+(Real.log (n:ℝ))^(-(1/4:ℝ))}

theorem exists_curvatureLocalProbability_budget :
    ∃ δ₀ > 0, ∀ A > 0, ∀ δ ∈ Ioo (0:ℝ) δ₀, ∀ᶠ n : ℕ in atTop,
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ μ : Measure Ω, ∀ X : Ω → ℝ → ℝ,
        (∀ s₀ ∈ Icc (-A/2) (A/2),
          μ (curvatureLocalApproximationEvent X A δ n s₀)ᶜ ≤
            ENNReal.ofReal ((n:ℝ)^(-(15:ℝ)))) →
        μ (curvatureGlobalApproximationEvent X A δ n)ᶜ ≤
          ENNReal.ofReal ((n:ℝ)^(-(10:ℝ))) := by
  classical
  obtain ⟨δ₀,hδ₀,hGlue⟩ := exists_global_curvatureApproximation_of_mesh
  refine ⟨δ₀,hδ₀,fun A hA δ hδ => ?_⟩
  filter_upwards [hGlue A hA δ hδ,eventually_curvatureMeshCount_le A hA,
    eventually_ge_atTop 1] with n hn hCount hnOne
  intro Ω _ μ X hLocal
  let M := curvatureMeshCount A n
  let s₀ (i : Fin (M+1)) := -A/2+(i.val:ℝ)*curvatureMeshWidth A n
  let E (i : Fin (M+1)) := (curvatureLocalApproximationEvent X A δ n (s₀ i))ᶜ
  have hIncl : (curvatureGlobalApproximationEvent X A δ n)ᶜ ⊆ ⋃ i : Fin (M+1), E i := by
    intro ω hω
    by_contra hFail
    have hE (i : Fin (M+1)) : ω ∈ curvatureLocalApproximationEvent X A δ n (s₀ i) := by
      by_contra h
      exact hFail (mem_iUnion.mpr ⟨i,h⟩)
    exact hω (hn (X ω) hE)
  have hEach (i : Fin (M+1)) : μ (E i) ≤ ENNReal.ofReal ((n:ℝ)^(-(15:ℝ))) :=
    hLocal (s₀ i) (curvatureMeshCenter_mem hA n i)
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hnOne
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn₁
  calc
    μ (curvatureGlobalApproximationEvent X A δ n)ᶜ ≤ ∑ i : Fin (M+1), μ (E i) :=
      (measure_mono hIncl).trans (measure_iUnion_fintype_le μ E)
    _ ≤ (M+1:ℕ)*ENNReal.ofReal ((n:ℝ)^(-(15:ℝ))) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
    _ ≤ (n:ℕ)*ENNReal.ofReal ((n:ℝ)^(-(15:ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) zero_le
    _ = ENNReal.ofReal ((n:ℝ)^(-(14:ℝ))) := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn₀]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))

end

end AggarwalHuang
