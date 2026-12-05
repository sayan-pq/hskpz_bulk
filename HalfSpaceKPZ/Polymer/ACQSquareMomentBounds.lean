module

public import HalfSpaceKPZ.Polymer.WhittakerGammaDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Absolute integrability of the square spectral moments -/

public section

open Set MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- A polynomial majorant times a two-sided exponential decay is integrable. -/
theorem integrable_one_add_abs_pow_mul_exp_neg_abs (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ (1+|x|)^k*exp (-b*|x|)) := by
  let f (x : ℝ) := (1+|x|)^k*exp (-b*|x|)
  have hEven : ∀ x, f (-x) = f x := by intro x; simp [f]
  have hPow (k : ℕ) : IntegrableOn (fun x : ℝ ↦ x^k*exp (-b*x)) (Ioi 0) := by
    simpa only [rpow_natCast,rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k:ℝ)) (p := 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos hb)
  have hD := ((hPow 0).add (hPow k)).const_mul ((2:ℝ)^k)
  have hD' : IntegrableOn (fun x : ℝ ↦ (2:ℝ)^k*(1+x^k)*exp (-b*x)) (Ioi 0) := by
    apply hD.congr
    apply ae_of_all
    intro x
    simp only [Pi.add_apply,pow_zero,one_mul]
    ring
  have hRight : IntegrableOn f (Ioi 0) := by
    refine hD'.mono' (Measurable.aestronglyMeasurable (show Measurable f by unfold f; fun_prop)) ?_
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply ae_of_all
    intro x hx
    have hp := mem_Ioi.mp hx
    rw [Real.norm_of_nonneg (by unfold f; positivity)]
    unfold f
    rw [abs_of_pos hp]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    by_cases h : x ≤ 1
    · calc
        (1+x)^k ≤ (2:ℝ)^k := by apply pow_le_pow_left₀ (by positivity); linarith
        _ ≤ (2:ℝ)^k*(1+x^k) := by calc
          _ = (2:ℝ)^k*1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hp.le _)) (by positivity)
    · calc
        (1+x)^k ≤ (2*x)^k := by apply pow_le_pow_left₀ (by positivity); linarith
        _ = (2:ℝ)^k*x^k := mul_pow _ _ _
        _ ≤ (2:ℝ)^k*(1+x^k) := by gcongr; linarith
  rw [← integrableOn_univ,← Iio_union_Ici (a := (0:ℝ)),integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,hRight⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def,f,neg_preimage,neg_Iio] using hRight

/-- A scalar weight from the homogeneous square Sklyanin transform. -/
@[expose] noncomputable def squareSklyaninMomentWeight (n : ℕ) (θ r x : ℝ) : ℂ :=
  Complex.exp (-(log r:ℂ)*(1+(x:ℂ)*Complex.I))*
    (Complex.Gamma (1+(x:ℂ)*Complex.I)*
      Complex.Gamma (((2*θ+1:ℝ):ℂ)+(x:ℂ)*Complex.I))^(n+1)

end HalfSpaceKPZ.Polymer
