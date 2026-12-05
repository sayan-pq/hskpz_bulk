module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedPartitionInvariance
public import HalfSpaceKPZ.Polymer.OConnellYorSpatialInterpolation

/-! # A common ranked O’Connell–Yor strip for all source and target times -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The physical clock of one fixed lattice pin in the diffusive chart. -/
@[expose] def oyFixedPinClock (N : ℕ) (b : ℤ) (x : ℝ) : ℝ :=
  ((N:ℝ)^2-(b:ℝ)+√(N:ℝ)*x)/(N:ℝ)

/-- The actual Wick partition at fixed lattice lines, how its duration
is normalized by the rescaled Poisson transition mass. -/
@[expose] def oyFixedPinWickTest (N b k : ℕ) (s t : ℝ) : Lp ℝ 2 whiteNoiseLaw :=
  (√(N:ℝ)*oyPoissonAtom ((N:ℝ)*(t-s)).toNNReal k) •
    oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N) b k s t

/-- The actual exponent lines for the common fixed-pin strip, with
the terminal line given index zero. -/
@[expose] def oyFixedPinExponentLines (N b : ℕ) (ω : NoiseTests → ℝ) (i : ℕ) : C(ℝ,ℝ) :=
  oyDiffusiveTemperature N •
    oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (b+i)

theorem oyFixedPinExponentLines_zero (N b : ℕ) (ω : NoiseTests → ℝ) (i : ℕ) :
    oyFixedPinExponentLines N b ω i 0 = 0 := by
  simp only [oyFixedPinExponentLines,smul_apply,smul_eq_mul,oyBrownianLines,
    twoSidedBrownianPath_zero,mul_zero]

theorem oyFixedPinWickTest_ae_normalized {N : ℕ} (hN : 0 < N) (b k : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ⇑(oyFixedPinWickTest N b k s t) =ᵐ[whiteNoiseLaw] fun ω ↦
      (√(N:ℝ)*(N:ℝ)^k)*exp (-((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*(t-s))*
        oyPartition 1 (oyFixedPinExponentLines N b ω) 0 k s t := by
  let β := oyDiffusiveTemperature N
  let S := √(N:ℝ)*oyPoissonAtom ((N:ℝ)*(t-s)).toNNReal k
  let X := oyRescaledWickPartitionL2 N β b k s t
  filter_upwards [Lp.coeFn_smul S X,ae_oyRescaledWickPartitionL2_eq_normalized hN β b k hs hst] with ω hS hX
  change (S • X : Lp ℝ 2 whiteNoiseLaw) ω = _
  rw [hS,Pi.smul_apply,smul_eq_mul,hX]
  let f := oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))
  have hP : oyPartition 1 (oyFixedPinExponentLines N b ω) 0 k s t = oyPartition β f b k s t := by
    calc
      _ = oyPartition β (fun i ↦ f (b+i)) 0 k s t := by
        apply oyPartition_eq_of_eqOn_exponents 1 β _ _ 0 k
        intro i _ _ u
        simp only [oyFixedPinExponentLines,smul_apply,smul_eq_mul,one_mul,β,f]
      _ = _ := by simpa only [Nat.add_zero] using oyPartition_shiftLines β f b 0 k s t
  rw [hP]
  have hdt : 0 < t-s := sub_pos.mpr hst
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold S
  rw [show oyPoissonAtom ((N:ℝ)*(t-s)).toNNReal (k:ℤ) =
      exp (-((N:ℝ)*(t-s)))*((N:ℝ)*(t-s))^k/(k.factorial:ℝ) from by
        rw [oyPoissonAtom_natCast,poissonMeasure_real_singleton,
          Real.coe_toNNReal _ (mul_nonneg hN'.le hdt.le)]]
  rw [show -((N:ℝ)+β^2/2)*(t-s) = -((N:ℝ)*(t-s))-(t-s)*β^2/2 by ring,
    exp_sub,mul_pow]
  field_simp
  ring

/-- On the actual common white-noise space, fixed-pin normalized OY
height increments are exactly increments of ranked-curve partitions,
with the expected deterministic linear correction. -/
theorem ae_oyFixedPinWickTest_logIncrement_ranked {N : ℕ} (hN : 0 < N) (b k : ℕ)
    {a s y z : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hsy : s < y) (hyz : y ≤ z) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      log (oyFixedPinWickTest N b k (a+s) (a+z) ω)-log (oyFixedPinWickTest N b k (a+s) (a+y) ω) =
        let f := oyFiniteLineExtension (oyRankedRestartedRow k (oyFixedPinExponentLines N b ω) ha)
        log (oyPartition 1 f 0 k s z)-log (oyPartition 1 f 0 k s y) -
          ((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*(z-y) := by
  have hs₀ : 0 ≤ a+s := add_nonneg ha.le hs
  have hY : a+s < a+y := add_lt_add_right hsy a
  have hZ : a+s < a+z := add_lt_add_right (hsy.trans_le hyz) a
  filter_upwards [oyFixedPinWickTest_ae_normalized hN b k hs₀ hY,
    oyFixedPinWickTest_ae_normalized hN b k hs₀ hZ] with ω h₁ h₂
  rw [h₁,h₂]
  have hC : 0 < √(N:ℝ)*(N:ℝ)^k :=
    mul_pos (sqrt_pos.mpr (by exact_mod_cast hN)) (pow_pos (by exact_mod_cast hN) _)
  have hP₁ := oyPartition_pos 1 (oyFixedPinExponentLines N b ω) 0 k hY
  have hP₂ := oyPartition_pos 1 (oyFixedPinExponentLines N b ω) 0 k hZ
  rw [log_mul (mul_pos hC (exp_pos _)).ne' hP₁.ne',log_mul (mul_pos hC (exp_pos _)).ne' hP₂.ne',
    log_mul hC.ne' (exp_ne_zero _),log_mul hC.ne' (exp_ne_zero _),log_exp,log_exp]
  have h := oyPartition_rankedRestartedRow_logIncrement k (oyFixedPinExponentLines N b ω)
    (oyFixedPinExponentLines_zero N b ω) ha hs hsy hyz
  linarith only [h]

/-- A common physical translation shifts each clock by `s`, each raw
rank by `j`, and fixes the fractional position within a strip cell. -/
theorem oyDiffusivePoint_fixedPin_translate {N : ℕ} (hN : 0 < N) (j : ℤ) (s : ℝ)
    (p : ℝ × ℝ) :
    oyDiffusivePoint N (p.1+((j:ℝ)+(N:ℝ)*s)/√(N:ℝ),p.2+s) =
      ((oyDiffusivePoint N p).1+(j:ℝ),p.2+s) := by
  apply Prod.ext
  · simp only [oyDiffusivePoint]
    rw [mul_add,mul_div_cancel₀ _ (sqrt_pos.mpr (by exact_mod_cast hN)).ne',mul_add]
    ring
  · rfl

end HalfSpaceKPZ.Polymer
