import SixVertexJams.Spectral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The critical and antiferroelectric spectral transforms

The critical kernel is a Lebesgue integral. The antiferroelectric kernel is a
sum with mass 2 at each even integer, as in (2.29)–(2.30).
-/

namespace SixVertexJams.Spectral

open Set MeasureTheory

noncomputable section

/-- The complex continuation of the three spectral sine functions. -/
def complexSine : Regime → ℂ → ℂ
  | .antiferroelectric => Complex.sinh
  | .critical => id
  | .disordered => Complex.sin

/-- The complex spectral kernel (M(z)) in (2.30). -/
def complexKernel (P : Parameters) (z : ℂ) : ℂ :=
  complexSine P.regime ((P.gammaMinus : ℂ) + P.gammaPlus) /
    (complexSine P.regime ((P.gammaMinus : ℂ) - z) *
      complexSine P.regime ((P.gammaPlus : ℂ) + z))

@[simp] theorem complexKernel_ofReal (P : Parameters) (x : ℝ) :
    complexKernel P (x : ℂ) = (P.kernel x : ℂ) := by
  unfold complexKernel Parameters.kernel Parameters.aAt Parameters.bAt Parameters.c
  cases P.regime <;> simp [complexSine, sine]

/-- The tilted density from (2.29), in the real strip (2.30). -/
def tiltedDensity (P : Parameters) (ξ x : ℝ) : ℝ :=
  Real.exp (ξ * x) *
    Real.exp (((P.gammaPlus - P.gammaMinus) / 2) * x -
      ((P.gammaMinus + P.gammaPlus) / 2) * |x|)

/-- The spectral density multiplied by the complex Laplace tilt. -/
def complexTiltedDensity (P : Parameters) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z * (x : ℂ) +
    ((((P.gammaPlus - P.gammaMinus) / 2) * x -
      ((P.gammaMinus + P.gammaPlus) / 2) * |x| : ℝ) : ℂ))

@[simp] theorem complexTiltedDensity_ofReal (P : Parameters) (ξ x : ℝ) :
    complexTiltedDensity P (ξ : ℂ) x = (tiltedDensity P ξ x : ℂ) := by
  unfold complexTiltedDensity tiltedDensity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_exp, Real.exp_add]

private theorem complexTiltedDensity_of_nonneg (P : Parameters) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    complexTiltedDensity P z x = Complex.exp ((z - P.gammaMinus) * x) := by
  unfold complexTiltedDensity
  rw [abs_of_nonneg hx]
  push_cast
  congr 1
  ring

private theorem complexTiltedDensity_of_nonpos (P : Parameters) (z : ℂ) {x : ℝ} (hx : x ≤ 0) :
    complexTiltedDensity P z x = Complex.exp ((P.gammaPlus + z) * x) := by
  unfold complexTiltedDensity
  rw [abs_of_nonpos hx]
  push_cast
  congr 1
  ring

/-- The critical kernel on the full open complex strip in (2.30). -/
theorem critical_laplace_complex (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (∫ x : ℝ, complexTiltedDensity P z x) =
      ((P.gammaMinus : ℂ) + P.gammaPlus) / (((P.gammaMinus : ℂ) - z) * ((P.gammaPlus : ℂ) + z)) := by
  have hUpper : (z - P.gammaMinus).re < 0 := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using sub_neg.mpr hz.2
  have hLower : 0 < ((P.gammaPlus : ℂ) + z).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [hz.1]
  have hAbove : EqOn (complexTiltedDensity P z)
      (fun x : ℝ => Complex.exp ((z - P.gammaMinus) * x)) (Ioi 0) :=
    fun _ h => complexTiltedDensity_of_nonneg P z (le_of_lt h)
  have hBelow : EqOn (complexTiltedDensity P z)
      (fun x : ℝ => Complex.exp ((P.gammaPlus + z) * x)) (Iic 0) :=
    fun _ h => complexTiltedDensity_of_nonpos P z h
  have hIntAbove : IntegrableOn (complexTiltedDensity P z) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hUpper 0).congr_fun hAbove.symm measurableSet_Ioi
  have hIntBelow : IntegrableOn (complexTiltedDensity P z) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hLower 0).congr_fun hBelow.symm measurableSet_Iic
  have hInt : Integrable (complexTiltedDensity P z) := by
    rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ)), compl_Ioi, integrableOn_union]
    exact ⟨hIntAbove, hIntBelow⟩
  have ha : (z - P.gammaMinus) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hUpper
    exact (lt_irrefl _) hUpper
  have hb : (P.gammaPlus + z : ℂ) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hLower
    exact (lt_irrefl _) hLower
  have hc : ((P.gammaMinus : ℂ) - z) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp ha).symm
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hInt, compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hAbove, setIntegral_congr_fun measurableSet_Iic hBelow,
    integral_exp_mul_complex_Ioi hUpper, integral_exp_mul_complex_Iic hLower]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [ha, hb, hc]
  ring

theorem critical_laplace_eq_complexKernel (P : Parameters) (hr : P.regime = .critical)
    {z : ℂ} (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (∫ x : ℝ, complexTiltedDensity P z x) = complexKernel P z := by
  rw [critical_laplace_complex P hz, complexKernel, hr]
  rfl

theorem kernel_eq_cotangents (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    P.kernel ξ = Parameters.cotangent P.regime (P.gammaMinus - ξ) +
      Parameters.cotangent P.regime (P.gammaPlus + ξ) := by
  have h := Parameters.cotangent_add P.regime
    (show sine P.regime (P.gammaMinus - ξ) ≠ 0 from (P.aAt_pos hξ).ne')
    (show sine P.regime (P.gammaPlus + ξ) ≠ 0 from (P.bAt_pos hξ).ne')
  rw [show P.gammaMinus - ξ + (P.gammaPlus + ξ) = P.gammaMinus + P.gammaPlus by ring] at h
  exact h.symm

/-- Equation (2.30) in the critical phase at real spectral parameters. -/
theorem critical_laplace_eval (P : Parameters) (hr : P.regime = .critical) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (∫ x : ℝ, tiltedDensity P ξ x) = P.kernel ξ := by
  have hz : ((ξ : ℂ).re) ∈ Ioo (-P.gammaPlus) P.gammaMinus := hξ
  apply Complex.ofReal_injective
  simpa only [complexTiltedDensity_ofReal, complexKernel_ofReal, integral_complex_ofReal] using
    critical_laplace_eq_complexKernel P hr hz

private theorem exp_sub_exp_neg_ne_zero {z : ℂ} (hz : 0 < z.re) :
    Complex.exp z - Complex.exp (-z) ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  simp only [Complex.norm_exp, Complex.neg_re] at he
  exact (Real.exp_lt_exp.mpr (by linarith)).ne' he

private theorem sinh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.sinh z ≠ 0 :=
  div_ne_zero (exp_sub_exp_neg_ne_zero hz) (by norm_num)

private theorem complex_af_cotangent {z : ℂ} (hz : 0 < z.re) :
    Complex.cosh z / Complex.sinh z = (1 + Complex.exp (-2 * z)) /
      (1 - Complex.exp (-2 * z)) := by
  have hExp : Complex.exp (-2 * z) = Complex.exp (-z) / Complex.exp z := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  unfold Complex.cosh Complex.sinh
  rw [hExp]
  field_simp [exp_sub_exp_neg_ne_zero hz, Complex.exp_ne_zero]

private theorem complex_af_kernel_cotangents (P : Parameters) (hr : P.regime = .antiferroelectric)
    {z : ℂ} (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    complexKernel P z = Complex.cosh ((P.gammaMinus : ℂ) - z) /
      Complex.sinh ((P.gammaMinus : ℂ) - z) +
      Complex.cosh ((P.gammaPlus : ℂ) + z) / Complex.sinh ((P.gammaPlus : ℂ) + z) := by
  have ha : 0 < ((P.gammaMinus : ℂ) - z).re := by simpa using sub_pos.mpr hz.2
  have hb : 0 < ((P.gammaPlus : ℂ) + z).re := by simp; linarith [hz.1]
  unfold complexKernel
  rw [hr]
  simp only [complexSine]
  rw [show (P.gammaMinus : ℂ) + P.gammaPlus =
    ((P.gammaMinus : ℂ) - z) + ((P.gammaPlus : ℂ) + z) by ring, Complex.sinh_add]
  field_simp [sinh_ne_zero_of_re_pos ha, sinh_ne_zero_of_re_pos hb]
  ring

set_option maxHeartbeats 900000 in
/-- The antiferroelectric transform on the full complex strip, as a sum on the even lattice. -/
theorem antiferroelectric_laplace_complex (P : Parameters) (hr : P.regime = .antiferroelectric)
    {z : ℂ} (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    HasSum (fun j : ℤ => (2 : ℂ) * complexTiltedDensity P z (2 * (j : ℝ)))
      (complexKernel P z) := by
  let a := Complex.exp (2 * (z - P.gammaMinus))
  let b := Complex.exp (-2 * (P.gammaPlus + z))
  let f := fun j : ℤ => (2 : ℂ) * complexTiltedDensity P z (2 * (j : ℝ))
  have ha : ‖a‖ < 1 := by
    dsimp only [a]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    linarith [hz.2]
  have hb : ‖b‖ < 1 := by
    dsimp only [b]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    linarith [hz.1]
  have hPos (j : ℕ) : f (Int.ofNat j) = 2 * a ^ j := by
    have harg : 0 ≤ 2 * (j : ℝ) := by positivity
    change 2 * complexTiltedDensity P z (2 * ((j : ℤ) : ℝ)) = 2 * a ^ j
    rw [Int.cast_natCast, complexTiltedDensity_of_nonneg P z harg, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  have hNeg (j : ℕ) : f (Int.negSucc j) = (2 * b) * b ^ j := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have harg : 2 * -(j + 1 : ℝ) ≤ 0 := by linarith
    simp only [f, Int.cast_negSucc, Nat.cast_add, Nat.cast_one,
      complexTiltedDensity_of_nonpos P z harg]
    rw [← Complex.exp_nat_mul, mul_assoc 2, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  have hA : HasSum (fun j : ℕ => f (Int.ofNat j)) (2 * (1 - a)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one ha).mul_left 2).congr_fun hPos
  have hB : HasSum (fun j : ℕ => f (Int.negSucc j)) ((2 * b) * (1 - b)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one hb).mul_left (2 * b)).congr_fun hNeg
  have hCombined : HasSum (fun j : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm j))
      (2 * (1 - a)⁻¹ + (2 * b) * (1 - b)⁻¹) := hA.sum hB
  have hTotal := (Equiv.intEquivNatSumNat.symm.hasSum_iff (f := f)).mp hCombined
  change HasSum f _
  convert hTotal using 1
  have hpa : 0 < ((P.gammaMinus : ℂ) - z).re := by simpa using sub_pos.mpr hz.2
  have hpb : 0 < ((P.gammaPlus : ℂ) + z).re := by simp; linarith [hz.1]
  rw [complex_af_kernel_cotangents P hr hz, complex_af_cotangent hpa, complex_af_cotangent hpb]
  have ha' : Complex.exp (-2 * ((P.gammaMinus : ℂ) - z)) = a := by
    unfold a
    congr 1
    ring
  rw [ha']
  change (1 + a) / (1 - a) + (1 + b) / (1 - b) = _
  have ha_ne : 1 - a ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at ha
    exact (lt_irrefl _) ha
  have hb_ne : 1 - b ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hb
    exact (lt_irrefl _) hb
  field_simp [ha_ne, hb_ne]
  ring

/-- Equation (2.30) in the antiferroelectric phase at real spectral parameters. -/
theorem antiferroelectric_laplace_hasSum (P : Parameters)
    (hr : P.regime = .antiferroelectric) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    HasSum (fun j : ℤ => 2 * tiltedDensity P ξ (2 * (j : ℝ))) (P.kernel ξ) := by
  have hz : ((ξ : ℂ).re) ∈ Ioo (-P.gammaPlus) P.gammaMinus := hξ
  apply (RCLike.hasSum_ofReal (𝕜 := ℂ)).mp
  change HasSum (fun j : ℤ => ((2 * tiltedDensity P ξ (2 * (j : ℝ)) : ℝ) : ℂ)) (P.kernel ξ : ℂ)
  push_cast
  simpa only [complexTiltedDensity_ofReal, complexKernel_ofReal] using
    antiferroelectric_laplace_complex P hr hz

end

end SixVertexJams.Spectral
