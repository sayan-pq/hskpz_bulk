import SixVertexJams.SpectralMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The disordered spectral transform

On the positive half-line, the tilted hyperbolic-sine quotient splits
into geometric series. Pairing its two half-line contributions gives
the partial fractions of two cotangents.
-/

namespace SixVertexJams.Spectral

open scoped Topology BigOperators ENNReal
open Set Filter MeasureTheory

noncomputable section

private theorem real_cot_partial_fractions {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi) :
    HasSum (fun n : ℕ => 1 / (a - (n + 1) * Real.pi) + 1 / (a + (n + 1) * Real.pi))
      (Real.cot a - 1 / a) := by
  let z : ℂ := ((a / Real.pi : ℝ) : ℂ)
  have hz0 : 0 < a / Real.pi := div_pos ha Real.pi_pos
  have hz1 : a / Real.pi < 1 := (div_lt_iff₀ Real.pi_pos).2 (by simpa using haπ)
  have hz : z ∈ Complex.integerComplement := by
    change ¬ ∃ j : ℤ, (j : ℂ) = z
    rintro ⟨j, hj⟩
    have hreal : (j : ℝ) = a / Real.pi := by simpa [z] using congrArg Complex.re hj
    have hj0 : (0 : ℤ) < j := by exact_mod_cast (hreal ▸ hz0 : 0 < (j : ℝ))
    have hj1 : j < (1 : ℤ) := by exact_mod_cast (hreal ▸ hz1 : (j : ℝ) < 1)
    omega
  have hc : HasSum (cotTerm z) ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hangle : (Real.pi : ℂ) * z = a := by
    change (Real.pi : ℂ) * ((a / Real.pi : ℝ) : ℂ) = a
    norm_cast
    field_simp [Real.pi_ne_zero]
  rw [hangle] at hc
  have hScaled : HasSum (fun n : ℕ => 1 / (a / Real.pi - (n + 1)) +
      1 / (a / Real.pi + (n + 1))) (Real.pi * Real.cot a - 1 / (a / Real.pi)) := by
    apply (RCLike.hasSum_ofReal (𝕜 := ℂ)).mp
    change HasSum (fun n : ℕ => ((1 / (a / Real.pi - (n + 1)) +
      1 / (a / Real.pi + (n + 1)) : ℝ) : ℂ))
      ((Real.pi * Real.cot a - 1 / (a / Real.pi) : ℝ) : ℂ)
    push_cast
    simpa only [cotTerm, z, Complex.ofReal_div, Nat.cast_add, Nat.cast_one] using hc
  convert hScaled.div_const Real.pi using 1
  · funext n
    have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hna : a < ((n : ℝ) + 1) * Real.pi := haπ.trans_le
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn Real.pi_pos.le)
    have hnb : 0 < a + ((n : ℝ) + 1) * Real.pi := by positivity
    have hnc : a / Real.pi < (n : ℝ) + 1 := (div_lt_iff₀ Real.pi_pos).2 hna
    field_simp [Real.pi_ne_zero, (sub_neg.mpr hna).ne, hnb.ne',
      (sub_neg.mpr hnc).ne, (by positivity : 0 < a / Real.pi + ((n : ℝ) + 1)).ne']
  · field_simp [Real.pi_ne_zero, ha.ne']

private def disorderedFraction (a b : ℝ) (n : ℕ) : ℝ :=
  (1 / (a + n * Real.pi) - 1 / (Real.pi - b + n * Real.pi)) +
  (1 / (b + n * Real.pi) - 1 / (Real.pi - a + n * Real.pi))

private theorem disordered_fraction_hasSum {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < Real.pi) :
    HasSum (disorderedFraction a b) (Real.cot a + Real.cot b) := by
  have haπ : a < Real.pi := by linarith
  have hbπ : b < Real.pi := by linarith
  let q := fun n : ℕ => 1 / (a + n * Real.pi) + 1 / (b + n * Real.pi)
  have hq_nonneg (n : ℕ) : 0 ≤ q n := by dsimp [q]; positivity
  have hq_anti (n : ℕ) : q (n + 1) ≤ q n := by
    unfold q
    simp only [Nat.cast_add, Nat.cast_one]
    apply add_le_add
    · exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_pos])
    · exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_pos])
  have hqSum : Summable (fun n : ℕ => q n - q (n + 1)) := by
    apply summable_of_sum_range_le (c := q 0) (fun n => sub_nonneg.mpr (hq_anti n))
    intro n
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (hq_nonneg n)
  have hTendsto (t : ℝ) : Tendsto (fun n : ℕ => t + n * Real.pi) atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
  have hqLim : Tendsto q atTop (𝓝 0) := by
    simpa only [q, one_div, zero_add, Pi.inv_apply] using
      (hTendsto a).inv_tendsto_atTop.add (hTendsto b).inv_tendsto_atTop
  have hqSeries : HasSum (fun n : ℕ => q n - q (n + 1)) (q 0) := by
    apply hqSum.hasSum_iff_tendsto_nat.2
    simp_rw [Finset.sum_range_sub']
    simpa only [sub_zero] using hqLim.const_sub (q 0)
  have hCot := (real_cot_partial_fractions ha haπ).add (real_cot_partial_fractions hb hbπ)
  convert hqSeries.add hCot using 1
  · funext n
    have hFlip (x : ℝ) : 1 / (x - ((n : ℝ) + 1) * Real.pi) =
        -(1 / (Real.pi - x + (n : ℝ) * Real.pi)) := by
      rw [show x - ((n : ℝ) + 1) * Real.pi = -(Real.pi - x + (n : ℝ) * Real.pi) by ring,
        div_neg]
    simp only [disorderedFraction, q, Nat.cast_add, Nat.cast_one, hFlip]
    ring
  · simp [q]
    ring

private def halfTerm (r s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(r + n * Real.pi) * x) - Real.exp (-(s + n * Real.pi) * x)

private def halfFraction (r s : ℝ) (n : ℕ) : ℝ :=
  1 / (r + n * Real.pi) - 1 / (s + n * Real.pi)

private def halfKernel (r s x : ℝ) : ℝ :=
  (Real.exp (-r * x) - Real.exp (-s * x)) / (1 - Real.exp (-Real.pi * x))

private theorem halfTerm_nonneg {r s : ℝ} (hrs : r ≤ s) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ halfTerm r s n x :=
  sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))

private theorem halfFraction_nonneg {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (n : ℕ) :
    0 ≤ halfFraction r s n :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

private theorem halfTerm_integrable {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    IntegrableOn (halfTerm r s n) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < r + n * Real.pi)) 0).sub
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < s + n * Real.pi)) 0)

private theorem halfTerm_integral {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, halfTerm r s n x) = halfFraction r s n := by
  have hr' : -(r + n * Real.pi) < 0 := neg_lt_zero.mpr (by positivity)
  have hs' : -(s + n * Real.pi) < 0 := neg_lt_zero.mpr (by positivity)
  unfold halfTerm halfFraction
  rw [integral_sub (integrableOn_exp_mul_Ioi hr' 0) (integrableOn_exp_mul_Ioi hs' 0),
    integral_exp_mul_Ioi hr' 0, integral_exp_mul_Ioi hs' 0]
  simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg]

private theorem halfKernel_hasSum (r s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => halfTerm r s n x) (halfKernel r s x) := by
  let q := Real.exp (-Real.pi * x)
  have hq : q < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hx)
  have hSeries := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
    (Real.exp (-r * x) - Real.exp (-s * x))
  unfold halfKernel
  rw [div_eq_mul_inv]
  apply hSeries.congr_fun
  intro n
  unfold halfTerm
  rw [← Real.exp_nat_mul, sub_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

set_option maxHeartbeats 500000 in
private theorem halfKernel_integrable_integral {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hSummable : Summable (halfFraction r s)) :
    IntegrableOn (halfKernel r s) (Ioi 0) ∧
      (∫ x : ℝ in Ioi 0, halfKernel r s x) = ∑' n, halfFraction r s n := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hInt (n : ℕ) : Integrable (halfTerm r s n) μ := halfTerm_integrable hr (hr.trans_le hrs) n
  have hAE (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ halfTerm r s n x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => halfTerm_nonneg hrs n (le_of_lt hx)
  have hL (n : ℕ) : (∫⁻ x, ‖halfTerm r s n x‖ₑ ∂μ) = ENNReal.ofReal (halfFraction r s n) := by
    rw [lintegral_enorm_of_ae_nonneg (hAE n), ← ofReal_integral_eq_lintegral_ofReal (hInt n) (hAE n)]
    exact congrArg ENNReal.ofReal (halfTerm_integral hr (hr.trans_le hrs) n)
  have hL_tsum : (∑' n, ∫⁻ x, ‖halfTerm r s n x‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hL]
    rw [← ENNReal.ofReal_tsum_of_nonneg (halfFraction_nonneg hr hrs) hSummable]
    exact ENNReal.ofReal_ne_top
  have hMeas : Measurable (halfKernel r s) := by unfold halfKernel; fun_prop
  have hEnorm : (fun x => ‖halfKernel r s x‖ₑ) =ᵐ[μ] fun x => ∑' n, ‖halfTerm r s n x‖ₑ := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    have h := halfKernel_hasSum r s (show 0 < x from hx)
    have hnonneg (n : ℕ) : 0 ≤ halfTerm r s n x := halfTerm_nonneg hrs n (le_of_lt hx)
    have hK : 0 ≤ halfKernel r s x := h.tsum_eq ▸ tsum_nonneg hnonneg
    change ‖halfKernel r s x‖ₑ = ∑' n, ‖halfTerm r s n x‖ₑ
    rw [Real.enorm_eq_ofReal hK, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg h.summable]
    simp_rw [Real.enorm_eq_ofReal (hnonneg _)]
  constructor
  · refine ⟨hMeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    rw [lintegral_congr_ae hEnorm, lintegral_tsum (fun n => (hInt n).aestronglyMeasurable.enorm)]
    exact lt_top_iff_ne_top.mpr hL_tsum
  · change (∫ x, halfKernel r s x ∂μ) = _
    have heq : halfKernel r s =ᵐ[μ] fun x => ∑' n, halfTerm r s n x :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx => (halfKernel_hasSum r s hx).tsum_eq.symm
    rw [integral_congr_ae heq, integral_tsum (fun n => (hInt n).aestronglyMeasurable) hL_tsum]
    exact tsum_congr (halfTerm_integral hr (hr.trans_le hrs))

private theorem exp_mul_sinh_div_sinh (c A B x : ℝ) (hB : 0 < B) (hx : 0 < x) :
    Real.exp (c * x) * (Real.sinh (A * x) / Real.sinh (B * x)) =
      (Real.exp ((c + A - B) * x) - Real.exp ((c - A - B) * x)) /
        (1 - Real.exp (-2 * B * x)) := by
  have hBDiff : Real.exp (B * x) - Real.exp (-(B * x)) ≠ 0 := by
    apply (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [mul_pos hB hx]))).ne'
  have hDenMul : Real.exp (B * x) * Real.exp (-2 * B * x) = Real.exp (-(B * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hDen : Real.exp (B * x) - Real.exp (-(B * x)) =
      Real.exp (B * x) * (1 - Real.exp (-2 * B * x)) := by
    rw [mul_sub, mul_one, hDenMul]
  have hDen' : 1 - Real.exp (-2 * B * x) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hB hx]))).ne'
  have hPlus : Real.exp (B * x) * Real.exp ((c + A - B) * x) =
      Real.exp (c * x) * Real.exp (A * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hMinus : Real.exp (B * x) * Real.exp ((c - A - B) * x) =
      Real.exp (c * x) * Real.exp (-(A * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hNum : Real.exp (c * x) * (Real.exp (A * x) - Real.exp (-(A * x))) =
      Real.exp (B * x) * (Real.exp ((c + A - B) * x) - Real.exp ((c - A - B) * x)) := by
    rw [mul_sub, mul_sub, hPlus, hMinus]
  rw [Real.sinh_eq, Real.sinh_eq]
  calc
    _ = (Real.exp (c * x) * (Real.exp (A * x) - Real.exp (-(A * x)))) /
        (Real.exp (B * x) - Real.exp (-(B * x))) := by
      field_simp [hBDiff]
    _ = _ := by
      rw [hNum, hDen]
      field_simp [Real.exp_ne_zero, hDen']

/-- The density from (2.29) with a real tilt in regime D. -/
def disorderedTiltedDensity (P : Parameters) (ξ x : ℝ) : ℝ :=
  Real.exp (((P.gammaPlus - P.gammaMinus) / 2 + ξ) * x) *
    (Real.sinh (((Real.pi - P.gammaMinus - P.gammaPlus) / 2) * x) /
      Real.sinh ((Real.pi / 2) * x))

private theorem disorderedTiltedDensity_pos_side (P : Parameters) (ξ : ℝ)
    {x : ℝ} (hx : 0 < x) :
    disorderedTiltedDensity P ξ x =
      halfKernel (P.gammaMinus - ξ) (Real.pi - (P.gammaPlus + ξ)) x := by
  unfold disorderedTiltedDensity halfKernel
  rw [exp_mul_sinh_div_sinh _ _ _ _ (by positivity) hx]
  congr 1
  · congr 1 <;> congr 1 <;> ring
  · congr 1
    congr 1
    ring

private theorem disorderedTiltedDensity_neg_side (P : Parameters) (ξ : ℝ)
    {x : ℝ} (hx : 0 < x) :
    disorderedTiltedDensity P ξ (-x) =
      halfKernel (P.gammaPlus + ξ) (Real.pi - (P.gammaMinus - ξ)) x := by
  unfold disorderedTiltedDensity halfKernel
  rw [show ((P.gammaPlus - P.gammaMinus) / 2 + ξ) * (-x) =
    (-((P.gammaPlus - P.gammaMinus) / 2 + ξ)) * x by ring]
  simp only [mul_neg, Real.sinh_neg, neg_div_neg_eq]
  rw [exp_mul_sinh_div_sinh _ _ _ _ (by positivity) hx]
  congr 1
  · congr 1 <;> congr 1 <;> ring
  · congr 1
    congr 1
    ring

set_option maxHeartbeats 700000 in
/-- Equation (2.30) in the disordered phase, for real spectral parameters. -/
theorem disordered_laplace_eval (P : Parameters) (hr : P.regime = .disordered)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (disorderedTiltedDensity P ξ) ∧
      (∫ x : ℝ, disorderedTiltedDensity P ξ x) = P.kernel ξ := by
  let a := P.gammaMinus - ξ
  let b := P.gammaPlus + ξ
  let f := disorderedTiltedDensity P ξ
  have ha : 0 < a := sub_pos.mpr hξ.2
  have hb : 0 < b := by dsimp [b]; linarith [hξ.1]
  have hab : a + b < Real.pi := by
    dsimp [a, b]
    linarith [P.gammaSum_lt_pi hr]
  have ha' : a ≤ Real.pi - b := by linarith
  have hb' : b ≤ Real.pi - a := by linarith
  have hSum := disordered_fraction_hasSum ha hb hab
  have hASum : Summable (halfFraction a (Real.pi - b)) :=
    hSum.summable.of_nonneg_of_le (halfFraction_nonneg ha ha') fun n =>
      le_add_of_nonneg_right (halfFraction_nonneg hb hb' n)
  have hBSum : Summable (halfFraction b (Real.pi - a)) :=
    hSum.summable.of_nonneg_of_le (halfFraction_nonneg hb hb') fun n =>
      le_add_of_nonneg_left (halfFraction_nonneg ha ha' n)
  have hA := halfKernel_integrable_integral ha ha' hASum
  have hB := halfKernel_integrable_integral hb hb' hBSum
  have hPos : EqOn f (halfKernel a (Real.pi - b)) (Ioi 0) :=
    fun _ hx => disorderedTiltedDensity_pos_side P ξ hx
  have hNeg : EqOn (fun x => f (-x)) (halfKernel b (Real.pi - a)) (Ioi 0) :=
    fun _ hx => disorderedTiltedDensity_neg_side P ξ hx
  have hIntPos : IntegrableOn f (Ioi 0) := hA.1.congr_fun hPos.symm measurableSet_Ioi
  have hIntNeg : IntegrableOn (fun x => f (-x)) (Ioi 0) :=
    hB.1.congr_fun hNeg.symm measurableSet_Ioi
  have hIntBelow : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 hIntNeg
  have hInt : Integrable f := by
    rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ)), compl_Ioi, integrableOn_union]
    exact ⟨hIntPos, hIntBelow⟩
  refine ⟨hInt, ?_⟩
  change (∫ x, f x) = _
  have hBelow : (∫ x in Iic 0, f x) = ∫ x in Ioi 0, f (-x) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hInt, compl_Ioi,
    hBelow, setIntegral_congr_fun measurableSet_Ioi hPos,
    setIntegral_congr_fun measurableSet_Ioi hNeg, hA.2, hB.2]
  rw [← hASum.tsum_add hBSum]
  change (∑' n, disorderedFraction a b n) = _
  rw [hSum.tsum_eq, kernel_eq_cotangents P hξ, hr]
  simp [a, b, Parameters.cotangent, cosine, sine, Real.cot_eq_cos_div_sin]

/-- The real integrand for the cotangent expansion in (3.17). -/
def cotangentIntegrand (A u x : ℝ) : ℝ :=
  2 * Real.sinh (u * x) / (Real.exp (A * x) - 1)

private theorem cotangentIntegrand_pi_eq_halfKernel (u x : ℝ) :
    cotangentIntegrand Real.pi u x = halfKernel (Real.pi - u) (Real.pi + u) x := by
  let B := Real.exp (Real.pi * x)
  have hB : B * Real.exp (-Real.pi * x) = 1 := by
    rw [show -Real.pi * x = -(Real.pi * x) by ring, Real.exp_neg]
    exact mul_inv_cancel₀ (Real.exp_ne_zero _)
  have hPlus : B * Real.exp (-(Real.pi - u) * x) = Real.exp (u * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hMinus : B * Real.exp (-(Real.pi + u) * x) = Real.exp (-(u * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hDen : B - 1 = B * (1 - Real.exp (-Real.pi * x)) := by
    rw [mul_sub, mul_one, hB]
  unfold cotangentIntegrand halfKernel
  change 2 * Real.sinh (u * x) / (B - 1) = _
  have hNum : 2 * ((Real.exp (u * x) - Real.exp (-(u * x))) / 2) =
      Real.exp (u * x) - Real.exp (-(u * x)) := by ring
  calc
    _ = (B * (Real.exp (-(Real.pi - u) * x) - Real.exp (-(Real.pi + u) * x))) /
        (B * (1 - Real.exp (-Real.pi * x))) := by
      rw [hDen, mul_sub B (Real.exp (-(Real.pi - u) * x)), hPlus, hMinus, Real.sinh_eq, hNum]
    _ = _ := mul_div_mul_left _ _ (show B ≠ 0 from Real.exp_ne_zero _)

private theorem cotangentIntegrand_pi {u : ℝ} (hu : 0 < u) (hπ : u < Real.pi) :
    IntegrableOn (cotangentIntegrand Real.pi u) (Ioi 0) ∧
      (∫ x in Ioi 0, cotangentIntegrand Real.pi u x) = 1 / u - Real.cot u := by
  have hSum : HasSum (halfFraction (Real.pi - u) (Real.pi + u)) (1 / u - Real.cot u) := by
    convert (real_cot_partial_fractions hu hπ).neg using 1
    · funext n
      simp only [halfFraction]
      rw [show u - ((n : ℝ) + 1) * Real.pi = -(Real.pi - u + n * Real.pi) by ring, div_neg,
        show u + ((n : ℝ) + 1) * Real.pi = Real.pi + u + n * Real.pi by ring]
      ring
    · ring
  obtain ⟨hInt, hI⟩ := halfKernel_integrable_integral (sub_pos.mpr hπ)
    (by linarith : Real.pi - u ≤ Real.pi + u) hSum.summable
  have hEq : EqOn (cotangentIntegrand Real.pi u)
      (halfKernel (Real.pi - u) (Real.pi + u)) (Ioi 0) :=
    fun x _ => cotangentIntegrand_pi_eq_halfKernel u x
  exact ⟨hInt.congr_fun hEq.symm measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi hEq).trans (hI.trans hSum.tsum_eq)⟩

/-- The cotangent integral used in the critical and disordered proofs of
the arctic-curve derivative (3.17). -/
theorem cotangentIntegrand_integrable_eval {A u : ℝ} (hu : 0 < u) (huA : u < A) :
    IntegrableOn (cotangentIntegrand A u) (Ioi 0) ∧
      (∫ x in Ioi 0, cotangentIntegrand A u x) =
        1 / u - (Real.pi / A) * Real.cot ((Real.pi * u) / A) := by
  have hA : 0 < A := hu.trans huA
  let y := Real.pi * u / A
  let b := A / Real.pi
  have hy : 0 < y := by dsimp [y]; positivity
  have hyπ : y < Real.pi := (div_lt_iff₀ hA).2
    (by simpa only [mul_comm A] using mul_lt_mul_of_pos_left huA Real.pi_pos)
  have hb : 0 < b := div_pos hA Real.pi_pos
  have hEq : cotangentIntegrand A u = fun x => cotangentIntegrand Real.pi y (b * x) := by
    funext x
    unfold cotangentIntegrand y b
    rw [show Real.pi * u / A * (A / Real.pi * x) = u * x by
      field_simp [Real.pi_ne_zero, hA.ne'],
      show Real.pi * (A / Real.pi * x) = A * x by field_simp [Real.pi_ne_zero]]
  rw [hEq]
  obtain ⟨hInt, hEval⟩ := cotangentIntegrand_pi hy hyπ
  refine ⟨(integrableOn_Ioi_comp_mul_left_iff _ 0 hb).mpr (by simpa only [mul_zero] using hInt), ?_⟩
  rw [integral_comp_mul_left_Ioi _ 0 hb, mul_zero, hEval, smul_eq_mul]
  unfold b y
  field_simp [Real.pi_ne_zero, hA.ne', hu.ne']

end

end SixVertexJams.Spectral
