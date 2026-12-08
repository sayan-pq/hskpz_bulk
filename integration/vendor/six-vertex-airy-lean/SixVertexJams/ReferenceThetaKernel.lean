import SixVertexJams.ReferencePoisson
import SixVertexJams.ReferenceTheta
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Field.Periodic

/-!
# The periodized reference kernel

The reciprocal-sine periodization in Lemma 3.2 converges locally uniformly
away from its poles. Omitting the term at a pole leaves a holomorphic
function there.
-/

namespace SixVertexJams.Spectral.Reference

open Complex Filter Set
open scoped Topology ComplexConjugate

noncomputable section

/-- A single translate in the cosecant periodization. -/
def cosecantTerm (P : Parameters) (j : ℤ) (z : ℂ) : ℂ :=
  (kappa P : ℂ) / Complex.sin ((kappa P : ℂ) * (z - (Real.pi : ℂ) * (j : ℂ) * I))

/-- The periodization can also be used with the individual poles omitted. -/
def cosecantSumOn (P : Parameters) (S : Set ℤ) (z : ℂ) : ℂ :=
  open Classical in ∑' j : ℤ, if j ∈ S then cosecantTerm P j z else 0

def periodizedCosecant (P : Parameters) (z : ℂ) : ℂ := ∑' j : ℤ, cosecantTerm P j z

theorem complexMGF_referenceMeasure_eq_periodizedCosecant (P : Parameters)
    (h : P.regime = .antiferroelectric) {z : ℂ} (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    ProbabilityTheory.complexMGF id (referenceMeasure P) z =
      periodizedCosecant P ((P.gammaPlus : ℂ) + z) := by
  rw [antiferroelectric_reference_poisson P h hz, periodizedCosecant]
  apply tsum_congr
  intro j
  simp only [continuousKernel, cosecantTerm, add_sub_assoc]

theorem periodizedCosecant_antiperiod (P : Parameters) (z : ℂ) :
    periodizedCosecant P (z + 2 * (gamma P : ℂ)) = -periodizedCosecant P z := by
  rw [periodizedCosecant, periodizedCosecant, ← tsum_neg]
  apply tsum_congr
  intro j
  rw [cosecantTerm, cosecantTerm, show z + 2 * (gamma P : ℂ) - (Real.pi : ℂ) * (j : ℂ) * I =
      (z - (Real.pi : ℂ) * (j : ℂ) * I) + 2 * (gamma P : ℂ) by ring,
    mul_add, kappa_mul_period, Complex.sin_add_pi, div_neg]

theorem periodizedCosecant_ipi (P : Parameters) (z : ℂ) :
    periodizedCosecant P (z + (Real.pi : ℂ) * I) = periodizedCosecant P z := by
  rw [periodizedCosecant, periodizedCosecant]
  conv_lhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  apply tsum_congr
  intro j
  simp only [Equiv.coe_addRight, cosecantTerm, Int.cast_add, Int.cast_one]
  congr 3
  ring

theorem periodizedCosecant_neg (P : Parameters) (z : ℂ) :
    periodizedCosecant P (-z) = -periodizedCosecant P z := by
  rw [periodizedCosecant, periodizedCosecant, ← tsum_neg]
  conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro j
  simp only [Equiv.neg_apply, cosecantTerm, Int.cast_neg]
  rw [show -z - (Real.pi : ℂ) * (-(j : ℂ)) * I =
      -(z - (Real.pi : ℂ) * (j : ℂ) * I) by ring, mul_neg, Complex.sin_neg, div_neg]

private theorem summable_exp_abs_int {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ => Real.exp (-a * |(j : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hS := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  constructor
  · refine hS.congr fun n => ?_
    rw [← Real.exp_nat_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_comm]
  · refine hS.congr fun n => ?_
    rw [← Real.exp_nat_mul, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_comm]

private theorem eventually_norm_cosecantTerm_le (P : Parameters) (B : ℝ) :
    ∀ᶠ j : ℤ in cofinite, ∀ z : ℂ, |z.im| ≤ B →
      ‖cosecantTerm P j z‖ ≤ 4 * kappa P * Real.exp (-(kappa P * Real.pi / 2) * |(j : ℝ)|) := by
  let k := kappa P
  let a := k * Real.pi / 2
  have hk : 0 < k := kappa_pos P
  have ha : 0 < a := by dsimp [a]; positivity
  have hAbs : Tendsto (fun j : ℤ => |(j : ℝ)|) cofinite atTop := by
    simpa only [Real.norm_eq_abs] using! (tendsto_norm_cocompact_atTop (E := ℝ)).comp Int.tendsto_coe_cofinite
  filter_upwards [hAbs.eventually_ge_atTop (max (B / (Real.pi / 2)) (1 / a))] with j hj
  intro z hz
  let w := (k : ℂ) * (z - (Real.pi : ℂ) * (j : ℂ) * I)
  have hwIm : w.im = k * (z.im - Real.pi * (j : ℝ)) := by simp [w, Complex.mul_im]
  have hB : B ≤ Real.pi / 2 * |(j : ℝ)| := by
    have h := (div_le_iff₀ (by positivity : 0 < Real.pi / 2)).mp ((le_max_left _ _).trans hj)
    simpa only [mul_comm] using h
  have hLower : a * |(j : ℝ)| ≤ |w.im| := by
    rw [hwIm, abs_mul, abs_of_pos hk, show a * |(j : ℝ)| = k * (Real.pi / 2 * |(j : ℝ)|) by dsimp [a]; ring]
    apply mul_le_mul_of_nonneg_left _ hk.le
    have hTri := abs_sub_abs_le_abs_sub (Real.pi * (j : ℝ)) z.im
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm] at hTri
    linarith
  have hOne : 1 ≤ |w.im| := ((div_le_iff₀ ha).mp ((le_max_right _ _).trans hj)).trans
    (by simpa only [mul_comm] using hLower)
  have hS := norm_sin_ge_exp_of_abs_im_ge_one hOne
  change ‖(k : ℂ) / Complex.sin w‖ ≤ _
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hk]
  calc
    _ ≤ k / (Real.exp |w.im| / 4) :=
      div_le_div_of_nonneg_left hk.le (by positivity) hS
    _ = 4 * k * Real.exp (-|w.im|) := by rw [Real.exp_neg]; ring
    _ ≤ _ := by
      simpa only [neg_mul, a, k] using
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hLower)) (by positivity : 0 ≤ 4 * k)

theorem summable_norm_cosecantTerm (P : Parameters) (z : ℂ) :
    Summable (fun j : ℤ => ‖cosecantTerm P j z‖) := by
  have ha : 0 < kappa P * Real.pi / 2 := by have := kappa_pos P; positivity
  apply ((summable_exp_abs_int ha).mul_left (4 * kappa P)).of_norm_bounded_eventually
  filter_upwards [eventually_norm_cosecantTerm_le P |z.im|] with j hj
  simpa only [norm_norm] using hj z le_rfl

set_option maxHeartbeats 1100000 in
theorem differentiableOn_cosecantSumOn (P : Parameters) (S : Set ℤ) {U : Set ℂ}
    (hU : IsOpen U)
    (hS : ∀ j ∈ S, ∀ z ∈ U, Complex.sin ((kappa P : ℂ) * (z - (Real.pi : ℂ) * (j : ℂ) * I)) ≠ 0) :
    DifferentiableOn ℂ (cosecantSumOn P S) U := by
  classical
  let F := fun (t : Finset ℤ) (z : ℂ) => ∑ j ∈ t, if j ∈ S then cosecantTerm P j z else 0
  have hl : TendstoLocallyUniformlyOn F (cosecantSumOn P S) atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
    intro K _ hK
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    have ha : 0 < kappa P * Real.pi / 2 := by have := kappa_pos P; positivity
    apply tendstoUniformlyOn_tsum_of_cofinite_eventually ((summable_exp_abs_int ha).mul_left (4 * kappa P))
    filter_upwards [eventually_norm_cosecantTerm_le P B] with j hj
    intro z hz
    by_cases h : j ∈ S
    · simpa only [if_pos h] using hj z ((Complex.abs_im_le_norm z).trans (hB z hz))
    · rw [if_neg h, norm_zero]
      have := kappa_pos P
      positivity
  apply hl.differentiableOn _ hU
  refine Eventually.of_forall fun t => ?_
  apply DifferentiableOn.fun_sum
  intro j _
  by_cases h : j ∈ S
  · simp only [if_pos h, cosecantTerm]
    have hNum : DifferentiableOn ℂ (fun _ : ℂ => (kappa P : ℂ)) U := differentiableOn_const _
    have hDen : DifferentiableOn ℂ (fun z : ℂ =>
      Complex.sin ((kappa P : ℂ) * (z - (Real.pi : ℂ) * (j : ℂ) * I))) U := by
      fun_prop
    exact hNum.div hDen (hS j h)
  · simp only [if_neg h, differentiableOn_const]

def thetaCosecant (P : Parameters) (z : ℂ) : ℂ :=
  thetaFourProduct P z / (afH P z * thetaFourProduct P 0)

theorem thetaFourProduct_zero_ne_zero (P : Parameters) : thetaFourProduct P 0 ≠ 0 := by
  have h := thetaFourProduct_real_pos P 0
  simp only [Complex.ofReal_zero] at h
  exact fun h0 => h.ne' (by rw [h0, Complex.zero_re])

private theorem thetaCosecant_antiperiod (P : Parameters) (z : ℂ) :
    thetaCosecant P (z + 2 * (gamma P : ℂ)) = -thetaCosecant P z := by
  rw [thetaCosecant, thetaCosecant, thetaFourProduct_period, afH_antiperiod, neg_mul, div_neg]

private theorem thetaCosecant_period_ipi (P : Parameters) (z : ℂ) :
    thetaCosecant P (z + (Real.pi : ℂ) * I) = thetaCosecant P z := by
  rw [thetaCosecant, thetaCosecant, thetaFourProduct_ipi, afH_ipi, mul_assoc, mul_div_mul_left]
  exact div_ne_zero (neg_ne_zero.mpr (thetaPhase_ne_zero P _))
    (Complex.ofReal_ne_zero.mpr (afNome_pos P).ne')

private theorem sin_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Complex.sin z ≠ 0 := by
  apply Complex.sin_ne_zero_iff.mpr
  intro m hm
  have hIm := congrArg Complex.im hm
  simp [Complex.mul_im] at hIm
  exact hz hIm

theorem sin_kappa_mul_ne_zero_of_re_mem (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo 0 (2 * gamma P)) : Complex.sin ((kappa P : ℂ) * z) ≠ 0 := by
  apply Complex.sin_ne_zero_iff.mpr
  intro m hm
  have hr := congrArg Complex.re hm
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  have hl : 0 < kappa P * z.re := mul_pos (kappa_pos P) hz.1
  have hp : kappa P * (2 * gamma P) = Real.pi := by exact_mod_cast kappa_mul_period P
  have hu : kappa P * z.re < Real.pi := hp ▸ mul_lt_mul_of_pos_left hz.2 (kappa_pos P)
  have hmPos : 0 < (m : ℝ) := by
    rw [← mul_lt_mul_iff_of_pos_right Real.pi_pos, zero_mul, ← hr]
    exact hl
  have hmLt : (m : ℝ) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right Real.pi_pos, one_mul, ← hr]
    exact hu
  have hmPos' : 0 < m := by exact_mod_cast hmPos
  have hmLt' : m < 1 := by exact_mod_cast hmLt
  omega

private theorem differentiableAt_periodizedCosecant_of_re_mem (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo 0 (2 * gamma P)) : DifferentiableAt ℂ (periodizedCosecant P) z := by
  let U := Complex.re ⁻¹' Ioo 0 (2 * gamma P)
  have hU : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hS (j : ℤ) (_ : j ∈ (univ : Set ℤ)) (w : ℂ) (hw : w ∈ U) :
      Complex.sin ((kappa P : ℂ) * (w - (Real.pi : ℂ) * (j : ℂ) * I)) ≠ 0 := by
    apply sin_kappa_mul_ne_zero_of_re_mem P
    simpa [U, Complex.mul_I_re, Complex.mul_im] using! hw
  have hEq : cosecantSumOn P univ = periodizedCosecant P := by
    funext z
    simp only [cosecantSumOn, mem_univ, if_true, periodizedCosecant]
  rw [← hEq]
  exact (differentiableOn_cosecantSumOn P univ hU hS).differentiableAt (hU.mem_nhds hz)

private theorem differentiableAt_cosecantSum_nonzero_of_abs_im_lt_pi (P : Parameters) {z : ℂ}
    (hz : |z.im| < Real.pi) :
    DifferentiableAt ℂ (cosecantSumOn P {j | j ≠ 0}) z := by
  let U := Complex.im ⁻¹' Ioo (-Real.pi) Real.pi
  have hU : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have hS (j : ℤ) (hj : j ∈ {j | j ≠ 0}) (w : ℂ) (hw : w ∈ U) :
      Complex.sin ((kappa P : ℂ) * (w - (Real.pi : ℂ) * (j : ℂ) * I)) ≠ 0 := by
    have habs : |w.im| < Real.pi := abs_lt.mpr hw
    apply sin_ne_zero_of_im_ne_zero
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
      Complex.sub_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.I_im,
      mul_zero, sub_zero, mul_one]
    intro h
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (kappa_pos P).ne')
    have hj' : (1 : ℤ) ≤ |j| := by
      have := abs_pos.mpr (show j ≠ 0 from hj)
      omega
    have hjR : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj'
    rw [he, abs_mul, abs_of_pos Real.pi_pos] at habs
    nlinarith [mul_le_mul_of_nonneg_left hjR Real.pi_pos.le]
  exact (differentiableOn_cosecantSumOn P _ hU hS).differentiableAt
    (hU.mem_nhds (abs_lt.mp hz))

private theorem periodizedCosecant_eq_term_zero_add (P : Parameters) (z : ℂ) :
    periodizedCosecant P z = cosecantTerm P 0 z + cosecantSumOn P {j | j ≠ 0} z := by
  classical
  rw [periodizedCosecant, (summable_norm_cosecantTerm P z).of_norm.tsum_eq_add_tsum_ite 0]
  congr 1
  apply tsum_congr
  intro j
  by_cases h : j = 0 <;> simp [h]

private def referenceCosecantDifference (P : Parameters) (z : ℂ) : ℂ :=
  periodizedCosecant P z - thetaCosecant P z

private theorem referenceCosecantDifference_antiperiod (P : Parameters) :
    Function.Antiperiodic (referenceCosecantDifference P) (2 * (gamma P : ℂ)) := by
  intro z
  rw [referenceCosecantDifference, periodizedCosecant_antiperiod, thetaCosecant_antiperiod,
    referenceCosecantDifference, neg_sub]
  ring

private theorem referenceCosecantDifference_period_ipi (P : Parameters) :
    Function.Periodic (referenceCosecantDifference P) ((Real.pi : ℂ) * I) := by
  intro z
  simp only [referenceCosecantDifference, periodizedCosecant_ipi, thetaCosecant_period_ipi]

private theorem differentiable_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr hf.differentiableOn)

private theorem differentiableAt_referenceCosecantDifference_zero (P : Parameters) :
    DifferentiableAt ℂ (referenceCosecantDifference P) 0 := by
  let R := fun z => qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P z) *
    qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P (-z)) / qProduct ((afNome P : ℂ) ^ 2) 1 ^ 2
  let N := fun z => R z * thetaFourProduct P 0 - thetaFourProduct P z
  let d := thetaFourProduct P 0
  let H := afH P
  have hd : d ≠ 0 := thetaFourProduct_zero_ne_zero P
  have hR0 : R 0 = 1 := by
    simp only [R, neg_zero, thetaPhase_zero, ← pow_two]
    exact div_self (pow_ne_zero _ (qProduct_one_ne_zero_of_norm_lt_one (norm_afNome_sq_lt_one P)))
  have hN0 : N 0 = 0 := by simp [N, hR0]
  have hN : Differentiable ℂ N := ((afH_product_differentiable P).mul_const d).sub
    (differentiable_thetaFourProduct P)
  have hEven : (fun z => N (-z)) = N := by
    funext z
    simp only [N, R, neg_neg, thetaFourProduct_neg]
    ring
  have hNDeriv : deriv N 0 = 0 := by
    have h := deriv_comp_neg (f := N) (x := (0 : ℂ))
    rw [hEven, neg_zero] at h
    linear_combination h / 2
  have hH0 : dslope H 0 0 = 1 := by
    rw [dslope_same, (afH_hasDerivAt_zero P).deriv]
  have hQ : DifferentiableAt ℂ (fun z => dslope N 0 z / (dslope H 0 z * d)) 0 := by
    exact (differentiable_dslope hN 0 0).div
      ((differentiable_dslope (differentiable_afH P) 0 0).mul_const d)
      (mul_ne_zero (hH0.trans_ne one_ne_zero) hd)
  have hT := differentiableAt_cosecantSum_nonzero_of_abs_im_lt_pi P
    (show |(0 : ℂ).im| < Real.pi by simpa using Real.pi_pos)
  apply (hT.add hQ).congr_of_eventuallyEq
  have hNb : ∀ᶠ z in 𝓝 (0 : ℂ), dslope H 0 z ≠ 0 :=
    (isOpen_ne.eventually_mem (hH0.trans_ne one_ne_zero)).filter_mono
      ((differentiable_dslope (differentiable_afH P) 0 0).continuousAt.tendsto)
  filter_upwards [hNb] with z hz
  change referenceCosecantDifference P z =
    cosecantSumOn P {j | j ≠ 0} z + dslope N 0 z / (dslope H 0 z * d)
  rw [referenceCosecantDifference, periodizedCosecant_eq_term_zero_add, thetaCosecant]
  by_cases h0 : z = 0
  · subst z
    simp [cosecantTerm, afH_zero, dslope_same, hNDeriv]
  have hSlope {f : ℂ → ℂ} (hf : f 0 = 0) : dslope f 0 z = f z / z := by
    rw [dslope_of_ne _ h0, slope, hf, vsub_eq_sub, sub_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hSlope hN0, hSlope (afH_zero P)] at *
  have hzH : H z ≠ 0 := fun hzH => hz (by change H z / z = 0; rw [hzH, zero_div])
  have hHE : H z = Complex.sin ((kappa P : ℂ) * z) / (kappa P : ℂ) * R z := rfl
  have hS : Complex.sin ((kappa P : ℂ) * z) ≠ 0 := by
    intro hs
    exact hzH (by rw [hHE, hs, zero_div, zero_mul])
  have hk : (kappa P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos P).ne'
  simp only [cosecantTerm, Int.cast_zero, mul_zero, zero_mul, sub_zero]
  change (kappa P : ℂ) / Complex.sin ((kappa P : ℂ) * z) + _ -
      thetaFourProduct P z / (H z * d) = _ + (R z * d - thetaFourProduct P z) / z / (H z / z * d)
  field_simp [h0, hS, hzH, hd]
  rw [hHE]
  field_simp [hk]
  ring

set_option maxHeartbeats 1200000 in
private theorem differentiableAt_referenceCosecantDifference_of_rectangle (P : Parameters)
    {z : ℂ} (hr : z.re ∈ Ico 0 (2 * gamma P)) (hi : |z.im| < Real.pi) :
    DifferentiableAt ℂ (referenceCosecantDifference P) z := by
  by_cases hz0 : z = 0
  · rw [hz0]
    exact differentiableAt_referenceCosecantDifference_zero P
  have hSin : Complex.sin ((kappa P : ℂ) * z) ≠ 0 := by
    by_cases hRe : z.re = 0
    · apply sin_ne_zero_of_im_ne_zero
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      apply mul_ne_zero (kappa_pos P).ne'
      intro hz
      exact hz0 (Complex.ext (by simpa only [Complex.zero_re] using hRe)
        (by simpa only [Complex.zero_im] using hz))
    · exact sin_kappa_mul_ne_zero_of_re_mem P ⟨lt_of_le_of_ne hr.1 (Ne.symm hRe), hr.2⟩
  have hCsc : DifferentiableAt ℂ (periodizedCosecant P) z := by
    have hEq : periodizedCosecant P = fun w => cosecantTerm P 0 w + cosecantSumOn P {j | j ≠ 0} w :=
      funext (periodizedCosecant_eq_term_zero_add P)
    rw [hEq]
    have h0 : DifferentiableAt ℂ (cosecantTerm P 0) z := by
      unfold cosecantTerm
      simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero]
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) hSin
    exact h0.add (differentiableAt_cosecantSum_nonzero_of_abs_im_lt_pi P hi)
  have hTheta : DifferentiableAt ℂ (thetaCosecant P) z := by
    apply DifferentiableAt.div (differentiable_thetaFourProduct P _) ((differentiable_afH P _).mul_const _)
    exact mul_ne_zero (afH_ne_zero_of_sin_ne_zero P hi hSin) (thetaFourProduct_zero_ne_zero P)
  exact hCsc.sub hTheta

/-- A function with independent real and imaginary periods takes every value in one rectangle. -/
theorem exists_eq_on_period_rectangle {α : Type*} (f : ℂ → α) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : Function.Periodic f (a : ℂ))
    (hi : Function.Periodic f ((b : ℂ) * I)) (x₀ y₀ : ℝ) (z : ℂ) :
    ∃ x ∈ Ico x₀ (x₀ + a), ∃ y ∈ Ico y₀ (y₀ + b), f z = f ((x : ℂ) + (y : ℂ) * I) := by
  have hX : Function.Periodic (fun x : ℝ => f ((x : ℂ) + (z.im : ℂ) * I)) a := by
    intro x
    push_cast
    rw [show (x : ℂ) + (a : ℂ) + (z.im : ℂ) * I =
      ((x : ℂ) + (z.im : ℂ) * I) + (a : ℂ) by ring, hr]
  obtain ⟨x, hx, hxEq⟩ := hX.exists_mem_Ico ha z.re x₀
  have hY : Function.Periodic (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) b := by
    intro y
    push_cast
    rw [show (x : ℂ) + ((y : ℂ) + b) * I =
      ((x : ℂ) + (y : ℂ) * I) + (b : ℂ) * I by ring, hi]
  obtain ⟨y, hy, hyEq⟩ := hY.exists_mem_Ico hb z.im y₀
  refine ⟨x, hx, y, hy, ?_⟩
  rw [← Complex.re_add_im z]
  exact hxEq.trans hyEq

private theorem differentiable_referenceCosecantDifference (P : Parameters) :
    Differentiable ℂ (referenceCosecantDifference P) := by
  let f := referenceCosecantDifference P
  let a := 2 * gamma P
  have ha : 0 < a := mul_pos (by norm_num) (gamma_pos P)
  have hA : Function.Antiperiodic f (a : ℂ) := by
    dsimp [a]
    push_cast
    exact referenceCosecantDifference_antiperiod P
  have hI : Function.Periodic f ((Real.pi : ℂ) * I) := referenceCosecantDifference_period_ipi P
  let F := fun x => DifferentiableAt ℂ f x
  have hRe : Function.Periodic F (a : ℂ) := by
    intro x
    apply propext
    change DifferentiableAt ℂ f (x + (a : ℂ)) ↔ DifferentiableAt ℂ f x
    rw [← differentiableAt_comp_add_const, show (fun x => f (x + (a : ℂ))) = (fun x => -f x) from funext hA]
    refine ⟨fun h => ?_, fun h => h.neg⟩
    have h' := h.neg
    change DifferentiableAt ℂ (fun y => -(-f y)) x at h'
    simpa only [neg_neg] using h'
  have hIm : Function.Periodic F ((Real.pi : ℂ) * I) := by
    intro x
    apply propext
    change DifferentiableAt ℂ f (x + (Real.pi : ℂ) * I) ↔ DifferentiableAt ℂ f x
    rw [← differentiableAt_comp_add_const, show (fun x => f (x + (Real.pi : ℂ) * I)) = f from funext hI]
  intro z
  obtain ⟨x, hx, y, hy, he⟩ := exists_eq_on_period_rectangle F ha Real.pi_pos hRe hIm
    0 (-Real.pi / 2) z
  change F z
  rw [he]
  apply differentiableAt_referenceCosecantDifference_of_rectangle P
  · simpa using hx
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    apply abs_lt.mpr
    constructor <;> linarith [Real.pi_pos, hy.1, hy.2]

/-- The normalized Jacobi quotient equals the reciprocal-sine periodization of Lemma 3.2. -/
theorem periodizedCosecant_eq_thetaCosecant (P : Parameters) (z : ℂ) :
    periodizedCosecant P z = thetaCosecant P z := by
  let f := referenceCosecantDifference P
  let a := 2 * gamma P
  let b := Real.pi
  have ha : 0 < a := mul_pos (by norm_num) (gamma_pos P)
  have hb : 0 < b := Real.pi_pos
  have hp : Function.Antiperiodic f (a : ℂ) := by
    dsimp [a]
    push_cast
    exact referenceCosecantDifference_antiperiod P
  have hq : Function.Periodic f ((b : ℂ) * I) := referenceCosecantDifference_period_ipi P
  have hDiff : Differentiable ℂ f := differentiable_referenceCosecantDifference P
  have hNRe : Function.Periodic (fun z => ‖f z‖) (a : ℂ) := fun z => by
    change ‖f (z + (a : ℂ))‖ = ‖f z‖
    rw [hp z, norm_neg]
  have hNIm : Function.Periodic (fun z => ‖f z‖) ((b : ℂ) * I) := fun z => by
    change ‖f (z + (b : ℂ) * I)‖ = ‖f z‖
    rw [hq z]
  let g := fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hCont : Continuous g := by
    apply hDiff.continuous.comp
    try dsimp [g]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) hCont.continuousOn
  have hB : Bornology.IsBounded (range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    obtain ⟨x, hx, y, hy, he⟩ := exists_eq_on_period_rectangle (fun z => ‖f z‖) ha hb hNRe hNIm 0 0 w
    rw [he]
    exact hC (x, y) ⟨Ico_subset_Icc_self (by simpa only [zero_add] using hx),
      Ico_subset_Icc_self (by simpa only [zero_add] using hy)⟩
  have hConst := hDiff.apply_eq_apply_of_bounded hB (z + (a : ℂ)) z
  rw [hp z] at hConst
  have hz : f z = 0 := by linear_combination -hConst / 2
  exact sub_eq_zero.mp hz

/-- Lemma 3.2 in the antiferroelectric regime on the whole defining complex strip. -/
theorem complexMGF_referenceMeasure_eq_afK_zero (P : Parameters) (h : P.regime = .antiferroelectric)
    {z : ℂ} (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    ProbabilityTheory.complexMGF id (referenceMeasure P) z = afK P 0 z := by
  rw [complexMGF_referenceMeasure_eq_periodizedCosecant P h hz, periodizedCosecant_eq_thetaCosecant]
  simp only [afK, thetaCosecant, Nat.cast_zero, zero_add, one_mul, zero_mul]

end

end SixVertexJams.Spectral.Reference
