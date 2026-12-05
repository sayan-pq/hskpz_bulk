module

public import HalfSpaceKPZ.Polymer.AiryCrossover
public import HalfSpaceKPZ.Polymer.AiryContraction

/-! # The soft Airy feature operator is a contraction -/

public section

open Filter MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private noncomputable def crossoverContourWeight (κ a r : ℝ) : ℝ :=
  exp (-a*r)*sqrt (airyCrossoverWeight κ r)

private theorem crossoverContourWeight_sq (κ a r : ℝ) :
    crossoverContourWeight κ a r ^ 2 = exp ((-2*a)*r)*airyCrossoverWeight κ r := by
  unfold crossoverContourWeight
  rw [mul_pow,sq_sqrt (airyCrossoverWeight_nonneg _ _),← exp_natCast_mul]
  congr 2
  push_cast
  ring

private theorem crossoverContourWeight_sq_le_pos {κ a r : ℝ} :
    crossoverContourWeight κ a r ^ 2 ≤ exp ((-2*a)*r) := by
  rw [crossoverContourWeight_sq]
  exact mul_le_of_le_one_right (exp_nonneg _) (airyCrossoverWeight_le_one _ _)

private theorem crossoverContourWeight_sq_le_neg {κ a r : ℝ} :
    crossoverContourWeight κ a r ^ 2 ≤ exp ((κ-2*a)*r) := by
  rw [crossoverContourWeight_sq]
  refine (mul_le_mul_of_nonneg_left (airyCrossoverWeight_le_exp _ _) (exp_nonneg _)).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

private theorem memLp_crossoverContourWeight {κ a : ℝ} (ha : 0 < a) (hκ : 2*a < κ) :
    MemLp (crossoverContourWeight κ a) 2 (volume : Measure ℝ) := by
  have hc : Continuous (crossoverContourWeight κ a) := by
    unfold crossoverContourWeight
    exact (by fun_prop : Continuous (fun r : ℝ ↦ exp (-a*r))).mul
      (continuous_sqrt.comp (continuous_airyCrossoverWeight κ))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hI : IntegrableOn (fun r ↦ crossoverContourWeight κ a r ^ 2) (Iic 0 ∪ Ioi 0) := by
    rw [integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Iic (sub_pos.mpr hκ) 0).mono' (hc.pow 2).aestronglyMeasurable ?_
      exact Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact crossoverContourWeight_sq_le_neg
    · refine (integrableOn_exp_mul_Ioi (a := -2*a) (by linarith) 0).mono' (hc.pow 2).aestronglyMeasurable ?_
      exact Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact crossoverContourWeight_sq_le_pos
  simpa only [Iic_union_Ioi,integrableOn_univ] using hI

private theorem crossoverContourWeight_sq_le_one {κ a : ℝ} (ha : 0 < a) (hκ : 2*a < κ) (r : ℝ) :
    crossoverContourWeight κ a r ^ 2 ≤ 1 := by
  rcases le_total 0 r with hr | hr
  · exact crossoverContourWeight_sq_le_pos.trans (exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le hr]))
  · exact crossoverContourWeight_sq_le_neg.trans (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hκ).le hr))

/-- The logistic product preserves contractivity of the Airy operator. For
small positive contour displacement, the positive and negative feature tails
both remain square-integrable after exponential tilting. -/
theorem integral_sq_airyCrossoverFeature_le_norm_sq {κ : ℝ} (hκ : 4 ≤ κ) (s : ℝ)
    (z : Lp ℝ 2 (volume : Measure ℝ)) :
    (∫ x in Ioi s, ⟪airyCrossoverFeature κ x,z⟫_ℝ^2) ≤ ‖z‖^2 := by
  let v (r : ℝ) := sqrt (airyCrossoverWeight κ r)*z r
  have hSynthesis (x : ℝ) : ⟪airyCrossoverFeature κ x,z⟫_ℝ = airySynthesis v x := by
    rw [L2.inner_def,airySynthesis]
    exact integral_congr_ae ((coeFn_airyCrossoverFeature hκ x).mono fun r hr ↦ by
      change ⟪airyCrossoverFeature κ x r,z r⟫_ℝ = airyAi (x+r)*v r
      rw [Real.inner_apply,hr]; unfold v; ring)
  simp_rw [hSynthesis]
  apply integral_sq_airySynthesis_le_of_tilt_bound
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < κ/2 := eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (by positivity : 0 < κ/2))
  filter_upwards [hpos,hsmall] with a ha haκ
  let w := crossoverContourWeight κ a
  have hA : 2*a < κ := by linarith
  have hw : MemLp w 2 := memLp_crossoverContourWeight ha hA
  have hEq : airyTiltedInput a v = fun r ↦ ((w r*z r : ℝ):ℂ) := by
    funext r
    unfold airyTiltedInput v w crossoverContourWeight
    rw [mul_assoc]
  have hm : AEStronglyMeasurable (airyTiltedInput a v) := by
    rw [hEq]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable z))
  have hbound (r : ℝ) : ‖airyTiltedInput a v r‖^2 ≤ (z r)^2 := by
    rw [hEq,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (crossoverContourWeight_sq_le_one ha hA r)
  have hi₂ : Integrable (fun r ↦ ‖airyTiltedInput a v r‖^2) := by
    refine (Lp.memLp z).integrable_sq.mono' (hm.norm.pow _) (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound r
  refine ⟨?_,(memLp_two_iff_integrable_sq_norm hm).mpr hi₂,?_⟩
  · have hi := memLp_one_iff_integrable.mp (hw.mul (Lp.memLp z) : MemLp (fun r ↦ w r*z r) 1)
    rw [hEq]
    exact Complex.ofRealCLM.integrable_comp hi
  · rw [norm_sq_L2_eq_integral_sq]
    exact integral_mono hi₂ (Lp.memLp z).integrable_sq hbound

end HalfSpaceKPZ.Polymer
