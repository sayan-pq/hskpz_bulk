import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A probability law cannot absorb an independent real shift

The characteristic function is nonzero near zero. Equality under an
independent translation forces the characteristic function of the
translation to equal one on this neighborhood.
-/

namespace SixVertexJams

open MeasureTheory Filter Set
open scoped Topology MeasureTheory

noncomputable section

private def realCharacteristicIntegrand (t x : ℝ) : ℂ := Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)

private theorem norm_realCharacteristicIntegrand (t x : ℝ) :
    ‖realCharacteristicIntegrand t x‖ = 1 := by
  simp [realCharacteristicIntegrand, Complex.norm_exp, Complex.mul_re]

private theorem continuous_charFun_real (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (charFun μ) := by
  have h : charFun μ = fun t => ∫ x, realCharacteristicIntegrand t x ∂μ :=
    funext fun t => charFun_apply_real t
  rw [h]
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro t
    exact ((by unfold realCharacteristicIntegrand; fun_prop :
      Continuous (realCharacteristicIntegrand t))).measurable.aestronglyMeasurable
  · exact fun t => Eventually.of_forall fun x => (norm_realCharacteristicIntegrand t x).le
  · exact Eventually.of_forall fun _ => by unfold realCharacteristicIntegrand; fun_prop

private theorem ae_cos_eq_one_of_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t : ℝ} (h : charFun ν t = 1) : ∀ᵐ x ∂ν, Real.cos (t * x) = 1 := by
  let F := realCharacteristicIntegrand t
  have hF : Continuous F := by unfold F realCharacteristicIntegrand; fun_prop
  have hInt : Integrable F ν := by
    apply (integrable_const (1 : ℝ)).mono' hF.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun x => (norm_realCharacteristicIntegrand t x).le
  have hCos : ∀ x : ℝ, (F x).re = Real.cos (t * x) := by
    intro x
    simp [F, realCharacteristicIntegrand, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hI : Integrable (fun x => Real.cos (t * x)) ν := by
    apply (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t * x)
  have hp : (∫ x, Real.cos (t * x) ∂ν) = 1 := by
    rw [charFun_apply_real] at h
    have h := congrArg Complex.re h
    change (∫ x, F x ∂ν).re = 1 at h
    have hR : (∫ x, (F x).re ∂ν) = (∫ x, F x ∂ν).re := integral_re hInt
    rw [← hR] at h
    simpa only [hCos] using h
  have hs : Integrable (fun x => 1 - Real.cos (t * x)) ν := (integrable_const _).sub hI
  have hNonneg : ∀ x : ℝ, 0 ≤ 1 - Real.cos (t * x) := fun _ => sub_nonneg.mpr (Real.cos_le_one _)
  have hz : (∫ x, 1 - Real.cos (t * x) ∂ν) = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hI, hp]
    simp
  have hZero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hNonneg) hs).mp hz
  exact hZero.mono fun x hx => (sub_eq_zero.mp hx).symm

/-- If adding an independent real variable leaves a probability law
invariant, the added variable is zero almost surely. -/
theorem convolution_eq_self_right_eq_dirac (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hConv : μ ∗ ν = μ) :
    ν = Measure.dirac 0 := by
  have hZero : charFun μ 0 = 1 := by simp [Measure.real]
  let G : Set ℝ := {t | charFun μ t ≠ 0}
  have hG : IsOpen G := isOpen_ne_fun (continuous_charFun_real μ) continuous_const
  have hG₀ : 0 ∈ G := by simp [G, hZero]
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds hG₀)
  let t (n : ℕ) := δ / 2 / (n + 1 : ℝ)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hCF (n : ℕ) : charFun ν (t n) = 1 := by
    have hRadius : (t n) ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (ht n)]
      dsimp only [t]
      apply (div_lt_iff₀ (by positivity : 0 < (n + 1 : ℝ))).mpr
      have hh := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ n + 1 by linarith only [Nat.cast_nonneg (α := ℝ) n]) hδ.le
      linarith only [hδ, hh]
    have hNe : charFun μ (t n) ≠ 0 := hBall hRadius
    have h := charFun_conv (μ := μ) (ν := ν) (t n)
    rw [hConv] at h
    exact mul_left_cancel₀ hNe (h.symm.trans (mul_one _).symm)
  have hCos : ∀ᵐ x ∂ν, ∀ n : ℕ, Real.cos (t n * x) = 1 :=
    ae_all_iff.mpr fun n => ae_cos_eq_one_of_charFun ν (hCF n)
  have hT : Tendsto t atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa only [t, div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hN).const_mul (δ / 2)
  have hId : (id : ℝ → ℝ) =ᵐ[ν] fun _ => 0 := by
    filter_upwards [hCos] with x hx
    have hs : Tendsto (fun n => |t n * x|) atTop (𝓝 0) := by
      simpa only [zero_mul, abs_zero] using (hT.mul_const x).abs
    obtain ⟨n, hn⟩ := (hs.eventually_lt_const Real.two_pi_pos).exists
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hn
    have h := (Real.cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp (hx n)
    exact (mul_eq_zero.mp h).resolve_left (ht n).ne'
  calc
    ν = ν.map id := Measure.map_id.symm
    _ = ν.map (fun _ => 0) := Measure.map_congr hId
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

end

end SixVertexJams
