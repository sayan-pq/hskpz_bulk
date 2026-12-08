import SixVertexJams.GeometricPNGTransitionLimit
import SixVertexJams.AiryGaussianComplement

/-! # The extended Airy kernel from homogeneous geometric contours -/

namespace SixVertexJams.GeometricLPP

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def pngScaledPositiveKernel (a n u x n' u' y ε c d : ℝ) : ℝ :=
  (∫ z : ℝ × ℝ, pngContourIntegrand a n u x ε c z.1 *
    pngContourIntegrand a n' (-u') y ε d z.2 *
    pngScaledContourDenominator ε c d z.1 z.2).re / (2*Real.pi)^2

def pngScaledExtendedKernel (a n u x n' u' y ε c d : ℝ) : ℝ :=
  pngScaledPositiveKernel a n u x n' u' y ε c d -
    if u < u' then pngScaledTransition a n u x n' u' y ε else 0

private theorem tendsto_pngContourIntegrand {ι : Type*} {l : Filter ι} {a : ℝ}
    (ha : 0 < a) (ha' : a < 1)
    {ε n u x : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m)
    (hn : Tendsto (fun m => n m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ ξ : ℝ} (hu : Tendsto (fun m => u m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hx : Tendsto (fun m => (x m - pngHeightConstant a * n m) * ε m) l (𝓝 (ξ - τ^2))) (c t : ℝ) :
    Tendsto (fun m => pngContourIntegrand a (n m) (u m) (x m) (ε m) c t) l (𝓝 (pngAiryFactor τ ξ c t)) := by
  have hp := Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_pngPhase ha ha' he hε hn hu hx (pngVerticalCoordinate c t))
  apply hp.congr'
  have hts : Tendsto (fun m => ε m * |t|) l (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const |t|
  filter_upwards [hε, hts.eventually (gt_mem_nhds Real.pi_pos)] with m hm ht
  have hIn : t ∈ Icc (-(Real.pi / ε m)) (Real.pi / ε m) :=
    abs_le.mp (le_of_lt ((lt_div_iff₀' hm).mpr ht))
  rw [pngContourIntegrand, indicator_of_mem hIn]
  rfl

/-- The positive contour term converges with an independent midpoint
and signed difference for each of the two rectangular endpoints. -/
theorem tendsto_pngScaledPositiveKernel {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hc : 0 < c) (hd : 0 < d)
    {ε n₁ u₁ x₁ n₂ u₂ x₂ : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m)
    (hn₁p : ∀ᶠ m in l, 0 ≤ n₁ m) (hn₂p : ∀ᶠ m in l, 0 ≤ n₂ m)
    (hn₁ : Tendsto (fun m => n₁ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    (hn₂ : Tendsto (fun m => n₂ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ σ x y : ℝ}
    (hu₁ : Tendsto (fun m => u₁ m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hu₂ : Tendsto (fun m => u₂ m * (ε m)^2) l (𝓝 (σ / pngQuadraticConstant a)))
    (hx₁ : Tendsto (fun m => (x₁ m - pngHeightConstant a * n₁ m) * ε m) l (𝓝 (x - τ^2)))
    (hx₂ : Tendsto (fun m => (x₂ m - pngHeightConstant a * n₂ m) * ε m) l (𝓝 (y - σ^2)))
    (hτ : τ < c) (hσ : -σ < d)
    (hDecay₁ : 0 < (pngCubicConstant a)⁻¹ * a * c / (1 + 2 * pngAngularRate b) -
      |τ / pngQuadraticConstant a| * pngAngularRate b)
    (hDecay₂ : 0 < (pngCubicConstant a)⁻¹ * a * d / (1 + 2 * pngAngularRate b) -
      |σ / pngQuadraticConstant a| * pngAngularRate b) :
    Tendsto (fun m => pngScaledPositiveKernel a (n₁ m) (u₁ m) (x₁ m) (n₂ m) (u₂ m) (x₂ m) (ε m) c d) l
      (𝓝 (pngAiryGauge τ x * pngAiryGauge (-σ) y *
        ∫ v in Ioi (0 : ℝ), Real.exp (v * (σ-τ)) * Airy.ai (x+v) * Airy.ai (y+v))) := by
  have hu₂' : Tendsto (fun m => (-u₂ m) * (ε m)^2) l (𝓝 (-σ / pngQuadraticConstant a)) := by
    simpa only [neg_mul, neg_div] using hu₂.neg
  have hx₂' : Tendsto (fun m => (x₂ m - pngHeightConstant a * n₂ m) * ε m) l (𝓝 (y - (-σ)^2)) := by
    simpa only [neg_sq] using hx₂
  have hDecay₂' : 0 < (pngCubicConstant a)⁻¹ * a * d / (1 + 2 * pngAngularRate b) -
      |-σ / pngQuadraticConstant a| * pngAngularRate b := by simpa only [neg_div, abs_neg] using hDecay₂
  obtain ⟨A,hA,D,hD,hDom⟩ :=
    eventually_pngContourIntegrand_gaussian ha hab hb hc he hε hn₁p hn₁ hu₁ hx₁ hDecay₁
  obtain ⟨B,hB,E,hE,hDom'⟩ :=
    eventually_pngContourIntegrand_gaussian ha hab hb hd he hε hn₂p hn₂ hu₂' hx₂' hDecay₂'
  have hI := tendsto_pngDoubleContour he hε (add_pos hc hd)
    (fun m => measurable_pngContourIntegrand a (n₁ m) (u₁ m) (x₁ m) (ε m) c)
    (fun m => measurable_pngContourIntegrand a (n₂ m) (-u₂ m) (x₂ m) (ε m) d)
    (tendsto_pngContourIntegrand ha (hab.trans hb) he hε hn₁ hu₁ hx₁ c)
    (tendsto_pngContourIntegrand ha (hab.trans hb) he hε hn₂ hu₂' hx₂' d)
    hA.le hB.le hD hE hDom hDom'
  have h := (Complex.continuous_re.continuousAt.tendsto.comp hI).div_const ((2*Real.pi)^2)
  rw [integral_pngAiry_double τ σ x y c d hc hd hτ hσ] at h
  exact h

private theorem integrable_pngAiryPair_full {τ σ : ℝ} (hτ : τ < σ) (x y : ℝ) :
    Integrable (fun v : ℝ => Real.exp (v*(σ-τ)) * Airy.ai (x+v) * Airy.ai (y+v)) := by
  let f (v : ℝ) := Real.exp (v*(σ-τ)) * Airy.ai (x+v) * Airy.ai (y+v)
  let D := σ-τ
  have hD : 0 < D := sub_pos.mpr hτ
  have hn : IntegrableOn f (Iio 0) := by
    simpa only [if_neg (not_le.mpr hτ), f] using Airy.extendedKernel_integrable τ x σ y
  obtain ⟨K,hK,hK'⟩ := Airy.exists_ai_exp_bound hD
  have hp : IntegrableOn f (Ioi 0) := by
    have hM : Measurable f := by
      unfold f
      exact ((by fun_prop : Measurable (fun v : ℝ => Real.exp (v*(σ-τ)))).mul
        (Airy.measurable_ai.comp (by fun_prop))).mul (Airy.measurable_ai.comp (by fun_prop))
    let B := K*K*Real.exp (-D*(x+y))
    have hA := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hD) 0).const_mul B
    apply hA.mono' hM.aestronglyMeasurable
    apply ae_of_all
    intro v
    have hv : |f v| ≤
        Real.exp (v*D) * (K * Real.exp (-D*(x+v))) * (K * Real.exp (-D*(y+v))) := by
      simp only [f, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hK' _) (Real.exp_pos _).le)
        (hK' _) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg hK (Real.exp_pos _).le))
    rw [Real.norm_eq_abs]
    apply hv.trans_eq
    unfold B
    have hEq : v*D + (-D*(x+v) + -D*(y+v)) = -D*(x+y)+(-D)*v := by ring
    have he : Real.exp (v*D) * (K*Real.exp (-D*(x+v))) * (K*Real.exp (-D*(y+v))) =
        K*K*Real.exp (v*D + (-D*(x+v) + -D*(y+v))) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    rw [he, hEq, Real.exp_add]
    ring
  have hn' : IntegrableOn f (Iic 0) := hn.congr_set_ae Iio_ae_eq_Iic.symm
  change Integrable f
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hn'.union hp

private theorem pngAiryPositive_sub_gaussian {τ σ : ℝ} (ht : τ < σ) (x y : ℝ) :
    pngAiryGauge τ x * pngAiryGauge (-σ) y *
        (∫ v in Ioi (0 : ℝ), Real.exp (v*(σ-τ)) * Airy.ai (x+v) * Airy.ai (y+v)) -
      Real.sqrt (Real.pi/(σ-τ)) / (2*Real.pi) * Real.exp (-(y-x+τ^2-σ^2)^2/(4*(σ-τ))) =
    pngAiryGauge τ x * pngAiryGauge (-σ) y * Airy.extendedKernel τ x σ y := by
  let f (v : ℝ) := Real.exp (v*(σ-τ)) * Airy.ai (x+v) * Airy.ai (y+v)
  have hi : Integrable f := integrable_pngAiryPair_full ht x y
  have hSplit : (∫ v in Ioi (0 : ℝ), f v) + (∫ v in Iio (0 : ℝ), f v) = ∫ v : ℝ, f v := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic, ← compl_Ioi]
    exact integral_add_compl measurableSet_Ioi hi
  have hI := Airy.integral_exp_mul_ai_mul_ai (sub_pos.mpr ht) x y
  have hG : pngAiryGauge τ x * pngAiryGauge (-σ) y * (∫ v : ℝ, f v) =
      Real.sqrt (Real.pi/(σ-τ)) / (2*Real.pi) * Real.exp (-(y-x+τ^2-σ^2)^2/(4*(σ-τ))) := by
    have hI' : (∫ v : ℝ, f v) = Real.sqrt (Real.pi/(σ-τ)) / (2*Real.pi) *
        Real.exp ((σ-τ)^3/12 - (σ-τ)*(x+y)/2 - (x-y)^2/(4*(σ-τ))) := by
      simpa only [f, mul_comm (σ-τ)] using hI
    rw [hI', pngAiryGauge, pngAiryGauge]
    have hEq : τ^3/3-x*τ + ((-σ)^3/3-y*(-σ)) +
        ((σ-τ)^3/12 - (σ-τ)*(x+y)/2 - (x-y)^2/(4*(σ-τ))) =
        -(y-x+τ^2-σ^2)^2/(4*(σ-τ)) := by
      field_simp [(sub_pos.mpr ht).ne']
      ring
    rw [← hEq, Real.exp_add, Real.exp_add (x := τ^3/3-x*τ)]
    ring
  rw [Airy.extendedKernel, if_neg (not_le.mpr ht), ← hG, ← hSplit]
  change _ * (∫ v in Ioi (0 : ℝ), f v) - _ * ((∫ v in Ioi (0 : ℝ), f v) +
    ∫ v in Iio (0 : ℝ), f v) = _ * (-(∫ v in Iio (0 : ℝ), f v))
  ring

/-- Pointwise soft-edge convergence of the full homogeneous geometric
kernel to the extended Airy kernel, including the forward subtraction. -/
theorem tendsto_pngScaledExtendedKernel {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hc : 0 < c) (hd : 0 < d)
    {ε n₁ u₁ x₁ n₂ u₂ x₂ : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m)
    (hn₁p : ∀ᶠ m in l, 0 ≤ n₁ m) (hn₂p : ∀ᶠ m in l, 0 ≤ n₂ m)
    (hn₁ : Tendsto (fun m => n₁ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    (hn₂ : Tendsto (fun m => n₂ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ σ x y : ℝ}
    (hu₁ : Tendsto (fun m => u₁ m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hu₂ : Tendsto (fun m => u₂ m * (ε m)^2) l (𝓝 (σ / pngQuadraticConstant a)))
    (hx₁ : Tendsto (fun m => (x₁ m - pngHeightConstant a * n₁ m) * ε m) l (𝓝 (x - τ^2)))
    (hx₂ : Tendsto (fun m => (x₂ m - pngHeightConstant a * n₂ m) * ε m) l (𝓝 (y - σ^2)))
    (hτ : τ < c) (hσ : -σ < d)
    (hDecay₁ : 0 < (pngCubicConstant a)⁻¹ * a * c / (1 + 2 * pngAngularRate b) -
      |τ / pngQuadraticConstant a| * pngAngularRate b)
    (hDecay₂ : 0 < (pngCubicConstant a)⁻¹ * a * d / (1 + 2 * pngAngularRate b) -
      |σ / pngQuadraticConstant a| * pngAngularRate b)
    (hOrder : ∀ᶠ m in l, (u₁ m < u₂ m ↔ τ < σ)) :
    Tendsto (fun m => pngScaledExtendedKernel a (n₁ m) (u₁ m) (x₁ m) (n₂ m) (u₂ m) (x₂ m) (ε m) c d) l
      (𝓝 (pngAiryGauge τ x * pngAiryGauge (-σ) y * Airy.extendedKernel τ x σ y)) := by
  have hP := tendsto_pngScaledPositiveKernel ha hab hb hc hd he hε hn₁p hn₂p hn₁ hn₂ hu₁ hu₂ hx₁ hx₂
    hτ hσ hDecay₁ hDecay₂
  by_cases ht : τ < σ
  · have hT := tendsto_pngScaledTransition ha (hab.trans hb) he hε hn₁ hn₂ hu₁ hu₂ hx₁ hx₂ ht
    have h := hP.sub hT
    rw [pngAiryPositive_sub_gaussian ht x y] at h
    apply h.congr'
    filter_upwards [hOrder] with m hm
    rw [pngScaledExtendedKernel, if_pos (hm.mpr ht)]
  · have hEq : Airy.extendedKernel τ x σ y =
        ∫ v in Ioi (0 : ℝ), Real.exp (v*(σ-τ)) * Airy.ai (x+v) * Airy.ai (y+v) := by
      rw [Airy.extendedKernel, if_pos (not_lt.mp ht)]
    rw [← hEq] at hP
    apply hP.congr'
    filter_upwards [hOrder] with m hm
    rw [pngScaledExtendedKernel, if_neg (ht ∘ hm.mp), sub_zero]

end

end SixVertexJams.GeometricLPP
