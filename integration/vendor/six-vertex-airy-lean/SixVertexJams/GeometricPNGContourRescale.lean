import SixVertexJams.GeometricPNGExtendedKernel
import SixVertexJams.GeometricPNGCircularWave

/-! # Exact conversion from the finite circular kernel to its scaled form -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set
open scoped Module

noncomputable section

set_option maxHeartbeats 2000000

def pngEndpointMid (p q : ℕ) : ℝ := ((p : ℝ) + q)/2

def pngEndpointTime (p q : ℕ) : ℝ := ((p : ℝ) - q)/2

def pngAngularInterval : Set ℝ := Icc (-Real.pi) Real.pi

def pngUnscaledPositiveIntegrand (a : ℝ) (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ)
    (r s : ℝ) (z : ℝ × ℝ) : ℂ :=
  (pngAngularInterval ×ˢ pngAngularInterval).indicator (fun z =>
    let Z := Complex.exp (pngVerticalCoordinate r z.1)
    let W := Complex.exp (pngVerticalCoordinate s z.2)
    pngCircularWave a p q x Z * pngCircularWave a q' p' y W / (1 - (Z*W)⁻¹)) z

def pngUnscaledPositiveKernel (a : ℝ) (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ) (r s : ℝ) : ℝ :=
  (∫ z : ℝ × ℝ, pngUnscaledPositiveIntegrand a p q x p' q' y r s z).re/(2*Real.pi)^2

def pngUnscaledTransition (a : ℝ) (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ) (r : ℝ) : ℝ :=
  (∫ t : ℝ, pngAngularInterval.indicator (fun t =>
    let Z := Complex.exp (pngVerticalCoordinate r t)
    pngCircularWave a p q x Z / pngCircularWave a p' q' y Z) t).re/(2*Real.pi)

private theorem mem_pngAngularInterval_smul {ε t : ℝ} (hε : 0 < ε) :
    ε*t ∈ pngAngularInterval ↔ t ∈ Icc (-(Real.pi/ε)) (Real.pi/ε) := by
  change (-Real.pi ≤ ε*t ∧ ε*t ≤ Real.pi) ↔
    (-(Real.pi/ε) ≤ t ∧ t ≤ Real.pi/ε)
  rw [← abs_le, ← abs_le, abs_mul, abs_of_pos hε, le_div_iff₀' hε]

private theorem pngVerticalCoordinate_mul (ε c t : ℝ) :
    (ε : ℂ) * pngVerticalCoordinate c t = pngVerticalCoordinate (ε*c) (ε*t) := by
  unfold pngVerticalCoordinate
  push_cast
  ring

private theorem pngVerticalCoordinate_re (r t : ℝ) : (pngVerticalCoordinate r t).re = r := by
  simp [pngVerticalCoordinate, Complex.mul_re]

private theorem pngCircularWave_eq_scaled_exp {a ε c : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hp : a * Real.exp (ε*c) < 1) (hm : a*Real.exp (-(ε*c)) < 1)
    (p q : ℕ) (x : ℤ) (t : ℝ) :
    Complex.exp (pngPhase a (pngEndpointMid p q) (pngEndpointTime p q) (x : ℝ)
        ((ε : ℂ) * pngVerticalCoordinate c t)) =
      pngCircularWave a p q x (Complex.exp (pngVerticalCoordinate (ε*c) (ε*t))) := by
  rw [pngVerticalCoordinate_mul]
  apply exp_pngPhase_eq_pngCircularWave ha ha'
  · rwa [pngVerticalCoordinate_re]
  · rwa [pngVerticalCoordinate_re]

/-- The rescaled double contour is the original two circular integrals
divided by the lattice spacing. This holds on independently moved circles. -/
theorem pngScaledPositiveKernel_eq_unscaled {a ε c d : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hε : 0 < ε) (hc₁ : a * Real.exp (ε*c) < 1) (hc₂ : a * Real.exp (-(ε*c)) < 1)
    (hd₁ : a * Real.exp (ε*d) < 1) (hd₂ : a * Real.exp (-(ε*d)) < 1)
    (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ) :
    pngScaledPositiveKernel a (pngEndpointMid p q) (pngEndpointTime p q) x
        (pngEndpointMid p' q') (pngEndpointTime p' q') y ε c d =
      pngUnscaledPositiveKernel a p q x p' q' y (ε*c) (ε*d) / ε := by
  let F := pngUnscaledPositiveIntegrand a p q x p' q' y (ε*c) (ε*d)
  have hm : pngEndpointMid q' p' = pngEndpointMid p' q' := by unfold pngEndpointMid; ring
  have hu : pngEndpointTime q' p' = -pngEndpointTime p' q' := by unfold pngEndpointTime; ring
  have hPt (z : ℝ × ℝ) :
      pngContourIntegrand a (pngEndpointMid p q) (pngEndpointTime p q) x ε c z.1 *
      pngContourIntegrand a (pngEndpointMid p' q') (-pngEndpointTime p' q') y ε d z.2 *
      pngScaledContourDenominator ε c d z.1 z.2 = (ε : ℂ) * F (ε • z) := by
    have hE₁ := mem_pngAngularInterval_smul (t := z.1) hε
    have hE₂ := mem_pngAngularInterval_smul (t := z.2) hε
    change (ε*z.1 ∈ pngAngularInterval ↔ _) at hE₁
    change (ε*z.2 ∈ pngAngularInterval ↔ _) at hE₂
    unfold F pngUnscaledPositiveIntegrand pngContourIntegrand
    change _ = (ε : ℂ) * (pngAngularInterval ×ˢ pngAngularInterval).indicator _ (ε*z.1, ε*z.2)
    by_cases hA : z.1 ∈ Icc (-(Real.pi/ε)) (Real.pi/ε)
    · by_cases hB : z.2 ∈ Icc (-(Real.pi/ε)) (Real.pi/ε)
      · have hRect : (ε*z.1, ε*z.2) ∈ pngAngularInterval ×ˢ pngAngularInterval :=
          ⟨hE₁.mpr hA,hE₂.mpr hB⟩
        rw [indicator_of_mem hA, indicator_of_mem hB, indicator_of_mem hRect]
        change Complex.exp (pngPhase a _ _ _ ((ε : ℂ) * pngVerticalCoordinate c z.1)) * _ * _ = _
        rw [pngCircularWave_eq_scaled_exp ha ha' hc₁ hc₂ p q x z.1, ← hm, ← hu]
        change _ * Complex.exp (pngPhase a _ _ _ ((ε : ℂ) * pngVerticalCoordinate d z.2)) * _ = _
        rw [pngCircularWave_eq_scaled_exp ha ha' hd₁ hd₂ q' p' y z.2]
        rw [pngScaledContourDenominator, neg_mul, Complex.exp_neg, mul_add,
          pngVerticalCoordinate_mul, pngVerticalCoordinate_mul, Complex.exp_add]
        ring
      · have hn : (ε*z.1, ε*z.2) ∉ pngAngularInterval ×ˢ pngAngularInterval :=
          fun h => hB (hE₂.mp h.2)
        rw [indicator_of_notMem hB, indicator_of_notMem hn, mul_zero, zero_mul, mul_zero]
    · have hn : (ε*z.1, ε*z.2) ∉ pngAngularInterval ×ˢ pngAngularInterval :=
        fun h => hA (hE₁.mp h.1)
      rw [indicator_of_notMem hA, indicator_of_notMem hn, zero_mul, zero_mul, mul_zero]
  unfold pngScaledPositiveKernel pngUnscaledPositiveKernel
  simp_rw [hPt]
  rw [integral_const_mul, Measure.integral_comp_smul _ _ _, Module.finrank_prod, Module.finrank_self,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
  change ((ε : ℂ) * (ε^2)⁻¹ • ∫ x, F x).re / (2*Real.pi)^2 = _
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change ε*(ε^2)⁻¹ * (∫ z, F z).re / (2*Real.pi)^2 = _
  field_simp [hε.ne']
  ring

/-- The unshifted forward transition, divided by the lattice spacing,
matches the scaled Fourier integral exactly. -/
theorem pngScaledTransition_eq_unscaled {a ε : ℝ} (ha : 0 < a) (ha' : a < 1) (hε : 0 < ε)
    (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ) :
    pngScaledTransition a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y ε =
      pngUnscaledTransition a p q x p' q' y 0 / ε := by
  let F (t : ℝ) := pngAngularInterval.indicator (fun t =>
    let Z := Complex.exp (pngVerticalCoordinate 0 t)
    pngCircularWave a p q x Z / pngCircularWave a p' q' y Z) t
  have hc₁ : a * Real.exp (ε*0) < 1 := by simpa
  have hc₂ : a * Real.exp (-(ε*0)) < 1 := by simpa
  have hPt (t : ℝ) :
      pngTransitionIntegrand a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y ε t = F (ε*t) := by
    have hE := mem_pngAngularInterval_smul (t := t) hε
    unfold F pngTransitionIntegrand
    by_cases hA : t ∈ Icc (-(Real.pi/ε)) (Real.pi/ε)
    · rw [indicator_of_mem hA, indicator_of_mem (hE.mpr hA), Complex.exp_sub]
      have hZ : (ε : ℂ) * ((t : ℂ)*Complex.I) = (ε : ℂ) * pngVerticalCoordinate 0 t := by
        simp only [pngVerticalCoordinate, Complex.ofReal_zero, zero_add]
      rw [hZ, pngCircularWave_eq_scaled_exp ha ha' hc₁ hc₂ p q x t,
        pngCircularWave_eq_scaled_exp ha ha' hc₁ hc₂ p' q' y t, mul_zero]
    · rw [indicator_of_notMem hA, indicator_of_notMem (fun he => hA (hE.mp he))]
  unfold pngScaledTransition pngUnscaledTransition
  simp_rw [hPt]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hε),
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end

end SixVertexJams.GeometricLPP
