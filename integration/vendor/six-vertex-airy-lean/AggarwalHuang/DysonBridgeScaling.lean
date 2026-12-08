import AggarwalHuang.DysonBridgeMixture
import SixVertexJams.DysonMotionScaling

/-!
# Dilation of a Dyson bridge marginal
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem dysonBridgeDensity_eq_transitionQuotient {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {x w z : Fin n → ℝ}
    (hx : Monotone x) (hz : StrictMono z) :
    dysonBridgeDensity s t x w z =
      chamberHeatDensity s x w*chamberHeatDensity t w z/chamberHeatDensity (s+t) x z := by
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hz.injective
  have hP := normalizedHeatKernel_pos_of_monotone (add_pos hs ht) hx hz.monotone
  unfold dysonBridgeDensity chamberHeatDensity
  field_simp [hv,hP.ne']

theorem dysonBridgeDensity_scale {n : ℕ} {c s t : ℝ}
    (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) {x w z : Fin n → ℝ}
    (hx : Monotone x) (hw : Monotone w) (hz : StrictMono z) :
    dysonBridgeDensity (c^2*s) (c^2*t) (fun i => c*x i) (fun i => c*w i) (fun i => c*z i) =
      c⁻¹^n*dysonBridgeDensity s t x w z := by
  have hs' := mul_pos (sq_pos_of_pos hc) hs
  have ht' := mul_pos (sq_pos_of_pos hc) ht
  have hx' : Monotone (fun i => c*x i) := fun _ _ h => (mul_le_mul_of_nonneg_left (hx h) hc.le)
  have hz' : StrictMono (fun i => c*z i) := fun _ _ h => (mul_lt_mul_of_pos_left (hz h) hc)
  rw [dysonBridgeDensity_eq_transitionQuotient hs' ht' hx' hz',
    dysonBridgeDensity_eq_transitionQuotient hs ht hx hz,
    show c^2*s+c^2*t = c^2*(s+t) by ring,chamberHeatDensity_scale hc hs hx hw,
    chamberHeatDensity_scale hc ht hw hz.monotone,chamberHeatDensity_scale hc (add_pos hs ht) hx hz.monotone]
  have hP : 0 < chamberHeatDensity (s+t) x z :=
    mul_pos (normalizedHeatKernel_pos_of_monotone (add_pos hs ht) hx hz.monotone)
      (sq_pos_of_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hz.injective))
  have hC : c⁻¹^n ≠ 0 := (pow_pos (inv_pos.mpr hc) _).ne'
  field_simp [hC,hP.ne']

theorem dysonBridgeMarginalMeasure_map_mul {n : ℕ} {c s t : ℝ}
    (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) (x z : closedChamber n)
    (hz : StrictMono z.val) :
    (dysonBridgeMarginalMeasure s t x z).map (fun w i => c*w i) =
      dysonBridgeMarginalMeasure (c^2*s) (c^2*t)
        (scaleChamberPoint c hc.le x) (scaleChamberPoint c hc.le z) := by
  let μ := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  let g (w : Fin n → ℝ) : Fin n → ℝ := fun i => c*w i
  let a := ENNReal.ofReal (c⁻¹^n)
  let b := ENNReal.ofReal (c^n)
  let D₀ (w : Fin n → ℝ) := ENNReal.ofReal (dysonBridgeDensity s t x.val w z.val)
  let D (w : Fin n → ℝ) :=
    ENNReal.ofReal (dysonBridgeDensity (c^2*s) (c^2*t) (g x.val) w (g z.val))
  have hg : Measurable g :=
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  have hD : Measurable D :=
    ((measurable_dysonBridgeDensity (mul_pos (sq_pos_of_pos hc) hs)
      (mul_pos (sq_pos_of_pos hc) ht) (g x.val)).comp
      (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hab : a*b = 1 := by
    dsimp only [a,b]
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hc.le) _),← mul_pow,
      inv_mul_cancel₀ hc.ne',one_pow,ENNReal.ofReal_one]
  have hScale : D₀ =ᵐ[μ] (fun w => b*D w) ∘ g := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ)))
      (isOpen_strictChamber n).measurableSet] with w hw
    change D₀ w = b*D (g w)
    unfold D
    rw [dysonBridgeDensity_scale hc hs ht x.property (show StrictMono w from hw).monotone hz,
      ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hc.le) _)]
    change D₀ w = b*(a*D₀ w)
    rw [← mul_assoc,mul_comm b a,hab,one_mul]
  have hμ : μ.map g = a • μ := chamberVolume_map_mul hc
  change (μ.withDensity D₀).map g = μ.withDensity D
  have hbD : Measurable (fun w => b * D w) := measurable_const.mul hD
  rw [withDensity_congr_ae hScale,map_withDensity_comp hg hbD,hμ,
    withDensity_smul_measure]
  change a • μ.withDensity (b • D) = μ.withDensity D
  rw [withDensity_smul b hD,smul_smul,hab,one_smul]

end

end AggarwalHuang
