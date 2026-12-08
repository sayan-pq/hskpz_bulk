import SixVertexJams.ClosedBrownianBridge
import SixVertexJams.HeatConvolution
import SixVertexJams.DysonMotionMeasure

/-!
# Conditioning the Dyson transition on a zero right endpoint
-/

namespace SixVertexJams.Dyson

open Set Matrix Filter MeasureTheory Brownian
open scoped BigOperators Topology ENNReal

noncomputable section

def zeroHeatNormalizer (n : ℕ) (t : ℝ) : ℝ :=
  ∏ j : Fin n, t⁻¹ ^ j.val / (j.val.factorial : ℝ)

theorem normalizedHeatKernel_zero_right_eq {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    normalizedHeatKernel t x (fun _ => 0) =
      (∏ i, heatDensity t (-(x i))) * zeroHeatNormalizer n t := by
  rw [normalizedHeatKernel, Newton.det_exponentialMatrix_zero_right]
  simp [heatGauge, heatCommon, heatDensity, zeroHeatNormalizer]

theorem determinant_vandermonde_scale {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    (vandermonde (fun i => a * x i)).det =
      (vandermonde x).det * ∏ j : Fin n, a ^ j.val := by
  have he : vandermonde (fun i => a * x i) =
      vandermonde x * diagonal (fun j : Fin n => a ^ j.val) := by
    ext i j
    simp only [vandermonde, of_apply, mul_diagonal, mul_pow]
    ring
  rw [he, det_mul, det_diagonal]

private theorem det_heatMatrix_zero_bridge {n : ℕ} {u b : ℝ} (hu : 0 < u) (hb : 0 < b)
    (x z : Fin n → ℝ) :
    (heatMatrix u x z).det * (∏ j, heatDensity b (-(z j))) =
      (∏ i, heatDensity (u + b) (-(x i))) *
        (heatMatrix (u * b / (u + b)) (fun i => b / (u + b) * x i) z).det := by
  let u' := u * b / (u + b)
  let a := b / (u + b)
  have he : heatMatrix u x z * diagonal (fun j => heatDensity b (-(z j))) =
      diagonal (fun i => heatDensity (u + b) (-(x i))) * heatMatrix u' (fun i => a * x i) z := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, heatMatrix, ← zero_sub]
    have h := heatDensity_mul_eq u b (x i) 0 (z j) hu hb
    simpa only [zero_mul, mul_zero, add_zero, div_mul_eq_mul_div, u', a] using h
  have h := congrArg Matrix.det he
  simpa only [det_mul, det_diagonal] using h

private theorem zeroHeatNormalizer_scale (n : ℕ) {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    (∏ j : Fin n, (b / (u + b)) ^ j.val) * zeroHeatNormalizer n b =
      zeroHeatNormalizer n (u + b) := by
  unfold zeroHeatNormalizer
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  field_simp [hb.ne', (add_pos hu hb).ne']

private theorem normalizedHeatKernel_zero_bridge_factor_strict {n : ℕ} {u b : ℝ}
    (hu : 0 < u) (hb : 0 < b) {x z : Fin n → ℝ} (hx : StrictMono x) (hz : StrictMono z) :
    normalizedHeatKernel u x z * normalizedHeatKernel b z (fun _ => 0) =
      normalizedHeatKernel (u * b / (u + b)) (fun i => b / (u + b) * x i) z *
        normalizedHeatKernel (u + b) x (fun _ => 0) := by
  let a := b / (u + b)
  let v := u * b / (u + b)
  have hv : 0 < v := div_pos (mul_pos hu hb) (add_pos hu hb)
  have hx0 : (vandermonde x).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hx.injective
  have hz0 : (vandermonde z).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hz.injective
  have hDet := det_heatMatrix_zero_bridge hu hb x z
  change (heatMatrix u x z).det * ∏ j, heatDensity b (-(z j)) =
    (∏ i, heatDensity (u + b) (-(x i))) * (heatMatrix v (fun i => a * x i) z).det at hDet
  rw [det_heatMatrix_eq_vandermonde hu.ne', det_heatMatrix_eq_vandermonde hv.ne',
    determinant_vandermonde_scale] at hDet
  have hNorm : (∏ j : Fin n, a ^ j.val) * zeroHeatNormalizer n b = zeroHeatNormalizer n (u + b) :=
    zeroHeatNormalizer_scale n hu hb
  rw [normalizedHeatKernel_zero_right_eq, normalizedHeatKernel_zero_right_eq]
  apply mul_left_cancel₀ (mul_ne_zero hx0 hz0)
  calc
    _ = ((vandermonde x).det * (vandermonde z).det * normalizedHeatKernel u x z *
        ∏ j, heatDensity b (-(z j))) * zeroHeatNormalizer n b := by ring
    _ = _ := by
      rw [hDet, ← hNorm]
      ring

/-- A Dyson bridge with a zero terminal vector has the one-step Gaussian
bridge scaling in its normalized heat density, including from coalescence. -/
theorem normalizedHeatKernel_zero_bridge_factor {n : ℕ} {u b : ℝ}
    (hu : 0 < u) (hb : 0 < b) (x z : closedChamber n) :
    normalizedHeatKernel u x.val z.val * normalizedHeatKernel b z.val (fun _ => 0) /
      normalizedHeatKernel (u + b) x.val (fun _ => 0) =
        normalizedHeatKernel (u * b / (u + b)) (fun i => b / (u + b) * x.val i) z.val := by
  let a := b / (u + b)
  let v := u * b / (u + b)
  have hv : 0 < v := div_pos (mul_pos hu hb) (add_pos hu hb)
  apply (div_eq_iff (normalizedHeatKernel_zero_right_pos (add_pos hu hb) x.val).ne').mpr
  let xs (k : ℕ) := (strictBridgeEndpointApprox x k).val
  let zs (k : ℕ) := (strictBridgeEndpointApprox z k).val
  have hX : Tendsto xs atTop (𝓝 x.val) := tendsto_strictBridgeEndpointApprox x
  have hZ : Tendsto zs atTop (𝓝 z.val) := tendsto_strictBridgeEndpointApprox z
  have hLeft := ((continuous_normalizedHeatKernel_endpoints hu).tendsto (x.val, z.val)).comp
    (hX.prodMk_nhds hZ)
  have hZ0 := ((continuous_normalizedHeatKernel_endpoints hb).tendsto (z.val, (fun _ => 0 : Fin n → ℝ))).comp
    (hZ.prodMk_nhds tendsto_const_nhds)
  let s (y : Fin n → ℝ) : Fin n → ℝ := fun i => a * y i
  have hS : Continuous s := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hS' := (hS.tendsto x.val).comp hX
  have hRight := ((continuous_normalizedHeatKernel_endpoints hv).tendsto (s x.val, z.val)).comp
    (hS'.prodMk_nhds hZ)
  have hX0 := ((continuous_normalizedHeatKernel_endpoints (add_pos hu hb)).tendsto
    (x.val, (fun _ => 0 : Fin n → ℝ))).comp (hX.prodMk_nhds tendsto_const_nhds)
  apply tendsto_nhds_unique (hLeft.mul hZ0)
  refine (hRight.mul hX0).congr fun k => ?_
  exact (normalizedHeatKernel_zero_bridge_factor_strict hu hb
    (strictBridgeEndpointApprox x k).prop (strictBridgeEndpointApprox z k).prop).symm

def zeroChamberPoint (n : ℕ) : closedChamber n :=
  ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

def scaleChamberPoint {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (x : closedChamber n) : closedChamber n :=
  ⟨fun i => c * x.val i, fun _ _ h => mul_le_mul_of_nonneg_left (x.prop h) hc⟩

theorem continuous_scaleChamberPoint {n : ℕ} (c : ℝ) (hc : 0 ≤ c) :
    Continuous (scaleChamberPoint (n := n) c hc) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

theorem dysonBridgeMarginalMeasure_zero_eq_motion {n : ℕ} {u b : ℝ}
    (hu : 0 < u) (hb : 0 < b) (x : closedChamber n) :
    dysonBridgeMarginalMeasure u b x (zeroChamberPoint n) =
      dysonMotionMeasure (u * b / (u + b))
        (scaleChamberPoint (b / (u + b)) (div_nonneg hb.le (add_pos hu hb).le) x) := by
  change (volume.restrict (strictChamber n)).withDensity (fun z =>
      ENNReal.ofReal ((normalizedHeatKernel u x.val z * normalizedHeatKernel b z (fun _ => 0)) *
          (Matrix.vandermonde z).det ^ 2 /
        normalizedHeatKernel (u + b) x.val (fun _ => 0))) =
    (volume.restrict (strictChamber n)).withDensity (fun z => ENNReal.ofReal
      (normalizedHeatKernel (u * b / (u + b)) (fun i => b / (u + b) * x.val i) z *
        (Matrix.vandermonde z).det ^ 2))
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ)))
    (isOpen_strictChamber n).measurableSet] with z hz
  rw [mul_div_right_comm, normalizedHeatKernel_zero_bridge_factor hu hb x
    ⟨z, (show StrictMono z from hz).monotone⟩]

theorem dysonMotionMeasure_eq_midpointBridge {n : ℕ} {t : ℝ} (ht : 0 < t) (x : closedChamber n) :
    dysonMotionMeasure t x =
      dysonBridgeMarginalMeasure (2 * t) (2 * t) (scaleChamberPoint 2 (by norm_num) x)
        (zeroChamberPoint n) := by
  have hs : 0 < 2 * t := by positivity
  rw [dysonBridgeMarginalMeasure_zero_eq_motion hs hs]
  congr 1
  · field_simp [ht.ne']
    <;> ring
  · apply Subtype.ext
    funext i
    change x.val i = (2 * t / (2 * t + 2 * t)) * (2 * x.val i)
    field_simp [ht.ne', show (2 * t + 2 * t) ≠ 0 by positivity]
    <;> ring

theorem dysonMotionMeasure_isProbability {n : ℕ} {t : ℝ} (ht : 0 < t) (x : closedChamber n) :
    IsProbabilityMeasure (dysonMotionMeasure t x) := by
  rw [dysonMotionMeasure_eq_midpointBridge ht]
  exact dysonBridgeMarginalMeasure_isProbabilityMeasure (by positivity) (by positivity) _ _

def dysonMotionLaw {n : ℕ} {t : ℝ} (ht : 0 < t) (x : closedChamber n) :
    ProbabilityMeasure (Fin n → ℝ) :=
  ⟨dysonMotionMeasure t x, dysonMotionMeasure_isProbability ht x⟩

theorem continuous_dysonMotionLaw {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (dysonMotionLaw (n := n) ht) := by
  have hs : 0 < 2 * t := by positivity
  have hg : Continuous (fun x : closedChamber n =>
      (scaleChamberPoint 2 (by norm_num) x, zeroChamberPoint n)) :=
    (continuous_scaleChamberPoint _ _).prodMk continuous_const
  have h := (continuous_dysonBridgeMarginalLaw hs hs).comp hg
  exact h.congr fun x => Subtype.ext (dysonMotionMeasure_eq_midpointBridge ht x).symm

end

end SixVertexJams.Dyson
