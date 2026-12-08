import SixVertexJams.DysonZeroBridgeDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory Matrix
open scoped Topology ENNReal BigOperators

noncomputable section

private theorem heatDensity_scale {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (z : ℝ) :
    heatDensity (c ^ 2 * t) (c * z) = c⁻¹ * heatDensity t z := by
  have hs : Real.sqrt (2 * (Real.pi * (c ^ 2 * t))) = c * Real.sqrt (2 * (Real.pi * t)) := by
    rw [show 2 * (Real.pi * (c ^ 2 * t)) = c ^ 2 * (2 * (Real.pi * t)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  have he : -((c * z) ^ 2) / (2 * (c ^ 2 * t)) = -(z ^ 2) / (2 * t) := by
    field_simp
  simp only [heatDensity, hs, he, mul_inv, mul_assoc]

private theorem det_heatMatrix_scale {n : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x z : Fin n → ℝ) :
    (heatMatrix (c ^ 2 * t) (fun i => c * x i) (fun i => c * z i)).det =
      c⁻¹ ^ n * (heatMatrix t x z).det := by
  have h : heatMatrix (c ^ 2 * t) (fun i => c * x i) (fun i => c * z i) =
      c⁻¹ • heatMatrix t x z := by
    ext i j
    simp only [heatMatrix, Matrix.smul_apply, smul_eq_mul, ← mul_sub]
    exact heatDensity_scale hc ht _
  rw [h, Matrix.det_smul, Fintype.card_fin]

private theorem chamberHeatDensity_scale_strict {n : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {x z : Fin n → ℝ} (hx : StrictMono x) (hz : StrictMono z) :
    chamberHeatDensity (c ^ 2 * t) (fun i => c * x i) (fun i => c * z i) =
      c⁻¹ ^ n * chamberHeatDensity t x z := by
  have hct : 0 < c ^ 2 * t := mul_pos (pow_pos hc _) ht
  have hcx : StrictMono (fun i => c * x i) :=
    fun _ _ h => mul_lt_mul_of_pos_left (hx h) hc
  have hcz : StrictMono (fun i => c * z i) :=
    fun _ _ h => mul_lt_mul_of_pos_left (hz h) hc
  have hVx := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  have hVz := Matrix.det_vandermonde_ne_zero_iff.mpr hz.injective
  have hC : (∏ j : Fin n, c ^ j.val) ≠ 0 :=
    (Finset.prod_pos fun j _ => pow_pos hc j.val).ne'
  unfold chamberHeatDensity
  rw [normalizedHeatKernel_eq_det_div hct.ne' hcx hcz, normalizedHeatKernel_eq_det_div ht.ne' hx hz,
    det_heatMatrix_scale hc ht, determinant_vandermonde_scale, determinant_vandermonde_scale]
  field_simp

theorem chamberHeatDensity_scale {n : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {x z : Fin n → ℝ} (hx : Monotone x) (hz : Monotone z) :
    chamberHeatDensity (c ^ 2 * t) (fun i => c * x i) (fun i => c * z i) =
      c⁻¹ ^ n * chamberHeatDensity t x z := by
  let s (x : Fin n → ℝ) : Fin n → ℝ := fun i => c * x i
  have hs : Continuous s := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hcts : 0 < c ^ 2 * t := mul_pos (pow_pos hc _) ht
  have hX : Tendsto (perturbEndpoint x) atTop (𝓝 x) := tendsto_perturbEndpoint x
  have hZ : Tendsto (perturbEndpoint z) atTop (𝓝 z) := tendsto_perturbEndpoint z
  have hLeft := tendsto_normalizedHeatKernel_endpoints hcts ((hs.tendsto x).comp hX) ((hs.tendsto z).comp hZ)
  have hRight := tendsto_normalizedHeatKernel_endpoints ht hX hZ
  have hV := (continuous_vandermonde_det.tendsto z).comp hZ
  have hV' := (continuous_vandermonde_det.tendsto (s z)).comp ((hs.tendsto z).comp hZ)
  refine tendsto_nhds_unique (hLeft.mul (hV'.pow 2)) ?_
  refine ((hRight.mul (hV.pow 2)).const_mul (c⁻¹ ^ n)).congr fun j => ?_
  exact (chamberHeatDensity_scale_strict hc ht (strictMono_perturbEndpoint hx j)
    (strictMono_perturbEndpoint hz j)).symm

theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) {w : β → ℝ≥0∞} (hw : Measurable w) (μ : Measure α) :
    (μ.withDensity (w ∘ g)).map g = (μ.map g).withDensity w := by
  ext1 S hS
  rw [Measure.map_apply hg (hS), withDensity_apply _ (hg hS), withDensity_apply _ hS,
    Measure.restrict_map hg hS, lintegral_map hw hg]
  rfl

theorem chamberVolume_map_mul {n : ℕ} {c : ℝ} (hc : 0 < c) :
    ((volume : Measure (Fin n → ℝ)).restrict (strictChamber n)).map (fun z i => c*z i) =
      ENNReal.ofReal (c⁻¹^n) • (volume : Measure (Fin n → ℝ)).restrict (strictChamber n) := by
  let S := strictChamber n
  let g (z : Fin n → ℝ) : Fin n → ℝ := fun i => c * z i
  let r := ENNReal.ofReal (c⁻¹ ^ n)
  have hg : Measurable g := (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  have hPre : g ⁻¹' S = S := by
    ext z
    change StrictMono (g z) ↔ StrictMono z
    exact ⟨fun h _ _ hij => (mul_lt_mul_iff_of_pos_left hc).1 (h hij),
      fun h _ _ hij => mul_lt_mul_of_pos_left (h hij) hc⟩
  let A : Matrix (Fin n) (Fin n) ℝ := diagonal (fun _ => c)
  have hA : A.det = c ^ n := by simp [A, Matrix.det_diagonal]
  have hA' : (A.mulVecLin : (Fin n → ℝ) → Fin n → ℝ) = g := by
    funext z i
    change (A *ᵥ z) i = c * z i
    simp [A]
  have hV : (volume : Measure (Fin n → ℝ)).map g = r • volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (show A.det ≠ 0 from
      hA.symm ▸ (pow_pos hc n).ne')
    rw [hA', hA, abs_of_pos (inv_pos.mpr (pow_pos hc n)), ← inv_pow] at h
    exact h
  have hS := Measure.restrict_map (μ := (volume : Measure (Fin n → ℝ))) hg (isOpen_strictChamber n).measurableSet
  change (volume.map g).restrict S = (volume.restrict (g ⁻¹' S)).map g at hS
  rw [hV, hPre, Measure.restrict_smul] at hS
  exact hS.symm

/-- Exact dilation of the normalized Dyson transition measure. -/
theorem dysonMotionMeasure_map_mul {n : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : closedChamber n) :
    (dysonMotionMeasure t x).map (fun z i => c * z i) =
      dysonMotionMeasure (c ^ 2 * t) (scaleChamberPoint c hc.le x) := by
  let μ := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  let g (z : Fin n → ℝ) : Fin n → ℝ := fun i => c * z i
  let r := ENNReal.ofReal (c⁻¹ ^ n)
  let k := ENNReal.ofReal (c ^ n)
  have hct : 0 < c ^ 2 * t := mul_pos (pow_pos hc _) ht
  have hg : Measurable g := (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  have hμ : μ.map g = r • μ := chamberVolume_map_mul hc
  have hrk : r * k = 1 := by
    dsimp only [r, k]
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hc.le) _), ← mul_pow,
      inv_mul_cancel₀ hc.ne', one_pow, ENNReal.ofReal_one]
  let w (z : Fin n → ℝ) := ENNReal.ofReal (chamberHeatDensity (c ^ 2 * t) (g x.val) z)
  have hw : Measurable w := ENNReal.continuous_ofReal.measurable.comp (measurable_chamberHeatDensity hct _)
  let w₀ (z : Fin n → ℝ) := ENNReal.ofReal (chamberHeatDensity t x.val z)
  have hD : w₀ =ᵐ[μ] (fun z => k * w z) ∘ g := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ))) (isOpen_strictChamber n).measurableSet] with z hz
    have hh := chamberHeatDensity_scale hc ht x.property (show StrictMono z from hz).monotone
    have hk := mul_comm r k ▸ hrk
    change w₀ z = k * w (g z)
    unfold w
    rw [show chamberHeatDensity (c ^ 2 * t) (g x.val) (g z) = c⁻¹ ^ n * chamberHeatDensity t x.val z from hh,
      ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hc.le) _)]
    change w₀ z = k * (r * w₀ z)
    rw [← mul_assoc, hk, one_mul]
  change (μ.withDensity w₀).map g = μ.withDensity w
  have hkW : Measurable (fun z => k * w z) := measurable_const.mul hw
  rw [withDensity_congr_ae hD, map_withDensity_comp hg hkW, hμ,
    withDensity_smul_measure]
  change r • μ.withDensity (k • w) = μ.withDensity w
  rw [withDensity_smul k hw, smul_smul, hrk, one_smul]

/-- Rescaling a unit-coordinate suffix of a zero-terminal bridge gives
the physical-time transition of the pinned process. -/
theorem dysonBridgeMarginalMeasure_suffix_map_eq_motion {n : ℕ} {s t : ℝ}
    (hst : s < t) (ht : t < 1) (x : closedChamber n) :
    (dysonBridgeMarginalMeasure ((t - s) / (1 - s)) ((1 - t) / (1 - s))
      (scaleChamberPoint (Real.sqrt (1 - s))⁻¹
        (inv_nonneg.mpr (Real.sqrt_nonneg _)) x) (zeroChamberPoint n)).map
        (fun z i => Real.sqrt (1 - s) * z i) =
      dysonMotionMeasure ((t - s) * (1 - t) / (1 - s))
        (scaleChamberPoint ((1 - t) / (1 - s))
          (div_nonneg (sub_pos.mpr ht).le (sub_pos.mpr (hst.trans ht)).le) x) := by
  let a := 1 - s
  let u := (t - s) / a
  let b := (1 - t) / a
  have ha : 0 < a := sub_pos.mpr (hst.trans ht)
  have hu : 0 < u := div_pos (sub_pos.mpr hst) ha
  have hb : 0 < b := div_pos (sub_pos.mpr ht) ha
  have hC : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hUB : u + b = 1 := by
    dsimp only [u, b, a]
    rw [← add_div, show t - s + (1 - t) = 1 - s by ring, div_self ha.ne']
  let w := scaleChamberPoint (Real.sqrt a)⁻¹ (inv_nonneg.mpr hC.le) x
  change (dysonBridgeMarginalMeasure u b w (zeroChamberPoint n)).map
    (fun z i => Real.sqrt a * z i) = dysonMotionMeasure ((t - s) * (1 - t) / a) (scaleChamberPoint b hb.le x)
  rw [dysonBridgeMarginalMeasure_zero_eq_motion hu hb, dysonMotionMeasure_map_mul hC
    (div_pos (mul_pos hu hb) (add_pos hu hb))]
  have hTime : (Real.sqrt a) ^ 2 * (u * b / (u + b)) = (t - s) * (1 - t) / a := by
    rw [Real.sq_sqrt ha.le, hUB, div_one]
    dsimp only [u, b]
    field_simp
  have hX : scaleChamberPoint (Real.sqrt a) hC.le
      (scaleChamberPoint (b / (u + b)) (div_nonneg hb.le (add_pos hu hb).le) w) =
      scaleChamberPoint b hb.le x := by
    apply Subtype.ext
    funext i
    change Real.sqrt a * (b / (u + b) * ((Real.sqrt a)⁻¹ * x.val i)) = b * x.val i
    rw [hUB, div_one]
    field_simp
  rw [hTime, hX]

end

end SixVertexJams.Dyson
