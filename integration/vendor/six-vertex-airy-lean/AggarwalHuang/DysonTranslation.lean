import SixVertexJams.DysonMotionScaling

/-!
# Translation of the initial data in the Dyson comparison

Subtracting the bottom initial height and translating the resulting
interval to [-C,0] changes every later particle by the same constant.
The adjacent gaps therefore use the same law.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Dyson
open scoped ENNReal Topology BigOperators

noncomputable section

def shiftDysonCoordinates {n : ℕ} (b : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i+b

theorem continuous_shiftDysonCoordinates {n : ℕ} (b : ℝ) :
    Continuous (shiftDysonCoordinates (n := n) b) :=
  continuous_pi fun i => (continuous_apply i).add continuous_const

def shiftDysonChamber {n : ℕ} (b : ℝ) (x : closedChamber n) : closedChamber n :=
  ⟨shiftDysonCoordinates b x.val, fun _ _ h => add_le_add_left (x.property h) b⟩

private theorem chamberHeatDensity_shift_strict {n : ℕ} {t : ℝ} (ht : 0 < t) (b : ℝ)
    {x z : Fin n → ℝ} (hx : StrictMono x) (hz : StrictMono z) :
    chamberHeatDensity t (shiftDysonCoordinates b x) (shiftDysonCoordinates b z) =
      chamberHeatDensity t x z := by
  have hV (v : Fin n → ℝ) :
      (Matrix.vandermonde (shiftDysonCoordinates b v)).det = (Matrix.vandermonde v).det := by
    simp only [Matrix.det_vandermonde, shiftDysonCoordinates, add_sub_add_right_eq_sub]
  have hM : heatMatrix t (shiftDysonCoordinates b x) (shiftDysonCoordinates b z) =
      heatMatrix t x z := by
    ext i j
    simp only [heatMatrix, shiftDysonCoordinates, add_sub_add_right_eq_sub]
  have hS {v : Fin n → ℝ} (hv : StrictMono v) : StrictMono (shiftDysonCoordinates b v) :=
    fun _ _ h => add_lt_add_left (hv h) b
  unfold chamberHeatDensity
  rw [normalizedHeatKernel_eq_det_div ht.ne' (hS hx) (hS hz),
    normalizedHeatKernel_eq_det_div ht.ne' hx hz,hM,hV,hV]

theorem chamberHeatDensity_shift {n : ℕ} {t : ℝ} (ht : 0 < t) (b : ℝ)
    {x z : Fin n → ℝ} (hx : Monotone x) (hz : Monotone z) :
    chamberHeatDensity t (shiftDysonCoordinates b x) (shiftDysonCoordinates b z) =
      chamberHeatDensity t x z := by
  let S := shiftDysonCoordinates (n := n) b
  have hS := continuous_shiftDysonCoordinates (n := n) b
  have hX : Tendsto (perturbEndpoint x) atTop (𝓝 x) := tendsto_perturbEndpoint x
  have hZ : Tendsto (perturbEndpoint z) atTop (𝓝 z) := tendsto_perturbEndpoint z
  have h₁ := tendsto_normalizedHeatKernel_endpoints ht ((hS.tendsto x).comp hX) ((hS.tendsto z).comp hZ)
  have h₂ := tendsto_normalizedHeatKernel_endpoints ht hX hZ
  have h₃ := (continuous_vandermonde_det.tendsto (S z)).comp ((hS.tendsto z).comp hZ)
  have h₄ := (continuous_vandermonde_det.tendsto z).comp hZ
  refine tendsto_nhds_unique (h₁.mul (h₃.pow 2)) ((h₂.mul (h₄.pow 2)).congr fun j => ?_)
  exact (chamberHeatDensity_shift_strict ht b (strictMono_perturbEndpoint hx j)
    (strictMono_perturbEndpoint hz j)).symm

set_option maxHeartbeats 1000000 in
theorem dysonMotionMeasure_map_shift {n : ℕ} {t : ℝ} (ht : 0 < t) (b : ℝ) (x : closedChamber n) :
    (dysonMotionMeasure t x).map (shiftDysonCoordinates b) =
      dysonMotionMeasure t (shiftDysonChamber b x) := by
  let S := shiftDysonCoordinates (n := n) b
  let C := strictChamber n
  let μ : Measure (Fin n → ℝ) := volume.restrict C
  have hS := (continuous_shiftDysonCoordinates (n := n) b).measurable
  have hPre : S ⁻¹' C = C := by
    ext z
    change StrictMono (S z) ↔ StrictMono z
    exact ⟨fun h i j hij => (add_lt_add_iff_right b).mp (h hij),
      fun h i j hij => add_lt_add_left (h hij) _⟩
  have hVol : (volume : Measure (Fin n → ℝ)).map S = volume := by
    exact map_add_right_eq_self (volume : Measure (Fin n → ℝ)) (fun _ : Fin n => b)
  have hμ : μ.map S = μ := by
    have h := Measure.restrict_map (μ := (volume : Measure (Fin n → ℝ))) hS
      (isOpen_strictChamber n).measurableSet
    change (volume.map S).restrict C = (volume.restrict (S ⁻¹' C)).map S at h
    rw [hPre,hVol] at h
    exact h.symm
  let d := fun z => ENNReal.ofReal (chamberHeatDensity t (S x.val) z)
  have hd := (measurable_chamberHeatDensity ht (S x.val)).ennreal_ofReal
  have hD : (fun z => ENNReal.ofReal (chamberHeatDensity t x.val z)) =ᵐ[μ] d ∘ S := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ)))
      (isOpen_strictChamber n).measurableSet] with z hz
    exact congrArg ENNReal.ofReal (chamberHeatDensity_shift ht b x.property
      (show StrictMono z from hz).monotone).symm
  change (μ.withDensity (fun z => ENNReal.ofReal (chamberHeatDensity t x.val z))).map S =
    μ.withDensity d
  rw [withDensity_congr_ae hD]
  ext1 E hE
  rw [Measure.map_apply hS hE, withDensity_apply _ (hS hE), withDensity_apply _ hE]
  change (∫⁻ z, d (S z) ∂(μ.restrict (S ⁻¹' E))) = _
  rw [← lintegral_map (show Measurable d from hd) (show Measurable S from hS),
    ← Measure.restrict_map hS hE,hμ]

end

end AggarwalHuang
