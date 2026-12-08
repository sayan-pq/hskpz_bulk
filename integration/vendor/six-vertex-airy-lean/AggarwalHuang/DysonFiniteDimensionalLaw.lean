import AHPortCompat
import AggarwalHuang.DysonChainDensity
import AggarwalHuang.FiniteTensorMeasure

/-!
# The finite-dimensional law of the stationary Dyson bridge

Extensionality extends the tensor identity to the law of the whole
configuration at a finite time list.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction ENNReal

noncomputable section

def observeStationaryDysonBridgeList {m n : ℕ} (t : Fin (m+1) → ℝ) (p : BridgeFamily n) :
    Fin (m+1) → Fin n → ℝ :=
  fun i => observeStationaryDysonBridge (bridgeUnitTimeOfStationary (t i)) p

theorem continuous_observeStationaryDysonBridgeList {m n : ℕ} (t : Fin (m+1) → ℝ) :
    Continuous (observeStationaryDysonBridgeList (n := n) t) :=
  continuous_pi fun _ => continuous_observeStationaryDysonBridge _

def dysonOUChainMeasure {m : ℕ} (n : ℕ) (t : Fin (m+1) → ℝ) :
    Measure (Fin (m+1) → Fin n → ℝ) :=
  (Measure.pi fun _ : Fin (m+1) => chamberVolume n).withDensity
    (fun x => ENNReal.ofReal (dysonOUChainDensity t x))

theorem isFiniteMeasure_dysonOUChainMeasure {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t) :
    IsFiniteMeasure (dysonOUChainMeasure n t) := by
  constructor
  unfold dysonOUChainMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_dysonOUChainDensity ht)
    ((ae_chamberVolume_strict (m+1) n).mono fun _ hx => dysonOUChainDensity_nonneg ht hx)]
  exact ENNReal.ofReal_lt_top

/-- The actual finite-dimensional law is the Dyson chain measure. -/
theorem map_hermitianBridge_eq_dysonOUChainMeasure {m n : ℕ} {t : Fin (m+1) → ℝ}
    (ht : StrictMono t) :
    (hermitianBridgeFamilyMeasure n).map (observeStationaryDysonBridgeList t) =
      dysonOUChainMeasure n t := by
  let M := (hermitianBridgeFamilyMeasure n).map (observeStationaryDysonBridgeList t)
  haveI : IsFiniteMeasure M := Measure.isFiniteMeasure_map _ _
  haveI := isFiniteMeasure_dysonOUChainMeasure (n := n) ht
  apply measure_eq_of_finite_tensor (μ := M)
  intro f
  let F := fun x : Fin (m+1) → Fin n → ℝ => ∏ i, f i (x i)
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    (f i).continuous.measurable.comp (measurable_pi_apply i)
  have hC : Measurable (fun x : Fin (m+1) → Fin n → ℝ =>
      ENNReal.ofReal (dysonOUChainDensity t x)) :=
    ENNReal.measurable_ofReal.comp (continuous_dysonOUChainDensity ht).measurable
  change (∫ x, F x ∂M) = ∫ x, F x ∂dysonOUChainMeasure n t
  unfold M dysonOUChainMeasure
  rw [integral_map (continuous_observeStationaryDysonBridgeList t).measurable.aemeasurable
    hF.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul hC
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (integral_hermitianBridge_stationary_tensors_eq_chain ht f).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_chamberVolume_strict (m+1) n] with x hx
  rw [ENNReal.toReal_ofReal (dysonOUChainDensity_nonneg ht hx),smul_eq_mul]

theorem isProbabilityMeasure_dysonOUChainMeasure {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t) :
    IsProbabilityMeasure (dysonOUChainMeasure n t) := by
  rw [← map_hermitianBridge_eq_dysonOUChainMeasure ht]
  exact Measure.isProbabilityMeasure_map (continuous_observeStationaryDysonBridgeList t).measurable.aemeasurable

/-- Against product chamber Lebesgue measure, the density is the
extended Hermite determinant times the product Gaussian weights. -/
theorem map_hermitianBridge_eq_extendedHermiteDensity {m n : ℕ} {t : Fin (m+1) → ℝ}
    (ht : StrictMono t) :
    (hermitianBridgeFamilyMeasure n).map (observeStationaryDysonBridgeList t) =
      (Measure.pi fun _ : Fin (m+1) => chamberVolume n).withDensity
        (fun x => ENNReal.ofReal ((∏ i, ∏ j, heatDensity 1 (x i j)) *
          (multiSliceHermiteMatrix t x).det)) := by
  rw [map_hermitianBridge_eq_dysonOUChainMeasure ht,dysonOUChainMeasure]
  apply withDensity_congr_ae
  filter_upwards [ae_chamberVolume_strict (m+1) n] with x hx
  rw [dysonOUChainDensity_eq_hermite ht hx]

end

end AggarwalHuang
