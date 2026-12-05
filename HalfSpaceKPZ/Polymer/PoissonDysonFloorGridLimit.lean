module

public import HalfSpaceKPZ.Polymer.PoissonDysonWeakLimit
public import HalfSpaceKPZ.Polymer.PoissonDriverSortedFdd

/-! # Visible Dyson convergence on the actual grouped microscopic grid -/

noncomputable section
public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Effective rate on a macroscopic interval after grouping unit-rate
microscopic bins at the two floor vertices. -/
@[expose] def poissonDysonFloorRate (N : ℕ) (s t : ℝ≥0) : ℝ≥0 :=
  ((poissonDriverVertex N t-poissonDriverVertex N s : ℕ) : ℝ≥0)/((t:ℝ)-(s:ℝ)).toNNReal

private theorem poissonDysonFloorRate_mul_duration (N : ℕ) {s t : ℝ≥0} (hst : s<t) :
    (poissonDysonFloorRate N s t:ℝ)*((t:ℝ)-(s:ℝ)) =
      (poissonDriverVertex N t-poissonDriverVertex N s:ℕ) := by
  have h : 0 < (t:ℝ)-(s:ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  rw [poissonDysonFloorRate,NNReal.coe_div,Real.coe_toNNReal _ h.le,div_mul_cancel₀ _ h.ne']
  exact NNReal.coe_natCast _

theorem poissonDysonFloorRate_clock_bound (N : ℕ) {s t : ℝ≥0} (hst : s<t) :
    |(poissonDysonFloorRate N s t:ℝ)*((t:ℝ)-(s:ℝ))-(N:ℝ)*((t:ℝ)-(s:ℝ))|≤1 := by
  rw [poissonDysonFloorRate_mul_duration N hst]
  have hst' : (s:ℝ)≤(t:ℝ) := NNReal.coe_le_coe.mpr hst.le
  have hfloor : poissonDriverVertex N s≤poissonDriverVertex N t :=
    Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left hst' (Nat.cast_nonneg N)))
  have hCast (u : ℝ≥0) : (poissonDriverVertex N u:ℝ) = (⌊(N:ℝ)*(u:ℝ)⌋:ℤ) := by
    unfold poissonDriverVertex
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity : 0≤(N:ℝ)*(u:ℝ)))
  rw [Nat.cast_sub hfloor,hCast t,hCast s,abs_le]
  constructor <;> linarith only [Int.floor_le ((N:ℝ)*(s:ℝ)),Int.lt_floor_add_one ((N:ℝ)*(s:ℝ)),
    Int.floor_le ((N:ℝ)*(t:ℝ)),Int.lt_floor_add_one ((N:ℝ)*(t:ℝ))]

/-- The floor-grid rate has exactly the same transition as a clock of
unit duration containing the grouped number of microscopic bins. -/
theorem oyPoissonDysonTransition_floorRate {m : ℕ} (N : ℕ) {s t : ℝ≥0} (hst : s<t)
    (a b : OYParticleConfiguration m) :
    oyPoissonDysonTransition (poissonDysonFloorRate N s t) ((t:ℝ)-(s:ℝ)) a b =
      oyPoissonDysonTransition ((poissonDriverVertex N t-poissonDriverVertex N s:ℕ):ℝ≥0) 1 a b := by
  simp only [oyPoissonDysonTransition,oyPoissonNonintersectingTransition]
  rw [poissonDysonFloorRate_mul_duration N hst,NNReal.coe_natCast,mul_one]

/-- The exact endpoint law on a grouped floor-grid interval. -/
def poissonDysonFloorEndpointLaw {m : ℕ} (hm : 0<m) (N : ℕ) {s t : ℝ≥0} (hst : s<t)
    (a : OYParticleConfiguration m) : ProbabilityMeasure (Fin m → ℝ) :=
  poissonDysonEndpointLaw_atRate hm N (poissonDysonFloorRate N s t) (NNReal.coe_le_coe.mpr hst.le) a

theorem coe_poissonDysonFloorEndpointLaw {m : ℕ} (hm : 0<m) (N : ℕ) {s t : ℝ≥0} (hst : s<t)
    (a : OYParticleConfiguration m) :
    (poissonDysonFloorEndpointLaw hm N hst a : Measure (Fin m → ℝ)) =
      Measure.sum (fun b : OYParticleConfiguration m ↦ ENNReal.ofReal
        (oyPoissonDysonTransition ((poissonDriverVertex N t-poissonDriverVertex N s:ℕ):ℝ≥0) 1 a b) •
          Measure.dirac (poissonDysonCenter N (t:ℝ) b)) := by
  unfold poissonDysonFloorEndpointLaw
  rw [coe_poissonDysonEndpointLaw_atRate,poissonDysonEndpointMeasure_atRate]
  simp_rw [oyPoissonDysonTransition_floorRate N hst]

/-- The genuine grouped-floor-grid Dyson endpoint probabilities converge
weakly from arbitrary diffusive moving strictly ordered starts. -/
theorem tendsto_poissonDysonFloorEndpointLaw {m : ℕ} (hm : 0<m) {s t : ℝ≥0} (hst : s<t)
    (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N (s:ℝ) (a N)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ poissonDysonFloorEndpointLaw hm N hst (a N)) atTop
      (𝓝 (brownianDysonEndpointLaw (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))) x)) := by
  have hst' : (s:ℝ)<(t:ℝ) := NNReal.coe_lt_coe.mpr hst
  have ht : 0<(t:ℝ) := (NNReal.coe_nonneg s).trans_lt hst'
  unfold poissonDysonFloorEndpointLaw
  exact tendsto_poissonDysonEndpointLaw_atRate hm hst' ht (fun N ↦ poissonDysonFloorRate N s t)
    (Eventually.of_forall fun N ↦ poissonDysonFloorRate_clock_bound N hst) a x hx ha

end HalfSpaceKPZ.Polymer
