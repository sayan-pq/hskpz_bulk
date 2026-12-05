module

public import HalfSpaceKPZ.Polymer.LandscapeParabolicTails
public import HalfSpaceKPZ.Polymer.LandscapeCompactOpenTightness
public import Mathlib.MeasureTheory.Measure.Portmanteau
import HalfSpaceKPZ.Polymer.BulkRescaledFields
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Parabolic shear and compact-box bounds for subsequential limits -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Add the deterministic landscape parabola to a continuous field. -/
@[expose] def landscapeParabolicField (F : C(SHEEndpointDomain univ,ℝ)) :
    C(SHEEndpointDomain univ,ℝ) :=
  F+⟨landscapeParabolicCost,continuous_landscapeParabolicCost⟩

theorem continuous_landscapeParabolicField : Continuous landscapeParabolicField :=
  continuous_id.add continuous_const

/-- Pull the field back through a spatial shear. -/
@[expose] def landscapeShearedField (v r : ℝ) (F : C(SHEEndpointDomain univ,ℝ)) :
    C(SHEEndpointDomain univ,ℝ) :=
  F.comp ⟨spatialAffineSHEEndpoint 1 v r,continuous_spatialAffineSHEEndpoint 1 v r⟩

theorem continuous_landscapeShearedField (v r : ℝ) : Continuous (landscapeShearedField v r) :=
  ContinuousMap.continuous_precomp _

/-- The corrected law of each compact-open subsequential limit is invariant
under every deterministic spatial affine shear. -/
theorem map_landscapeParabolicField_shear_eq_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (v r : ℝ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (mX : ∀ n, Measurable (X n))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ))
    (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν) :
    ν.map (landscapeShearedField v r ∘ landscapeParabolicField ∘ L) =
      ν.map (landscapeParabolicField ∘ L) := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  let : MetricSpace C(SHEEndpointDomain univ,ℝ) := UniformSpace.metricSpace _
  let S := landscapeShearedField v r
  let P := landscapeParabolicField
  let A (n : ℕ) := P ∘ X n
  let B (n : ℕ) := S ∘ A n
  have mA (n : ℕ) : Measurable (A n) := continuous_landscapeParabolicField.measurable.comp (mX n)
  have mB (n : ℕ) : Measurable (B n) := (continuous_landscapeShearedField v r).measurable.comp (mA n)
  have hEq (n : ℕ) : whiteNoiseLaw.map (B n) = whiteNoiseLaw.map (A n) := by
    obtain ⟨η,hη,h⟩ := exists_measurePreserving_landscapeParabolicSHEHeight_shear Z (hT n) v r
    have he : B n ∘ η =ᵐ[whiteNoiseLaw] A n := by
      filter_upwards [h,hX n,hη.quasiMeasurePreserving.ae (hX n)] with ω hω hx hn
      ext e
      change X n (η ω) (spatialAffineSHEEndpoint 1 v r e)+
          landscapeParabolicCost (spatialAffineSHEEndpoint 1 v r e) =
        X n ω e+landscapeParabolicCost e
      rw [hn,hx]
      exact hω e
    rw [← Measure.map_congr he,← Measure.map_map (mB n) hη.measurable,hη.map_eq]
  have hA : TendstoInDistribution A atTop (P ∘ L) (fun _ => whiteNoiseLaw) ν :=
    hL.continuous_comp continuous_landscapeParabolicField
  have hB : TendstoInDistribution B atTop (S ∘ P ∘ L) (fun _ => whiteNoiseLaw) ν :=
    hA.continuous_comp (continuous_landscapeShearedField v r)
  have hB' : TendstoInDistribution B atTop (P ∘ L) (fun _ => whiteNoiseLaw) ν := by
    refine ⟨fun n => (mB n).aemeasurable,hA.aemeasurable_limit,?_⟩
    exact hA.tendsto.congr' (Eventually.of_forall fun n => Subtype.ext (hEq n).symm)
  exact tendstoInDistribution_unique B hB hB'

/-- A compact-open subsequential limit inherits an exponential tail for
its corrected height on each compact affine box. -/
theorem exists_landscapeParabolicField_box_exp_tail_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ))
    (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    (a w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsep : a 1+w 1 < a 3) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ n : ℕ in atTop,
      ν {ω | ∃ u : UnitCube (Fin 4), B*((n:ℝ)+1) <
        |landscapeParabolicField (L ω) (landscapeEndpointBox a w hw hsep u)|} ≤ C*(1/2:ℝ≥0∞)^n := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  let : MetricSpace C(SHEEndpointDomain univ,ℝ) := UniformSpace.metricSpace _
  obtain ⟨B,hB,C,hC,hTail⟩ :=
    exists_landscapeParabolicSHEHeight_box_exp_tail_of_crossoverLaw Z mZ hLaw a w hw hsep
  refine ⟨B,hB,C,hC,?_⟩
  filter_upwards [hTail] with n hn
  let P := landscapeEndpointBox a w hw hsep
  let A : Set C(SHEEndpointDomain univ,ℝ) := {F | ∃ u : UnitCube (Fin 4),
    B*((n:ℝ)+1) < |landscapeParabolicField F (P u)|}
  have hO : IsOpen A := by
    have he : A = ⋃ u : UnitCube (Fin 4), {F | B*((n:ℝ)+1) < |landscapeParabolicField F (P u)|} := by
      ext F
      rw [mem_iUnion]
      rfl
    rw [he]
    exact isOpen_iUnion fun u => isOpen_lt continuous_const
      ((continuous_eval_const (P u)).comp continuous_landscapeParabolicField).abs
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL.tendsto hO
  change (ν.map L) A ≤ liminf (fun k => (whiteNoiseLaw.map (X k)) A) atTop at h
  rw [Measure.map_apply_of_aemeasurable hL.aemeasurable_limit hO.measurableSet] at h
  refine h.trans (liminf_le_of_frequently_le' ?_)
  apply Eventually.frequently
  filter_upwards [eventually_landscapeScale_large hScale (sub_pos.mpr hsep)] with k hk
  rw [Measure.map_apply_of_aemeasurable (hL.forall_aemeasurable k) hO.measurableSet]
  refine (measure_mono_ae (t := {ω | ∃ u : UnitCube (Fin 4), B*((n:ℝ)+1) <
    |landscapeParabolicSHEHeight Z (hT k) (P u) ω|}) ?_).trans (hn (hT k) hk.1 hk.2)
  filter_upwards [hX k] with ω hω hBad
  obtain ⟨u,hu⟩ := hBad
  refine ⟨u,?_⟩
  change B*((n:ℝ)+1) < |X k ω (P u)+landscapeParabolicCost (P u)| at hu
  rw [hω] at hu
  exact hu

end HalfSpaceKPZ.Polymer
