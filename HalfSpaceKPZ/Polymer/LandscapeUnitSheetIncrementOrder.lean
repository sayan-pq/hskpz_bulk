module

public import HalfSpaceKPZ.Polymer.FullSpaceTotalPositivity
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetShift

/-! # Monotonicity of endpoint increments for full-space SHE sheets -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A two-endpoint field has ordered destination increments when its
source coordinate increases. -/
@[expose] def HasOrderedUnitSheetIncrements (A : C(ℝ × ℝ,ℝ)) : Prop :=
  ∀ {x₁ x₂ y z : ℝ}, x₁ ≤ x₂ → y ≤ z → A (x₁,z)-A (x₁,y) ≤ A (x₂,z)-A (x₂,y)

theorem isClosed_orderedUnitSheetIncrements :
    IsClosed {A : C(ℝ × ℝ,ℝ) | HasOrderedUnitSheetIncrements A} := by
  let S := {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 ≤ p.1.2 ∧ p.2.1 ≤ p.2.2}
  have hEq : {A : C(ℝ × ℝ,ℝ) | HasOrderedUnitSheetIncrements A} =
      ⋂ p : S, {A | A (p.val.1.1,p.val.2.2)-A (p.val.1.1,p.val.2.1) ≤
        A (p.val.1.2,p.val.2.2)-A (p.val.1.2,p.val.2.1)} := by
    ext A
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,HasOrderedUnitSheetIncrements]
    exact ⟨fun h p ↦ h p.prop.1 p.prop.2,fun h x₁ x₂ y z hx hy ↦ h ⟨((x₁,x₂),(y,z)),hx,hy⟩⟩
  rw [hEq]
  exact isClosed_iInter fun _ ↦ isClosed_le ((continuous_eval_const _).sub (continuous_eval_const _))
    ((continuous_eval_const _).sub (continuous_eval_const _))

/-- Total positivity of the actual SHE kernel gives ordered increments
on a single event at every fixed positive scaling parameter. -/
theorem ae_hasOrderedUnitSheetIncrements_unitSHE
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (Y : (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ))
    (hY : ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y ω w =
      landscapeSHEHeight Z hT ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) :
    ∀ᵐ ω ∂whiteNoiseLaw, HasOrderedUnitSheetIncrements (Y ω) := by
  filter_upwards [hY,ae_continuousSHEVersion_full_totalPositive₂ Z,Z.ae_pos_full] with ω hω hTP hPos
  intro x₁ x₂ y z hx hy
  let s := landscapeSHESpatialScale T
  have hs : 0 ≤ s := by unfold s landscapeSHESpatialScale; positivity
  have hβ : 0 < landscapeSHEInverseTemperature T := by unfold landscapeSHEInverseTemperature; positivity
  let E (x u : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(u,1)),mem_univ _,mem_univ _,zero_lt_one⟩
  let P (x u : ℝ) : SHEEndpointDomain univ := ⟨((s*x,0),(s*u,T)),mem_univ _,mem_univ _,hT⟩
  let K (x u : ℝ) := Z.kernel (P x u) ω
  have hK (x u : ℝ) : 0 < K x u := hPos (P x u)
  have hProduct : K x₁ z*K x₂ y ≤ K x₁ y*K x₂ z :=
    hTP 0 T hT (s*x₁) (s*x₂) (s*y) (s*z) (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy hs)
  have hLog := log_le_log (mul_pos (hK x₁ z) (hK x₂ y)) hProduct
  rw [log_mul (hK x₁ z).ne' (hK x₂ y).ne',log_mul (hK x₁ y).ne' (hK x₂ z).ne'] at hLog
  have hScale (x u : ℝ) : bulkRescaledEndpoints hT 0 (E x u) = P x u := by
    apply Subtype.ext
    simp [bulkRescaledEndpoints,bulkRescaledPosition,landscapeSHESpatialScale,E,P,s]
    constructor <;> ring
  have hValue (x u : ℝ) : Y ω (x,u) = (log (K x u)+T/24)/landscapeSHEInverseTemperature T := by
    rw [hω (x,u)]
    change (log (Z.kernel (bulkRescaledEndpoints hT 0 (E x u)) ω)+T*(1-0)/24)/_ = _
    rw [hScale]
    simp only [sub_zero,mul_one,K]
  rw [hValue,hValue,hValue,hValue,← sub_div,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hβ.le

/-- Ordered increments pass to every compact-open subsequential limit
of the actual full-space unit-time sheet. -/
theorem ae_hasOrderedUnitSheetIncrements_of_unitSHE_tendsto
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight Z (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (h : TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) σ.toMeasure) :
    ∀ᵐ A ∂σ.toMeasure, HasOrderedUnitSheetIncrements A := by
  let E := {A : C(ℝ × ℝ,ℝ) | HasOrderedUnitSheetIncrements A}ᶜ
  have hOpen : IsOpen E := isClosed_orderedUnitSheetIncrements.isOpen_compl
  rw [ae_iff]
  have hLim := h.tendsto
  simp only [Measure.map_id,ProbabilityMeasure.toProbabilityMeasure_coe] at hLim
  refine le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLim hOpen).trans
    (liminf_le_of_frequently_le' ?_)) (by positivity)
  apply Eventually.frequently
  refine Eventually.of_forall fun n ↦ ?_
  change (whiteNoiseLaw.map (Y n)) E ≤ 0
  rw [Measure.map_apply (mY n) hOpen.measurableSet]
  exact le_of_eq (ae_iff.mp (ae_hasOrderedUnitSheetIncrements_unitSHE Z (hT n) (Y n) (hY n)))

end HalfSpaceKPZ.Polymer
