module

public import HalfSpaceKPZ.Polymer.LandscapeFarParabolicTails
public import HalfSpaceKPZ.Polymer.LandscapeTimeReversal

/-! # Distant initial points for a limiting landscape field -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def landscapeTimeReversedField (F : C(SHEEndpointDomain univ,ℝ)) :
    C(SHEEndpointDomain univ,ℝ) := F.comp ⟨reverseSHEEndpointTime,continuous_reverseSHEEndpointTime⟩

private theorem continuous_landscapeTimeReversedField : Continuous landscapeTimeReversedField :=
  ContinuousMap.continuous_precomp _

private theorem reverseSHEEndpointTime_twice (e : SHEEndpointDomain univ) :
    reverseSHEEndpointTime (reverseSHEEndpointTime e) = e := by
  apply Subtype.ext
  simp [reverseSHEEndpointTime,reflectTime]

private theorem landscapeParabolicField_reverse_eval
    (F : C(SHEEndpointDomain univ,ℝ)) (e : SHEEndpointDomain univ) :
    landscapeParabolicField (landscapeTimeReversedField F) (reverseSHEEndpointTime e) =
      landscapeParabolicField F e := by
  change F (reverseSHEEndpointTime (reverseSHEEndpointTime e)) +
      landscapeParabolicCost (reverseSHEEndpointTime e) = F e + landscapeParabolicCost e
  rw [reverseSHEEndpointTime_twice]
  congr 1
  unfold landscapeParabolicCost
  simp only [reverseSHEEndpointTime,reflectTime]
  congr 1 <;> ring

/-- The far-terminal compact time-window estimate transfers to far initial
positions by reversing both time and the driving white noise. -/
theorem ae_eventually_landscapeParabolicField_far_source_le
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (mX : ∀ n, Measurable (X n))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ))
    (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    {R l₀ l₁ r₀ r₁ : ℝ} (hR : 0 ≤ R) (hSep : l₁ < r₀)
    (hl : l₁-l₀ ≤ 1) (hr : r₁-r₀ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂ν, ∃ M : ℕ,
      ∀ e : SHEEndpointDomain univ, |e.val.2.1| ≤ R → e.val.1.2 ∈ Icc l₀ l₁ →
        e.val.2.2 ∈ Icc r₀ r₁ → (M:ℝ) ≤ |e.val.1.1| →
        |landscapeParabolicField (L ω) e| ≤ B*(|e.val.1.1|+1) := by
  let η := reindexWhiteNoise measurePreserving_reflectTime
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw :=
    measurePreserving_reindexWhiteNoise measurePreserving_reflectTime
  let X' (n : ℕ) := landscapeTimeReversedField ∘ X n ∘ η
  let L' := landscapeTimeReversedField ∘ L
  have mX' (n : ℕ) : Measurable (X' n) :=
    continuous_landscapeTimeReversedField.measurable.comp ((mX n).comp hη.measurable)
  have hX' (n : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X' n ω e = landscapeSHEHeight Z (hT n) e ω := by
    filter_upwards [hη.quasiMeasurePreserving.ae (hX n),ae_landscapeSHEHeight_reverseTime Z] with ω h₁ h₂ e
    change X n (η ω) (reverseSHEEndpointTime e) = landscapeSHEHeight Z (hT n) e ω
    rw [h₁]
    exact h₂ _ _ e
  have hL' : TendstoInDistribution X' atTop L' (fun _ => whiteNoiseLaw) ν := by
    have hc := hL.continuous_comp continuous_landscapeTimeReversedField
    refine ⟨fun n => (mX' n).aemeasurable,hc.aemeasurable_limit,?_⟩
    apply hc.tendsto.congr' (Eventually.of_forall fun n => Subtype.ext ?_)
    change whiteNoiseLaw.map (landscapeTimeReversedField ∘ X n) = whiteNoiseLaw.map (X' n)
    rw [show X' n = (landscapeTimeReversedField ∘ X n) ∘ η from rfl,
      ← Measure.map_map (continuous_landscapeTimeReversedField.measurable.comp (mX n)) hη.measurable,
      hη.map_eq]
  obtain ⟨B,hB,hTail⟩ := ae_eventually_landscapeParabolicField_far_terminal_le Z mZ hLaw T hT hScale
    X' mX' hX' L' hL' hR (neg_lt_neg hSep)
    (show -r₀-(-r₁) ≤ 1 by linarith) (show -l₀-(-l₁) ≤ 1 by linarith)
  refine ⟨B,hB,?_⟩
  filter_upwards [hTail] with ω hω
  obtain ⟨M,hM⟩ := hω
  refine ⟨M,?_⟩
  intro e he hl' hr' hFar
  have h := hM (reverseSHEEndpointTime e) he ⟨neg_le_neg hr'.2,neg_le_neg hr'.1⟩
    ⟨neg_le_neg hl'.2,neg_le_neg hl'.1⟩ hFar
  change |landscapeParabolicField (landscapeTimeReversedField (L ω)) (reverseSHEEndpointTime e)| ≤
    B*(|e.val.1.1|+1) at h
  rwa [landscapeParabolicField_reverse_eval] at h

end HalfSpaceKPZ.Polymer
