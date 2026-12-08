import SixVertexJams.WeakMomentTransfer
import Mathlib.MeasureTheory.Measure.Tight

/-! # Transfer of moments by tightness after tilting -/

namespace SixVertexJams

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private def cutoff (f : X → ℝ) (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    {R : ℝ} (hR : 0 ≤ R) : X →ᵇ ℝ≥0 :=
  (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (f x) R)
    (hf.min continuous_const) R fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h₀ x) hR)]
      exact min_le_right _ _).nnrealPart

private theorem lintegral_cutoff_tendsto {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {f : X → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (min (f x) R) ∂(μs n : Measure X)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (min (f x) R) ∂(μ : Measure X))) :=
  ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ (cutoff f hf h₀ hR)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
private theorem lintegral_eq_of_density_eq {f : X → ℝ} {μ ν : ProbabilityMeasure X} {c : ℝ≥0∞}
    (h : (μ : Measure X).withDensity (fun x => ENNReal.ofReal (f x)) = c • (ν : Measure X)) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) = c := by
  have hu := congrArg (fun m : Measure X => m univ) h
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using hu

/-- The total mass of the tilted laws passes to the weak limit provided those laws
place uniformly small mass where the density is large. -/
theorem lintegral_eq_of_weak_of_tilt_tails
    {μs νs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    {c : ℕ → ℝ≥0∞} {cLim : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 cLim)) (hcLim : cLim ≠ ∞)
    (hDensity : ∀ᶠ n in atTop, (μs n : Measure X).withDensity
      (fun x => ENNReal.ofReal (f x)) = c n • (νs n : Measure X))
    (hTail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R ≥ 0,
      ∀ᶠ n in atTop, (νs n : Measure X) (f ⁻¹' Ioi R) ≤ ε) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) = cLim := by
  let I := ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)
  have hUniv : (fun n => ∫⁻ x, ENNReal.ofReal (f x) ∂(μs n : Measure X)) =ᶠ[atTop] c :=
    hDensity.mono fun _ hn => lintegral_eq_of_density_eq hn
  have hMg : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f x) ∂(μs n : Measure X)) atTop (𝓝 cLim) :=
    hc.congr' hUniv.symm
  have hSub (R : ℝ) :
      (∫⁻ x, ENNReal.ofReal (min (f x) R) ∂(μ : Measure X)) ≤ I :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  apply le_antisymm
  · let g (n : ℕ) (x : X) := ENNReal.ofReal (min (f x) (n : ℝ))
    have hg (n : ℕ) : Measurable (g n) :=
      ENNReal.measurable_ofReal.comp (hf.measurable.min measurable_const)
    have hMono : Monotone g := fun n m h x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast h))
    have hSup (x : X) : ⨆ n : ℕ, g n x = ENNReal.ofReal (f x) := by
      apply le_antisymm (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨n, hn⟩ := exists_nat_ge (f x)
      simpa only [g, min_eq_left hn] using le_iSup (fun n : ℕ => g n x) n
    calc
      _ = ∫⁻ x, ⨆ n : ℕ, g n x ∂(μ : Measure X) := lintegral_congr fun x => (hSup x).symm
      _ = ⨆ R : ℕ, ∫⁻ x, g R x ∂(μ : Measure X) := lintegral_iSup hg hMono
      _ ≤ cLim := iSup_le fun R => le_of_tendsto_of_tendsto'
        (lintegral_cutoff_tendsto hμ hf h₀ (Nat.cast_nonneg R)) hMg
        (fun _ => lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    let B := cLim + 1
    have hB₀ : B ≠ 0 := by simp [B]
    have hBtop : B ≠ ∞ := by simp [B, hcLim]
    have hB : ∀ᶠ n in atTop, c n ≤ B :=
      (hc.eventually (Iio_mem_nhds (ENNReal.lt_add_right hcLim one_ne_zero))).mono fun _ hn => hn.le
    let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / B
    have hδ : 0 < δ := ENNReal.div_pos (by exact_mod_cast hε.ne') hBtop
    obtain ⟨R, hR, hRTail⟩ := hTail δ hδ
    have hcut := lintegral_cutoff_tendsto hμ hf h₀ hR
    let S := f ⁻¹' Ioi R
    have hS : MeasurableSet S := hf.measurable measurableSet_Ioi
    have hErr : ∀ᶠ n in atTop, c n ≤
        (∫⁻ x, ENNReal.ofReal (min (f x) R) ∂(μs n : Measure X)) + ε := by
      filter_upwards [hB, hRTail, hDensity, hUniv] with n hnB hnT hnD hnU
      have hmass : (∫⁻ x in S, ENNReal.ofReal (f x) ∂(μs n : Measure X)) =
          c n * (νs n : Measure X) S := by
        have heq := congrArg (fun m : Measure X => m S) hnD
        simpa only [withDensity_apply _ hS, Measure.smul_apply, smul_eq_mul] using heq
      rw [← hnU, ← lintegral_add_compl _ hS, add_comm, hmass]
      apply add_le_add
      · calc
          _ = ∫⁻ x in Sᶜ, ENNReal.ofReal (min (f x) R) ∂(μs n : Measure X) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem hS.compl] with x hx
            have hx' : f x ≤ R := le_of_not_gt hx
            rw [min_eq_left hx']
          _ ≤ _ := by
            simpa only [Measure.restrict_univ] using
              (lintegral_mono_set (μ := (μs n : Measure X)) (f := fun x =>
                ENNReal.ofReal (min (f x) R)) (subset_univ Sᶜ))
      · calc
          _ ≤ B * δ := mul_le_mul' hnB hnT
          _ = ε := by rw [mul_comm]; exact ENNReal.div_mul_cancel hB₀ hBtop
    have hFinal := le_of_tendsto_of_tendsto hc (hcut.add tendsto_const_nhds) hErr
    exact hFinal.trans (add_le_add_right (hSub R) _)

/-- Tightness of the normalized tilted laws implies the large-density cutoff
condition for moment transfer. -/
theorem lintegral_eq_of_weak_of_tight_tilt
    {μs νs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    {c : ℕ → ℝ≥0∞} {cLim : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 cLim)) (hcLim : cLim ≠ ∞)
    (hDensity : ∀ᶠ n in atTop, (μs n : Measure X).withDensity
      (fun x => ENNReal.ofReal (f x)) = c n • (νs n : Measure X))
    (hTight : IsTightMeasureSet (range fun n => (νs n : Measure X))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) = cLim := by
  apply lintegral_eq_of_weak_of_tilt_tails hμ hf h₀ hc hcLim hDensity
  intro ε hε
  obtain ⟨K, hK, hBound⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight ε hε
  obtain ⟨R, hR⟩ : BddAbove (f '' K) := (hK.image hf).bddAbove
  refine ⟨max 0 R, le_max_left _ _, Eventually.of_forall fun n => ?_⟩
  refine (measure_mono (t := Kᶜ) ?_).trans (hBound _ (mem_range_self n))
  intro x hx hxK
  exact not_lt_of_ge ((hR (mem_image_of_mem f hxK)).trans (le_max_right _ _)) hx

end

end SixVertexJams
