module

public import HalfSpaceKPZ.Polymer.OConnellYorOverlapMeasures

/-! # Uniform truncation with only a bad one-dimensional time strip -/

noncomputable section

public section

open Finset MeasureTheory Set

universe u v

namespace HalfSpaceKPZ.Polymer

/-- Uniform higher-order bad-time control from the expected mass of one time
strip and an exponential bound for the whole nonnegative occupation. -/
theorem exists_oyUpperStripOccupationThreshold {T : Type u} [MeasurableSpace T]
    (r : ℕ) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type v} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure T) [IsFiniteMeasure ν]
      {F : Ω × T → ℝ} {C : ℝ}, Measurable F → (∀ z, 0 ≤ F z ∧ F z ≤ C) →
      ∀ {B : Set T} {D : Set (Fin (r+1) → T)}, MeasurableSet B → MeasurableSet D →
      D ⊆ {q | ∃ i, q i ∈ B} →
      (∫ ω, Real.exp (∫ u, F (ω,u) ∂ν) ∂μ) ≤ M →
      (∫ u in B, (∫ ω, F (ω,u) ∂μ) ∂ν) ≤ η →
      (∫ q in D, (∫ ω, ∏ i : Fin (r+1), F (ω,q i) ∂μ) ∂(Measure.pi fun _ : Fin (r+1) ↦ ν)) < ε := by
  have hGeneral : ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type v} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure T) [IsFiniteMeasure ν]
      {F : Ω × T → ℝ} {C : ℝ}, Measurable F → (∀ z, 0 ≤ F z ∧ F z ≤ C) →
      ∀ {B : Set T} {D : Set (Fin (r+1) → T)}, MeasurableSet B → MeasurableSet D →
      D ⊆ {q | ∃ i, q i ∈ B} →
      (∫ ω, Real.exp (∫ u, F (ω,u) ∂ν) ∂μ) ≤ M →
      (∫ u in B, (∫ ω, F (ω,u) ∂μ) ∂ν) ≤ η →
      (∫ ω, (Measure.pi fun _ : Fin (r+1) ↦ oyOverlapTimeMeasure ν (fun u ↦ F (ω,u))).real D ∂μ) < ε := by
    cases r with
    | zero =>
      refine ⟨ε/2,half_pos hε,?_⟩
      intro Ω _ μ _ ν _ F C mF hF B D hB hD hSub _ hLow
      let ρ (ω : Ω) := oyOverlapTimeMeasure ν (fun u ↦ F (ω,u))
      have hI (ω : Ω) : Integrable (fun u ↦ F (ω,u)) ν :=
        Integrable.of_bound (mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
          (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hF (ω,u)).1]; exact (hF (ω,u)).2)
      let (ω : Ω) := isFiniteMeasure_oyOverlapTimeMeasure (hI ω) (fun u ↦ (hF (ω,u)).1)
      have hSub' : D ⊆ oyBadTimeTuples 1 B (∅ : Set (T × T)) := fun q hq ↦ Or.inl (hSub hq)
      have hPt (ω : Ω) : (Measure.pi fun _ : Fin 1 ↦ ρ ω).real D ≤ (ρ ω).real B :=
        (measureReal_mono hSub').trans_eq (measureReal_oyBadTimeTuples_one (ρ ω) hB ∅)
      have hIntY : Integrable (fun ω ↦ (ρ ω).real B) μ := by
        simp_rw [show ∀ ω, (ρ ω).real B = ∫ u in B, F (ω,u) ∂ν from fun ω ↦
          measureReal_oyOverlapTimeMeasure ν (hI ω) (fun u ↦ (hF (ω,u)).1) hB]
        have hP : Integrable F (μ.prod (ν.restrict B)) := Integrable.of_bound mF.aestronglyMeasurable C
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hF z).1]; exact (hF z).2)
        exact hP.integral_prod_left
      have hMeas := (measurable_integral_measureReal_pi_oyOverlapTimeMeasure μ ν 1 mF hF hD).1
      have hIntD : Integrable (fun ω ↦ (Measure.pi fun _ : Fin 1 ↦ ρ ω).real D) μ :=
        hIntY.mono_nonneg hMeas.aestronglyMeasurable
          (ae_of_all μ fun _ ↦ measureReal_nonneg) (ae_of_all μ hPt)
      change (∫ ω, (Measure.pi fun _ : Fin 1 ↦ ρ ω).real D ∂μ) < ε
      refine (integral_mono hIntD hIntY hPt).trans_lt ?_
      have hIY := integral_measureReal_oyOverlapTimeMeasure μ ν mF hF hB
      change (∫ ω, (ρ ω).real B ∂μ) = _ at hIY
      exact (hIY ▸ hLow).trans_lt (half_lt_self hε)
    | succ r =>
      obtain ⟨η,hη,hThreshold⟩ := exists_oyBadTimeProduct_threshold (T := T) r hM hε
      refine ⟨η,hη,?_⟩
      intro Ω _ μ _ ν _ F C mF hF B D hB hD hSub hExp hLow
      let ρ (ω : Ω) := oyOverlapTimeMeasure ν (fun u ↦ F (ω,u))
      have hI (ω : Ω) : Integrable (fun u ↦ F (ω,u)) ν :=
        Integrable.of_bound (mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
          (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hF (ω,u)).1]; exact (hF (ω,u)).2)
      let (ω : Ω) := isFiniteMeasure_oyOverlapTimeMeasure (hI ω) (fun u ↦ (hF (ω,u)).1)
      have hReal (ω : Ω) {B' : Set T} (hB' : MeasurableSet B') :
          (ρ ω).real B' = ∫ u in B', F (ω,u) ∂ν :=
        measureReal_oyOverlapTimeMeasure ν (hI ω) (fun u ↦ (hF (ω,u)).1) hB'
      have hMeas {B' : Set T} (hB' : MeasurableSet B') : Measurable (fun ω ↦ (ρ ω).real B') := by
        simp_rw [hReal _ hB']
        exact (mF.stronglyMeasurable.integral_prod_right' (ν := ν.restrict B')).measurable
      have hMeasD := (measurable_integral_measureReal_pi_oyOverlapTimeMeasure μ ν (r+2) mF hF hD).1
      have hExpMeas : Measurable (fun ω ↦ Real.exp ((ρ ω).real univ)) :=
        Real.measurable_exp.comp (hMeas MeasurableSet.univ)
      have hExpInt : Integrable (fun ω ↦ Real.exp ((ρ ω).real univ)) μ := by
        apply Integrable.of_bound hExpMeas.aestronglyMeasurable (Real.exp (C*ν.real univ))
        apply ae_of_all
        intro ω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, hReal _ MeasurableSet.univ, setIntegral_univ]
        apply Real.exp_le_exp.mpr
        simpa [integral_const,smul_eq_mul,mul_comm] using
          (integral_mono (hI ω) (integrable_const C) (fun u ↦ (hF (ω,u)).2))
      have hExp' : (∫ ω, Real.exp ((ρ ω).real univ) ∂μ) ≤ M := by
        simpa only [hReal _ MeasurableSet.univ,setIntegral_univ] using hExp
      have hLow' : (∫ ω, (ρ ω).real B ∂μ) ≤ η :=
        (integral_measureReal_oyOverlapTimeMeasure μ ν mF hF hB).trans_le hLow
      have hSub' : D ⊆ oyBadTimeTuples (r+2) B (∅ : Set (T × T)) := fun q hq ↦ Or.inl (hSub hq)
      exact hThreshold μ ρ hB MeasurableSet.empty hSub'
        (hMeas MeasurableSet.univ).aestronglyMeasurable (hMeas hB).aestronglyMeasurable
        (by simpa only [measureReal_empty] using aestronglyMeasurable_const (b := (0:ℝ)))
        hMeasD.aestronglyMeasurable hExpInt hExp' hLow' (by simpa using hη.le)
  obtain ⟨η,hη,h⟩ := hGeneral
  refine ⟨η,hη,?_⟩
  intro Ω _ μ _ ν _ F C mF hF B D hB hD hSub hExp hLow
  rw [← (measurable_integral_measureReal_pi_oyOverlapTimeMeasure μ ν (r+1) mF hF hD).2]
  exact h μ ν mF hF hB hD hSub hExp hLow

end HalfSpaceKPZ.Polymer
