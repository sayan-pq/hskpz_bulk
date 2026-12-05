module

public import HalfSpaceKPZ.Polymer.OURefinementMoment

/-! # Passing fourth moments from uniform refinements to an OU endpoint pair -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The correlation of one step in a uniform `(m+1)`-step refinement of
a positive physical time interval. -/
@[expose] def ouRefinementCorrelation (T : ℝ) (hT : 0 < T) (m : ℕ) : Ioo (0:ℝ) 1 :=
  ⟨exp (-(T/((m:ℝ)+1))), exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩

theorem ouRefinementCorrelation_pow (T : ℝ) (hT : 0 < T) (m : ℕ) :
    (ouRefinementCorrelation T hT m : ℝ)^(m+1) = exp (-T) := by
  change exp (-(T/((m:ℝ)+1)))^(m+1) = exp (-T)
  rw [← Real.exp_natCast_mul]
  congr 1
  rw [Nat.cast_add,Nat.cast_one]
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp

/-- A uniform endpoint bound on sufficiently fine homogeneous chains
gives the same bound for the actual one-step endpoint pair law. -/
theorem noncollidingOUChain_observable_absMoment_of_refinement {n : ℕ}
    (F : OUCoordinateObservable n) (q : ℕ)
    (r : ℕ → Ioo (0:ℝ) 1) (C T : ℝ) (hT : 0 < T)
    (h : ∀ᶠ m : ℕ in atTop,
      let ρ := ouRefinementCorrelation T hT m
      let μ := noncollidingOUChain (n+1) (fun _ ↦ ρ)
      μ.map (fun ω ↦ (ω 0,ω (m+1))) =
        (noncollidingOUChain (n+1) r).map (fun ω ↦ (ω 0,ω 1)) ∧
      Integrable (fun ω ↦ |F.observe (ω (m+1))-F.observe (ω 0)|^q) μ ∧
      (∫ ω, |F.observe (ω (m+1))-F.observe (ω 0)|^q ∂μ) ≤ C*T^(q/2))
    : Integrable (fun ω ↦ |F.observe (ω 0)-F.observe (ω 1)|^q)
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, |F.observe (ω 0)-F.observe (ω 1)|^q
        ∂noncollidingOUChain (n+1) r) ≤ C*T^(q/2) := by
  obtain ⟨m,hm⟩ := h.exists
  dsimp only at hm
  obtain ⟨hLaw,hI,hM⟩ := hm
  let G (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) :=
    |F.observe p.1-F.observe p.2|^q
  have mF : Measurable G := ((F.measurable.comp measurable_fst).sub
    (F.measurable.comp measurable_snd)).norm.pow_const _
  have mPair (k : ℕ) : Measurable (fun ω : ℕ → Fin (n+1) → ℝ ↦ (ω 0,ω k)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply k)
  have hEq (x y : ℝ) : |x-y|^q = |y-x|^q := by rw [abs_sub_comm x y]
  let ν := noncollidingOUChain (n+1) r
  let μ := noncollidingOUChain (n+1) (fun _ ↦ ouRefinementCorrelation T hT m)
  have hI' : Integrable G (μ.map (fun ω ↦ (ω 0,ω (m+1)))) := by
    rw [integrable_map_measure mF.aestronglyMeasurable (mPair (m+1)).aemeasurable]
    exact hI.congr (Eventually.of_forall fun ω ↦ hEq (F.observe (ω (m+1)))
      (F.observe (ω 0)))
  have hM' : (∫ p, G p ∂μ.map (fun ω ↦ (ω 0,ω (m+1)))) ≤ C*T^(q/2) := by
    rw [integral_map (mPair (m+1)).aemeasurable mF.aestronglyMeasurable]
    have he : (fun ω : ℕ → Fin (n+1) → ℝ ↦ G (ω 0,ω (m+1))) =
        fun ω ↦ |F.observe (ω (m+1))-F.observe (ω 0)|^q := by
      funext ω
      exact hEq (F.observe (ω 0)) (F.observe (ω (m+1)))
    simpa only [he] using hM
  change μ.map (fun ω ↦ (ω 0,ω (m+1))) = ν.map (fun ω ↦ (ω 0,ω 1)) at hLaw
  rw [hLaw, integrable_map_measure mF.aestronglyMeasurable (mPair 1).aemeasurable] at hI'
  rw [hLaw, integral_map (mPair 1).aemeasurable mF.aestronglyMeasurable] at hM'
  exact ⟨hI',hM'⟩

theorem noncollidingOUChain_observable_fourthMoment_of_refinement {n : ℕ}
    (F : OUCoordinateObservable n)
    (r : ℕ → Ioo (0:ℝ) 1) (C T : ℝ) (hT : 0 < T)
    (h : ∀ᶠ m : ℕ in atTop,
      let ρ := ouRefinementCorrelation T hT m
      let μ := noncollidingOUChain (n+1) (fun _ ↦ ρ)
      μ.map (fun ω ↦ (ω 0,ω (m+1))) =
        (noncollidingOUChain (n+1) r).map (fun ω ↦ (ω 0,ω 1)) ∧
      Integrable (fun ω ↦ (F.observe (ω (m+1))-F.observe (ω 0))^4) μ ∧
      (∫ ω, (F.observe (ω (m+1))-F.observe (ω 0))^4 ∂μ) ≤ C*T^2)
    : Integrable (fun ω ↦ (F.observe (ω 0)-F.observe (ω 1))^4)
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (F.observe (ω 0)-F.observe (ω 1))^4
        ∂noncollidingOUChain (n+1) r) ≤ C*T^2 := by
  have hAbs (x : ℝ) : |x|^4 = x^4 :=
    (pow_abs x 4).trans (abs_of_nonneg (by positivity))
  simpa only [hAbs,show (4:ℕ)/2=2 by decide] using
    noncollidingOUChain_observable_absMoment_of_refinement F 4 r C T hT (by
      simpa only [hAbs,show (4:ℕ)/2=2 by decide] using h)

end HalfSpaceKPZ.Polymer
