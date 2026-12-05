module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialCellLimit

/-! # Convergence of fixed-cut Poisson bridge spatial marginals -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- Insert the selected coordinate at each time cut, leaving all other
coordinates as integration variables. -/
@[expose] def oyInsertCutCoordinates {m r : ℕ} {α : Type*}
    (i : Fin (r+1) → Fin (m+1)) (y : Fin (r+1) → α) (v : Fin (r+1) → Fin m → α) :
    Fin (r+1) → Fin (m+1) → α :=
  fun j ↦ (i j).insertNth (y j) (v j)

theorem continuous_oyInsertCutCoordinates {m r : ℕ}
    (i : Fin (r+1) → Fin (m+1)) (y : Fin (r+1) → ℝ) :
    Continuous (oyInsertCutCoordinates i y) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro a
  refine Fin.succAboveCases (i := i j) ?_ (fun l ↦ ?_) a
  · simpa only [oyInsertCutCoordinates,Fin.insertNth_apply_same] using
      (continuous_const : Continuous (fun _ : Fin (r+1) → Fin m → ℝ ↦ y j))
  · simp only [oyInsertCutCoordinates,Fin.insertNth_apply_succAbove]
    exact (continuous_apply l).comp (continuous_apply j)

theorem oyPoissonMultiCutSpatialEnvelope_insertCutCoordinates {m r : ℕ} (C β : ℝ)
    (i : Fin (r+1) → Fin (m+1)) (y : Fin (r+1) → ℝ) (v : Fin (r+1) → Fin m → ℝ) :
    oyPoissonMultiCutSpatialEnvelope C β (oyInsertCutCoordinates i y v) =
      oyPoissonMultiCutSpatialEnvelope (C * exp (-β * ∑ j, |y j|)) β v := by
  have h (j : Fin (r+1)) :
      oyParticleAbsoluteSum (oyInsertCutCoordinates i y v j) = |y j| + oyParticleAbsoluteSum (v j) := by
    unfold oyParticleAbsoluteSum
    rw [Fin.sum_univ_succAbove _ (i j)]
    simp only [oyInsertCutCoordinates,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  unfold oyPoissonMultiCutSpatialEnvelope
  simp_rw [h]
  rw [sum_add_distrib,mul_add,exp_add,mul_assoc]

/-- Each fixed assignment of one particle rank per cut has an integrable
spatial envelope in the remaining coordinates. -/
theorem exists_oyPoissonCylinderStepDensity_le_marginalEnvelope {m r : ℕ}
    {t x : ℝ} {k : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i : Fin (r+1) → Fin (m+1)) (y : Fin (r+1) → ℝ) (v : Fin (r+1) → Fin m → ℝ),
      ‖oyPoissonCylinderStepDensity N (k N) u t (oyInsertCutCoordinates i y v)‖ ≤
        oyPoissonMultiCutSpatialEnvelope (C * exp (-β * ∑ j, |y j|)) β v := by
  obtain ⟨C,β,hC,hβ,h⟩ := exists_oyPoissonCylinderStepDensity_le_spatialEnvelope
    (m := m+1) u hu h₀ hT hk hx
  refine ⟨C,β,hC,hβ,?_⟩
  filter_upwards [h] with N hN i y v
  exact (hN _).trans_eq (oyPoissonMultiCutSpatialEnvelope_insertCutCoordinates C β i y v)

/-- Integrating any specified choice of unused ranks at fixed cuts commutes
with the pinned Poisson-to-Gaussian spatial limit. -/
theorem tendsto_integral_oyPoissonCylinderStepDensity_insertCutCoordinates {m r : ℕ}
    {t x : ℝ} {k : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (i : Fin (r+1) → Fin (m+1)) (y : Fin (r+1) → ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ v, oyPoissonCylinderStepDensity N (k N) u t (oyInsertCutCoordinates i y v))
      atTop (𝓝 (∫ v, oyGaussianCylinderDensity u t x (oyInsertCutCoordinates i y v))) := by
  obtain ⟨C,β,_,hβ,h⟩ := exists_oyPoissonCylinderStepDensity_le_marginalEnvelope
    (m := m) u hu h₀ hT hk hx
  let D := C * exp (-β * ∑ j, |y j|)
  apply tendsto_integral_filter_of_dominated_convergence (oyPoissonMultiCutSpatialEnvelope D β)
  · exact Eventually.of_forall (fun N ↦ ((measurable_oyPoissonCylinderStepDensity (m+1) N (k N) u t).comp
      (continuous_oyInsertCutCoordinates i y).measurable).aestronglyMeasurable)
  · filter_upwards [h] with N hN
    exact ae_of_all _ (hN i y)
  · exact integrable_oyPoissonMultiCutSpatialEnvelope m r D hβ
  · exact ae_of_all _ (fun v ↦ tendsto_oyPoissonCylinderStepDensity u hu h₀ hT hk hx (oyInsertCutCoordinates i y v))

end HalfSpaceKPZ.Polymer
