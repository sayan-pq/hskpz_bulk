module

public import HalfSpaceKPZ.Polymer.InverseGamma
public import HalfSpaceKPZ.Polymer.Lattice
public import HalfSpaceKPZ.Polymer.Quantile
public import Mathlib.Probability.Independence.InfinitePi

/-! # A common environment for the discrete log-gamma polymers -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- Bulk coordinates contain weights, and diagonal coordinates contain the shared uniforms. -/
abbrev EnvironmentCoordinate : Site ⊕ ℤ → Type
  | .inl _ => ℝ
  | .inr _ => UnitUniformSample

instance (i : Site ⊕ ℤ) : MeasurableSpace (EnvironmentCoordinate i) := by
  cases i
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace UnitUniformSample)

abbrev Environment := ∀ i, EnvironmentCoordinate i

/-- One-dimensional laws for the coordinates, with bulk shape (2\theta). -/
noncomputable def coordinateLaw (θ : ℝ) :
    (i : Site ⊕ ℤ) → Measure (EnvironmentCoordinate i)
  | .inl _ => inverseGammaMeasure (2 * θ)
  | .inr _ => unitUniform

private theorem isProbabilityMeasure_coordinateLaw {θ : ℝ} (hθ : 0 < θ)
    (i : Site ⊕ ℤ) : IsProbabilityMeasure (coordinateLaw θ i) := by
  cases i
  · exact isProbabilityMeasure_inverseGammaMeasure (mul_pos two_pos hθ)
  · exact inferInstanceAs (IsProbabilityMeasure unitUniform)

/-- One product probability space carries both the bulk weights and the diagonal uniforms. -/
noncomputable def environmentLaw (θ : ℝ) : Measure Environment :=
  Measure.infinitePi (coordinateLaw θ)

theorem isProbabilityMeasure_environmentLaw {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (environmentLaw θ) := by
  let _ : ∀ i, IsProbabilityMeasure (coordinateLaw θ i) := isProbabilityMeasure_coordinateLaw hθ
  unfold environmentLaw
  infer_instance

theorem iIndepFun_environment_coordinates {θ : ℝ} (hθ : 0 < θ) :
    iIndepFun (fun i (ω : Environment) ↦ ω i) (environmentLaw θ) := by
  let _ : ∀ i, IsProbabilityMeasure (coordinateLaw θ i) := isProbabilityMeasure_coordinateLaw hθ
  unfold environmentLaw
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

theorem map_environment_coordinate {θ : ℝ} (hθ : 0 < θ) (i : Site ⊕ ℤ) :
    (environmentLaw θ).map (fun ω ↦ ω i) = coordinateLaw θ i := by
  let _ : ∀ j, IsProbabilityMeasure (coordinateLaw θ j) := isProbabilityMeasure_coordinateLaw hθ
  unfold environmentLaw
  exact Measure.infinitePi_map_eval _ i

theorem map_environment_diagonal_uniform {θ : ℝ} (hθ : 0 < θ) (j : ℤ) :
    (environmentLaw θ).map (fun ω ↦ ω (.inr j)) = unitUniform :=
  map_environment_coordinate hθ (.inr j)

/-- The full-space weights use the bulk coordinates directly. -/
@[expose] def bulkWeight (ω : Environment) (p : Site) : ℝ :=
  ω (.inl p)

theorem measurable_environment_bulkWeight (p : Site) : Measurable (fun ω ↦ bulkWeight ω p) :=
  measurable_pi_apply (Sum.inl p : Site ⊕ ℤ)

/-- Every boundary parameter uses the same uniform draw at a given diagonal site. -/
noncomputable def boundaryWeight (θ α : ℝ) (ω : Environment) (j : ℤ) : ℝ :=
  quantile (inverseGammaMeasure (θ + α)) (ω (.inr j))

theorem boundaryWeight_eq_of_uniform_eq (θ α : ℝ) {ω ω' : Environment} {j j' : ℤ}
    (h : ω (.inr j) = ω' (.inr j')) : boundaryWeight θ α ω j = boundaryWeight θ α ω' j' := by
  unfold boundaryWeight
  rw [h]

theorem measurable_environment_boundaryWeight (θ α : ℝ) (j : ℤ) :
    Measurable (fun ω ↦ boundaryWeight θ α ω j) :=
  (measurable_quantile _).comp (measurable_pi_apply (Sum.inr j : Site ⊕ ℤ))

theorem map_environment_bulkWeight {θ : ℝ} (hθ : 0 < θ) (p : Site) :
    (environmentLaw θ).map (fun ω ↦ bulkWeight ω p) = inverseGammaMeasure (2 * θ) :=
  map_environment_coordinate hθ (.inl p)

theorem ae_bulkWeight_pos {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ ω ∂environmentLaw θ, ∀ p, 0 < bulkWeight ω p := by
  rw [ae_all_iff]
  intro p
  have hm : Measurable (fun ω : Environment ↦ bulkWeight ω p) :=
    measurable_pi_apply (Sum.inl p : Site ⊕ ℤ)
  apply (ae_map_iff hm.aemeasurable measurableSet_Ioi).mp
  rw [map_environment_bulkWeight hθ]
  exact inverseGammaMeasure_ae_pos _

theorem map_environment_boundaryWeight {θ α : ℝ} (hθ : 0 < θ)
    (hα : 0 < θ + α) (j : ℤ) :
    (environmentLaw θ).map (fun ω ↦ boundaryWeight θ α ω j) = inverseGammaMeasure (θ + α) := by
  let _ := isProbabilityMeasure_inverseGammaMeasure hα
  have hcoord : Measurable (fun ω : Environment ↦ ω (.inr j)) := measurable_pi_apply _
  change (environmentLaw θ).map
    (quantile (inverseGammaMeasure (θ + α)) ∘ fun ω ↦ ω (.inr j)) = _
  rw [← Measure.map_map (measurable_quantile _) hcoord, map_environment_coordinate hθ]
  exact map_quantile _

theorem boundaryWeight_antitone {θ α β : ℝ} (hα : 0 < θ + α) (hαβ : α ≤ β)
    (ω : Environment) (j : ℤ) : boundaryWeight θ β ω j ≤ boundaryWeight θ α ω j := by
  exact quantile_le_of_cdf_le (inverseGamma_cdf_monotone_shape hα (add_le_add_right hαβ θ)) _

theorem boundaryWeight_pos {θ α : ℝ} (hα : 0 < θ + α) (ω : Environment) (j : ℤ) :
    0 < boundaryWeight θ α ω j := by
  apply lt_of_not_ge
  intro hb
  have hu := (quantile_le_iff (inverseGammaMeasure (θ + α)) (ω (.inr j)) 0).mp hb
  rw [inverseGammaMeasure_cdf_of_nonpos hα le_rfl] at hu
  exact (not_le_of_gt (ω (.inr j)).property.1) hu

/-- The actual bulk and Robin diagonal weights at a fixed parameter are mutually independent. -/
theorem iIndepFun_environment_weights {θ : ℝ} (hθ : 0 < θ) (α : ℝ) :
    iIndepFun (fun (i : Site ⊕ ℤ) (ω : Environment) ↦ match i with
      | .inl p => bulkWeight ω p
      | .inr j => boundaryWeight θ α ω j) (environmentLaw θ) := by
  let transform : (i : Site ⊕ ℤ) → EnvironmentCoordinate i → ℝ
    | .inl _ => id
    | .inr _ => quantile (inverseGammaMeasure (θ + α))
  have hmeas (i : Site ⊕ ℤ) : Measurable (transform i) := by
    cases i
    · exact measurable_id
    · exact measurable_quantile _
  have heq (i : Site ⊕ ℤ) (ω : Environment) : transform i (ω i) =
      (match i with | .inl p => bulkWeight ω p | .inr j => boundaryWeight θ α ω j) := by
    cases i <;> rfl
  have h := (iIndepFun_environment_coordinates hθ).comp transform hmeas
  change iIndepFun (fun i (ω : Environment) ↦ transform i (ω i)) (environmentLaw θ) at h
  simpa only [heq] using h

end HalfSpaceKPZ.Polymer
