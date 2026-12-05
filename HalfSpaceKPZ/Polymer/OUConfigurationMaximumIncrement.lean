module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckFiniteLaws

/-! # Infinitesimal Gaussian interpolation of a labelled maximum -/

noncomputable section

public section

open Filter Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The maximum changes by at most the largest coordinate displacement. -/
theorem abs_configurationMaximum_sub_le {n : ℕ} (x y : Fin (n+1) → ℝ) (D : ℝ)
    (h : ∀ i, |x i-y i| ≤ D) : |configurationMaximum x-configurationMaximum y| ≤ D := by
  have hXY : configurationMaximum x ≤ configurationMaximum y+D := by
    apply (configurationMaximum_le_iff _ _).mpr
    intro i
    have hi := (abs_le.mp (h i)).2
    have hM := (configurationMaximum_le_iff y (configurationMaximum y)).mp le_rfl i
    linarith
  have hYX : configurationMaximum y ≤ configurationMaximum x+D := by
    apply (configurationMaximum_le_iff _ _).mpr
    intro i
    have hi := (abs_le.mp (h i)).1
    have hM := (configurationMaximum_le_iff x (configurationMaximum x)).mp le_rfl i
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If a coordinate dominates all the others, it is the configuration maximum. -/
theorem configurationMaximum_eq_of_ge {n : ℕ} (x : Fin (n+1) → ℝ) (j : Fin (n+1))
    (hj : ∀ i, x i ≤ x j) : configurationMaximum x = x j :=
  le_antisymm ((configurationMaximum_le_iff x (x j)).mpr hj)
    ((configurationMaximum_le_iff x (configurationMaximum x)).mp le_rfl j)

theorem configurationMaximum_perm {n : ℕ} (x : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin (n+1))) :
    configurationMaximum (x ∘ σ) = configurationMaximum x := by
  apply le_antisymm
  · exact (configurationMaximum_le_iff _ _).mpr fun i ↦
      (configurationMaximum_le_iff _ _).mp le_rfl (σ i)
  · apply (configurationMaximum_le_iff _ _).mpr
    intro i
    have hi := (configurationMaximum_le_iff (x ∘ σ) _).mp le_rfl (σ.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi

/-- The positive noise amplitude in the rational parametrization of an OU step. -/
@[expose] def ouIncrementScale (d : ℝ) : ℝ := (2*d)/(1+d^2)

/-- The OU correlation in the same parametrization. -/
@[expose] def ouIncrementCorrelation (d : ℝ) : ℝ := (1-d^2)/(1+d^2)

theorem ouIncrementScale_pos {d : ℝ} (hd : 0 < d) : 0 < ouIncrementScale d := by
  unfold ouIncrementScale
  positivity

theorem ouIncrementCorrelation_sq_add_scale_sq (d : ℝ) :
    ouIncrementCorrelation d^2 + ouIncrementScale d^2 = 1 := by
  unfold ouIncrementCorrelation ouIncrementScale
  field_simp
  ring

/-- This formula makes the normalized interpolation increment explicit. -/
theorem ouIncrement_affine_eq {n : ℕ} (d : ℝ) (x z : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ouIncrementCorrelation d*x i+ouIncrementScale d*z i =
      x i+ouIncrementScale d*(z i-d*x i) := by
  unfold ouIncrementCorrelation ouIncrementScale
  field_simp
  ring

/-- Configuration obtained by applying independent Gaussian OU increments coordinate-wise. -/
@[expose] def ouIncrementConfiguration {n : ℕ} (d : ℝ) (x z : Fin (n+1) → ℝ) :
    Fin (n+1) → ℝ :=
  fun i ↦ x i+ouIncrementScale d*(z i-d*x i)

/-- Maximum increment divided by the scalar Gaussian noise amplitude. -/
@[expose] def ouNormalizedMaximumIncrement {n : ℕ} (d : ℝ) (x z : Fin (n+1) → ℝ) : ℝ :=
  (configurationMaximum (ouIncrementConfiguration d x z)-configurationMaximum x)/ouIncrementScale d

/-- For a configuration with a unique highest coordinate, the normalized
maximum displacement converges to the Gaussian increment at that coordinate. -/
theorem tendsto_ouNormalizedMaximumIncrement {n : ℕ} (x z : Fin (n+1) → ℝ)
    (j : Fin (n+1)) (hj : ∀ i, i ≠ j → x i < x j) :
    Tendsto (fun d ↦ ouNormalizedMaximumIncrement d x z) (𝓝[>] (0:ℝ)) (𝓝 (z j)) := by
  have cS : Continuous ouIncrementScale := by
    unfold ouIncrementScale
    exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) (fun d ↦ by positivity)
  have hc (i : Fin (n+1)) : Continuous (fun d ↦ ouIncrementConfiguration d x z i) :=
    continuous_const.add (cS.mul (continuous_const.sub (continuous_id.mul continuous_const)))
  have h₀ (i : Fin (n+1)) : ouIncrementConfiguration 0 x z i = x i := by
    simp [ouIncrementConfiguration,ouIncrementScale]
  have ht (i : Fin (n+1)) :
      Tendsto (fun d ↦ ouIncrementConfiguration d x z i) (𝓝[>] (0:ℝ)) (𝓝 (x i)) := by
    rw [← h₀ i]
    exact (hc i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hTop : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, ouIncrementConfiguration d x z i ≤ ouIncrementConfiguration d x z j := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i = j
    · exact Eventually.of_forall fun d ↦ by simp [hi]
    · exact ((ht i).eventually_lt (ht j) (hj i hi)).mono fun _ h ↦ h.le
  have hBase := configurationMaximum_eq_of_ge x j (fun i ↦ by
    by_cases h : i = j
    · simp [h]
    · exact (hj i h).le)
  have ht' : Tendsto (fun d : ℝ ↦ z j-d*x j) (𝓝[>] (0:ℝ)) (𝓝 (z j)) := by
    have hc' : Continuous (fun d : ℝ ↦ z j-d*x j) := continuous_const.sub (continuous_id.mul continuous_const)
    simpa only [zero_mul, sub_zero] using hc'.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  refine ht'.congr' ?_
  filter_upwards [hTop,self_mem_nhdsWithin] with d hdTop hd
  rw [ouNormalizedMaximumIncrement,configurationMaximum_eq_of_ge _ j hdTop,hBase,
    ouIncrementConfiguration,add_sub_cancel_left,mul_div_cancel_left₀ _ (ouIncrementScale_pos hd).ne']

end HalfSpaceKPZ.Polymer
