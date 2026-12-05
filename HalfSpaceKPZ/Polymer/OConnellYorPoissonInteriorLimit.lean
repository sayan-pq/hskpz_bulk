module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonCoalescingBridge
import Mathlib.Topology.Instances.Matrix

/-! # Diffusive local limit for interior nonintersecting Poisson transitions -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- The ordered deterministic heat determinant between two separated
configurations in the continuum coordinates. -/
@[expose] def oyGaussianTransition {m : ℕ} (t : ℝ) (x y : Fin m → ℝ) : ℝ :=
  (Matrix.of fun i j ↦ heatKernel t.toNNReal (y j-x i)).det

/-- At a positive elapsed time, every fixed interior Poisson transition
determinant converges to the heat determinant in the centered diffusive
spatial coordinates. -/
theorem tendsto_oyPoissonNonintersectingTransition {m : ℕ} {d : ℝ} (hd : 0 < d)
    (a b : ℕ → OYParticleConfiguration m) (x y : Fin m → ℝ)
    (hR : ∀ i j, Tendsto (fun N : ℕ ↦ (((b N).level j:ℝ)-((a N).level i:ℝ))/N) atTop (𝓝 d))
    (hZ : ∀ i j, Tendsto (fun N : ℕ ↦ ((((b N).level j:ℝ)-((a N).level i:ℝ))-(N:ℝ)*d)/√(N:ℝ))
      atTop (𝓝 (y j-x i))) :
    Tendsto (fun N : ℕ ↦ (√(N:ℝ))^m*oyPoissonNonintersectingTransition (N:ℝ≥0) d (a N) (b N)) atTop
      (𝓝 (oyGaussianTransition d x y)) := by
  let M (N : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    √(N:ℝ)*oyPoissonAtom (((N:ℝ)*d).toNNReal) (((b N).level j:ℤ)-((a N).level i:ℤ))
  have hM : Tendsto M atTop (𝓝 (Matrix.of fun i j ↦ heatKernel d.toNNReal (y j-x i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let k (N : ℕ) := (b N).level j-(a N).level i
    have hLe : ∀ᶠ N : ℕ in atTop, (a N).level i ≤ (b N).level j := by
      filter_upwards [(hR i j).eventually_const_lt hd,eventually_gt_atTop (0:ℕ)] with N hD hN
      have hP := (lt_div_iff₀ (Nat.cast_pos.mpr hN)).mp hD
      have hR' : ((a N).level i:ℝ) ≤ ((b N).level j:ℝ) := by linarith
      exact_mod_cast hR'
    have hK : ∀ᶠ N : ℕ in atTop, (k N:ℝ) = ((b N).level j:ℝ)-((a N).level i:ℝ) :=
      hLe.mono (fun N hN ↦ Nat.cast_sub hN)
    have h₁ : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 d) :=
      (hR i j).congr' (hK.mono fun _ h ↦ by dsimp only; rw [h])
    have h₂ : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*d)/√(N:ℝ)) atTop (𝓝 (y j-x i)) :=
      (hZ i j).congr' (hK.mono fun _ h ↦ by dsimp only; rw [h])
    refine (tendsto_sqrt_mul_poissonMeasure_real_singleton hd h₁ h₂).congr' ?_
    filter_upwards [hLe] with N hN
    change _ = √(N:ℝ)*oyPoissonAtom (((N:ℝ)*d).toNNReal) (((b N).level j:ℤ)-((a N).level i:ℤ))
    rw [← Int.natCast_sub hN,oyPoissonAtom_natCast]
  refine (continuous_id.matrix_det.continuousAt.tendsto.comp hM).congr' ?_
  exact Eventually.of_forall fun N ↦ by
    change (M N).det = _
    have he : M N = √(N:ℝ) • Matrix.of (fun i j ↦ oyPoissonAtom (((N:ℝ)*d).toNNReal)
        (((b N).level j:ℤ)-((a N).level i:ℤ))) := by ext i j; rfl
    simp only [he,Matrix.det_smul,Fintype.card_fin,oyPoissonNonintersectingTransition,NNReal.coe_natCast]

/-- When both interior configurations are given as locations at macroscopic
times, their centered scalings imply the separated transition limit. -/
theorem tendsto_oyPoissonNonintersectingTransition_of_times {m : ℕ} {s t : ℝ} (hst : s < t)
    (a b : ℕ → OYParticleConfiguration m) (x y : Fin m → ℝ)
    (ha : ∀ i, Tendsto (fun N : ℕ ↦ ((a N).level i:ℝ)/N) atTop (𝓝 s))
    (hb : ∀ j, Tendsto (fun N : ℕ ↦ ((b N).level j:ℝ)/N) atTop (𝓝 t))
    (hx : ∀ i, Tendsto (fun N : ℕ ↦ (((a N).level i:ℝ)-(N:ℝ)*s)/√(N:ℝ)) atTop (𝓝 (x i)))
    (hy : ∀ j, Tendsto (fun N : ℕ ↦ (((b N).level j:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 (y j))) :
    Tendsto (fun N : ℕ ↦ (√(N:ℝ))^m*oyPoissonNonintersectingTransition (N:ℝ≥0) (t-s) (a N) (b N)) atTop
      (𝓝 (oyGaussianTransition (t-s) x y)) := by
  apply tendsto_oyPoissonNonintersectingTransition (sub_pos.mpr hst) a b x y
  · intro i j
    simpa only [← sub_div] using (hb j).sub (ha i)
  · intro i j
    refine ((hy j).sub (hx i)).congr' ?_
    exact Eventually.of_forall (fun N ↦ by dsimp only; rw [← sub_div]; ring)

end HalfSpaceKPZ.Polymer
