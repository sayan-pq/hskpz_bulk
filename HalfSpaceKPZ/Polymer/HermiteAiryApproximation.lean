module

public import HalfSpaceKPZ.Polymer.AiryGapRectangleLimit
public import HalfSpaceKPZ.Polymer.AiryExtendedProjectivity
public import HalfSpaceKPZ.Polymer.HermiteEnsembleGap
public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckFiniteLaws

import Mathlib.Data.Fin.Tuple.Sort

/-! # Hermite soft-edge reduction for the extended Airy gap law -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The extended Hermite kernel with the spectral shift by the particle number. -/
@[expose] def shiftedExtendedHermiteKernel (N : ℕ) (s x t y : ℝ) : ℝ :=
  (∑ i : Fin N, exp ((((i.val : ℝ) - N)*(s-t))) *
    gaussianHermiteFunction i.val x * gaussianHermiteFunction i.val y) -
    if s < t then exp ((N:ℝ)*(t-s)) * symmetricMehlerKernel (t-s) x y else 0

private theorem measurable_shiftedExtendedHermiteKernel (N : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ shiftedExtendedHermiteKernel N p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold shiftedExtendedHermiteKernel
  apply Measurable.sub
  · exact Finset.measurable_sum _ fun i _ ↦ by fun_prop
  · apply Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd.fst)
    · apply Measurable.mul (by fun_prop)
      unfold symmetricMehlerKernel ornsteinUhlenbeckKernel
      apply Measurable.mul
      · exact continuous_sqrt.measurable.comp (by fun_prop)
      · let z (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0 × ℝ :=
          ((1-(exp (-(p.2.1-p.1.1)))^2).toNNReal, p.2.2-exp (-(p.2.1-p.1.1))*p.1.2)
        change Measurable ((fun p : ℝ≥0 × ℝ ↦ heatKernel p.1 p.2) ∘ z)
        apply measurable_heatKernel.comp
        apply Measurable.prodMk
        · exact continuous_real_toNNReal.measurable.comp (by fun_prop)
        · fun_prop
    · exact measurable_const

/-- The spatial scale about the upper edge for unit-variance Gaussian eigenvalues. -/
@[expose] def hermiteSoftEdgeSpatialMesh (N : ℕ) : ℝ := (N:ℝ)^(-(1/6) : ℝ)

/-- The OU time scale at the Hermite upper edge. -/
@[expose] def hermiteSoftEdgeTimeMesh (N : ℕ) : ℝ := (N:ℝ)^(-(1/3) : ℝ)

/-- The affine upper-edge coordinate with the standard Airy normalization. -/
@[expose] def hermiteSoftEdgePosition (N : ℕ) (u : ℝ) : ℝ :=
  2*√(N:ℝ) + hermiteSoftEdgeSpatialMesh N * u

/-- The Hermite kernel on the scaled time and space coordinates, with the spatial Jacobian. -/
@[expose] def hermiteSoftEdgeKernel {k : ℕ} (n : ℕ) (t : Fin k → ℝ)
    (p q : Fin k × ℝ) : ℝ :=
  hermiteSoftEdgeSpatialMesh (n+1) *
    shiftedExtendedHermiteKernel (n+1)
      (hermiteSoftEdgeTimeMesh (n+1) * t p.1) (hermiteSoftEdgePosition (n+1) p.2)
      (hermiteSoftEdgeTimeMesh (n+1) * t q.1) (hermiteSoftEdgePosition (n+1) q.2)

theorem measurable_hermiteSoftEdgeKernel {k : ℕ} (n : ℕ) (t : Fin k → ℝ) :
    Measurable (Function.uncurry (hermiteSoftEdgeKernel n t)) := by
  let F (p : Fin k × ℝ) : ℝ × ℝ :=
    (hermiteSoftEdgeTimeMesh (n+1)*t p.1, hermiteSoftEdgePosition (n+1) p.2)
  have mF : Measurable F :=
    ((measurable_of_countable t).comp measurable_fst |>.const_mul _).prodMk
      (measurable_snd.const_mul _ |>.const_add _)
  exact ((measurable_shiftedExtendedHermiteKernel (n+1)).comp
    ((mF.comp measurable_fst).prodMk (mF.comp measurable_snd))).const_mul _

/-- The consecutive OU correlations at the chosen upper-edge times. -/
@[expose] def hermiteSoftEdgeCorrelations {k : ℕ} (n : ℕ) (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (j : ℕ) : Ioo (0:ℝ) 1 :=
  if h : j+1 < k+1 then
    let v := hermiteSoftEdgeTimeMesh (n+1) * (t ⟨j+1,h⟩ - t ⟨j,lt_trans (Nat.lt_succ_self _) h⟩)
    ⟨exp (-v), exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by
      unfold hermiteSoftEdgeTimeMesh
      positivity) (sub_pos.mpr (ht (Nat.lt_succ_self j)))))⟩
  else ⟨1/2, by norm_num, by norm_num⟩

/-- The genuine finite Gaussian unitary OU maxima law at increasing soft-edge observation times. -/
@[expose] def hermiteSoftEdgeMaximaLaw {k : ℕ} (n : ℕ) (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) : Measure (Fin (k+1) → ℝ) :=
  noncollidingOUMaximaLaw n (hermiteSoftEdgeCorrelations n t ht) Fin.val (2*√((n+1:ℕ):ℝ))
    (hermiteSoftEdgeSpatialMesh (n+1))⁻¹

theorem isProbabilityMeasure_hermiteSoftEdgeMaximaLaw {k : ℕ} (n : ℕ) (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) : IsProbabilityMeasure (hermiteSoftEdgeMaximaLaw n t ht) := by
  unfold hermiteSoftEdgeMaximaLaw
  infer_instance

/-- The multitime Fredholm identity to be proved for the finite Hermite law. -/
@[expose] def HermiteMultitimeGapIdentity {k : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t) : Prop :=
  ∀ b, ∀ᶠ n in atTop, (hermiteSoftEdgeMaximaLaw n t ht).real (Iic b) =
    gramFredholmDet (extendedAiryGapRegion b) (hermiteSoftEdgeKernel n t)

/-- The two analytic estimates needed to take the Fredholm limit at the Hermite upper edge. -/
@[expose] def HermiteSoftEdgeConvergence {k : ℕ} (t : Fin k → ℝ) : Prop :=
  (∀ p q, Tendsto (fun n ↦ hermiteSoftEdgeKernel n t p q) atTop
      (𝓝 (extendedAiryKernel (t p.1) p.2 (t q.1) q.2))) ∧
  (∀ b, ∃ g : Fin k × ℝ → ℝ,
      Integrable g (extendedAiryGapRegion b) ∧ (∀ p, 0 ≤ g p) ∧
      (∀ᶠ n in atTop, ∀ p, b p.1 < p.2 → ∀ q, b q.1 < q.2 → ‖hermiteSoftEdgeKernel n t p q‖ ≤ g p))

/-- The finite Hermite identity and edge convergence imply the exact Airy
rectangle inequality for strictly increasing observation times. -/
theorem extendedAiryGapFunction_rectangle_nonneg_of_hermite {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (hF : HermiteMultitimeGapIdentity t ht) (hE : HermiteSoftEdgeConvergence t)
    (a b : Fin (k+1) → ℝ) (hab : a ≤ b) :
    0 ≤ gapRectangleIncrement (extendedAiryGapFunction t) a b := by
  let (n : ℕ) := isProbabilityMeasure_hermiteSoftEdgeMaximaLaw n t ht
  exact extendedAiryGapFunction_rectangle_nonneg_of_approximation t
    (fun n ↦ hermiteSoftEdgeKernel n t) (fun n ↦ hermiteSoftEdgeMaximaLaw n t ht)
    hF (Eventually.of_forall fun n ↦ measurable_hermiteSoftEdgeKernel n t) hE.2 hE.1 a b hab

/-- Permuting the times and both threshold vectors preserves the exact
alternating rectangle increment. -/
theorem gapRectangleIncrement_extendedAiry_reindex {k : ℕ} (t a b : Fin k → ℝ)
    (σ : Equiv.Perm (Fin k)) :
    gapRectangleIncrement (extendedAiryGapFunction (t ∘ σ)) (a ∘ σ) (b ∘ σ) =
      gapRectangleIncrement (extendedAiryGapFunction t) a b := by
  let E : (Fin k → Bool) ≃ (Fin k → Bool) :=
    ⟨fun e ↦ e ∘ σ, fun e ↦ e ∘ σ.symm,
      fun e ↦ by funext i; simp, fun e ↦ by funext i; simp⟩
  unfold gapRectangleIncrement
  rw [← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro e _
  change (∏ i, if e (σ i) then (-1:ℝ) else 1) *
    extendedAiryGapFunction (t ∘ σ) ((gapRectangleCorner a b e) ∘ σ) = _
  rw [Equiv.prod_comp σ (fun i ↦ if e i then (-1:ℝ) else 1)]
  let f := σ.toEmbedding
  have h := extendedAiryGapFunction_reindex t (gapRectangleCorner a b e) f
  have hRange : range f = univ := range_eq_univ.mpr σ.surjective
  rw [hRange, preimage_univ, Measure.restrict_univ] at h
  exact congrArg (_ * ·) h

/-- The Hermite reduction applies to every tuple of distinct Airy observation
times by sorting the tuple before constructing the finite OU laws. -/
theorem extendedAiryGapFunction_rectangle_nonneg_of_distinct_hermite {k : ℕ}
    (t : Fin (k+1) → ℝ) (ht : Function.Injective t)
    (hF : ∀ s : Fin (k+1) → ℝ, ∀ hs : StrictMono s, HermiteMultitimeGapIdentity s hs)
    (hE : ∀ s : Fin (k+1) → ℝ, StrictMono s → HermiteSoftEdgeConvergence s)
    (a b : Fin (k+1) → ℝ) (hab : a ≤ b) :
    0 ≤ gapRectangleIncrement (extendedAiryGapFunction t) a b := by
  let σ := Tuple.sort t
  have hs : StrictMono (t ∘ σ) := (Tuple.monotone_sort t).strictMono_of_injective
    (ht.comp σ.injective)
  rw [← gapRectangleIncrement_extendedAiry_reindex t a b σ]
  exact extendedAiryGapFunction_rectangle_nonneg_of_hermite _ hs (hF _ hs) (hE _ hs) _ _
    (fun i ↦ hab (σ i))

end HalfSpaceKPZ.Polymer
