module

public import HalfSpaceKPZ.Polymer.FredholmFiniteGram
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Fredholm bounds by orthogonal compression -/

public section

open Filter MeasureTheory Set Matrix Real
open scoped BigOperators InnerProductSpace RealInnerProductSpace Nat Topology

namespace HalfSpaceKPZ.Polymer

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private noncomputable def featureSubspace (d : ℕ → H) (n : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (d '' ((Finset.range n : Finset ℕ) : Set ℕ))

private instance featureSubspace_finiteDimensional (d : ℕ → H) (n : ℕ) :
    FiniteDimensional ℝ (featureSubspace d n) :=
  FiniteDimensional.span_of_finite ℝ ((Finset.range n).finite_toSet.image d)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem tendsto_featureSubspace_projection (d : ℕ → H) (hd : DenseRange d) (y : H) :
    Tendsto (fun n ↦ (featureSubspace d n).starProjection y) atTop (𝓝 y) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨j,hj⟩ := (Metric.denseRange_iff.mp hd) y ε hε
  refine ⟨j+1,fun n hn ↦ ?_⟩
  have hjn : d j ∈ featureSubspace d n :=
    Submodule.subset_span ⟨j,Finset.mem_range.mpr (by omega),rfl⟩
  rw [dist_comm ((featureSubspace d n).starProjection y),
    (featureSubspace d n).dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem hjn).trans_lt hj

/-- A square-integrable real Hilbert-space Gram feature of contraction norm
at most one has a nonnegative Fredholm determinant, bounded by the exponential
of minus its trace and ordered under restriction of the measure. -/
theorem gramFredholmDet_bounds_of_contraction {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≤ ν) (v : X → H) (mv : Measurable v)
    (hi : Integrable (fun x ↦ ‖v x‖^2) ν)
    (hc : ∀ z : H, (∫ x, ⟪v x,z⟫_ℝ^2 ∂ν) ≤ ‖z‖^2) :
    0 ≤ gramFredholmDet ν (fun x y ↦ ⟪v x,v y⟫_ℝ) ∧
      gramFredholmDet ν (fun x y ↦ ⟪v x,v y⟫_ℝ) ≤
        gramFredholmDet μ (fun x y ↦ ⟪v x,v y⟫_ℝ) ∧
      gramFredholmDet ν (fun x y ↦ ⟪v x,v y⟫_ℝ) ≤
        exp (-(∫ x, ‖v x‖^2 ∂ν)) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq H
  let V := featureSubspace d
  let u (n : ℕ) (x : X) : H := (V n).starProjection (v x)
  have mu (n : ℕ) : Measurable (u n) := (V n).starProjection.continuous.measurable.comp mv
  have hu (x : X) : Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)) :=
    tendsto_featureSubspace_projection d hd (v x)
  have hnu (n : ℕ) (x : X) : ‖u n x‖^2 ≤ ‖v x‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((V n).norm_starProjection_apply_le _) _
  let K (w : X → H) (x y : X) : ℝ := ⟪w x,w y⟫_ℝ
  have hmu : ∀ n, Measurable (fun q : X × X ↦ ⟪u n q.1,u n q.2⟫_ℝ) :=
    fun n ↦ ((mu n).comp measurable_fst).inner ((mu n).comp measurable_snd)
  have hlimν : Tendsto (fun n ↦ gramFredholmDet ν (K (u n))) atTop (𝓝 (gramFredholmDet ν (K v))) :=
    tendsto_gramFredholmDet_of_gram_kernels ν (Eventually.of_forall hmu)
      (fun x y ↦ (hu x).inner (hu y)) hi (Eventually.of_forall hnu)
  have hlimμ : Tendsto (fun n ↦ gramFredholmDet μ (K (u n))) atTop (𝓝 (gramFredholmDet μ (K v))) :=
    tendsto_gramFredholmDet_of_gram_kernels μ (Eventually.of_forall hmu)
      (fun x y ↦ (hu x).inner (hu y)) (hi.mono_measure hμν)
      (Eventually.of_forall hnu)
  have hlimtrace : Tendsto (fun n ↦ ∫ x, ‖u n x‖^2 ∂ν) atTop (𝓝 (∫ x, ‖v x‖^2 ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖v x‖^2)
    · exact Eventually.of_forall fun n ↦ ((mu n).norm.pow_const _).aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hnu n x
    · exact hi
    · exact ae_of_all _ fun x ↦ (hu x).norm.pow _
  have hfinite (n : ℕ) :
      0 ≤ gramFredholmDet ν (K (u n)) ∧
        gramFredholmDet ν (K (u n)) ≤ gramFredholmDet μ (K (u n)) ∧
        gramFredholmDet ν (K (u n)) ≤ exp (-(∫ x, ‖u n x‖^2 ∂ν)) := by
    let b := stdOrthonormalBasis ℝ (V n)
    let f (i : Fin (Module.finrank ℝ (V n))) (x : X) : ℝ := ⟪(b i : H),v x⟫_ℝ
    have hf' (i) (x) : f i x = ⟪b i,(V n).orthogonalProjectionOnto (v x)⟫_ℝ :=
      ((V n).inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (v x)).symm
    have hK : finiteFeatureKernel f = K (u n) := by
      funext x y
      simp only [finiteFeatureKernel,hf']
      change _ = ⟪(V n).orthogonalProjectionOnto (v x),(V n).orthogonalProjectionOnto (v y)⟫_ℝ
      simpa only [real_inner_comm (b _) ((V n).orthogonalProjectionOnto (v x))] using
        b.sum_inner_mul_inner ((V n).orthogonalProjectionOnto (v x))
          ((V n).orthogonalProjectionOnto (v y))
    have hnorm (x : X) : (∑ i, (f i x)^2) = ‖u n x‖^2 := by
      have h := congrFun (congrFun hK x) x
      rw [← real_inner_self_eq_norm_sq]
      simpa only [K,finiteFeatureKernel,pow_two] using h
    have mf (i) : Measurable (f i) := measurable_const.inner mv
    have hf (i j) : Integrable (fun x ↦ f i x * f j x) ν := by
      refine hi.mono' ((mf i).mul (mf j)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      have ha (k) : |f k x| ≤ ‖v x‖ := by
        have h := abs_real_inner_le_norm (b k : H) (v x)
        have hb : ‖(b k : H)‖ = 1 := b.orthonormal.norm_eq_one k
        simpa only [f,hb,one_mul] using h
      rw [Real.norm_eq_abs, abs_mul, pow_two]
      exact mul_le_mul (ha i) (ha j) (abs_nonneg _) (norm_nonneg _)
    have hco (c : Fin (Module.finrank ℝ (V n)) → ℝ) :
        (∫ x, (∑ i, c i * f i x)^2 ∂ν) ≤ ∑ i, (c i)^2 := by
      let z : H := ∑ i, c i • (b i : H)
      have hz (x : X) : ⟪v x,z⟫_ℝ = ∑ i, c i * f i x := by
        simp only [z,inner_sum,real_inner_smul_right,f]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
      have horth : Orthonormal ℝ (fun i ↦ (b i : H)) := by
        exact orthonormal_iff_ite.mpr (orthonormal_iff_ite.mp b.orthonormal)
      have hnormz : ‖z‖^2 = ∑ i, (c i)^2 := by
        rw [← real_inner_self_eq_norm_sq]
        simpa [z,pow_two] using horth.inner_sum c c Finset.univ
      simpa only [hz,hnormz] using hc z
    simpa only [hK,hnorm] using gramFredholmDet_finiteFeatureKernel_bounds hμν f mf hf hco
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hlimν (Eventually.of_forall fun n ↦ (hfinite n).1),
    le_of_tendsto_of_tendsto hlimν hlimμ (Eventually.of_forall fun n ↦ (hfinite n).2.1),
    le_of_tendsto_of_tendsto hlimν (Real.continuous_exp.continuousAt.tendsto.comp hlimtrace.neg)
      (Eventually.of_forall fun n ↦ (hfinite n).2.2)⟩

end HalfSpaceKPZ.Polymer
