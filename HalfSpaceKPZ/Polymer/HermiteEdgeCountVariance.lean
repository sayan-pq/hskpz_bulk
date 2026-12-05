module

public import HalfSpaceKPZ.Polymer.HermiteEdgeCountTrace
public import HalfSpaceKPZ.Polymer.HermiteTupleProbability
public import HalfSpaceKPZ.Polymer.AiryKernelProjection

/-! # Count trace defect under one-time Hermite scaling -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_finiteFeatureKernel_sq_eq_covariance_trace {ι X : Type*}
    [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : ι → X → ℝ) (hf : ∀ i j, Integrable (fun x ↦ f i x * f j x) μ) :
    (∫ p : X × X, finiteFeatureKernel f p.1 p.2 ^ 2 ∂μ.prod μ) =
      (finiteFeatureCovariance μ f * finiteFeatureCovariance μ f).trace := by
  let A := finiteFeatureCovariance μ f
  let F (i j : ι) (x : X) := f i x * f j x
  let G (i j : ι) (p : X × X) := F i j p.1 * F j i p.2
  have hG (i j : ι) : Integrable (G i j) (μ.prod μ) := (hf i j).mul_prod (hf j i)
  have he (p : X × X) : finiteFeatureKernel f p.1 p.2 ^ 2 = ∑ i, ∑ j, G i j p := by
    simp only [finiteFeatureKernel, pow_two, sum_mul, mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold G F
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hG i j))]
  change _ = (A*A).trace
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ hG i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_prod_mul (F i j) (F j i)

/-- The trace of the squared finite covariance is the integral of the
square of the corresponding one-time edge-scaled kernel. -/
theorem hermiteUpperRayCovariance_trace_mul_self_eq_edge (n : ℕ) (s b : ℝ) :
    let A := hermiteUpperRayCovariance (n+1) (hermiteSoftEdgePosition (n+1) b)
    (A*A).trace =
      ∫ p : ℝ × ℝ, (hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ s) (0,p.1) (0,p.2))^2
        ∂(volume.restrict (Ioi b)).prod (volume.restrict (Ioi b)) := by
  intro A
  let δ := hermiteSoftEdgeSpatialMesh (n+1)
  let v := 2*sqrt ((n+1:ℕ):ℝ)
  let φ := hermiteSoftEdgePosition (n+1)
  let μ := (volume : Measure ℝ).restrict (Ioi b)
  let ν := (volume : Measure ℝ).restrict (Ioi (φ b))
  let f (i : Fin (n+1)) := gaussianHermiteFunction i.val
  let P (p : ℝ × ℝ) := finiteFeatureKernel f p.1 p.2 ^ 2
  have hδ : 0 < δ := by unfold δ hermiteSoftEdgeSpatialMesh; positivity
  have hPres : MeasurePreserving φ (ENNReal.ofReal δ • μ) ν :=
    measurePreserving_scaledUpperRay (v := v) hδ b
  have hEm : MeasurableEmbedding φ :=
    (Homeomorph.addLeft v).isClosedEmbedding.measurableEmbedding.comp
      (Homeomorph.mulLeft₀ δ hδ.ne').isClosedEmbedding.measurableEmbedding
  let _ : SigmaFinite (ENNReal.ofReal δ • μ) := SMul.sigmaFinite δ.toNNReal
  have h := (hPres.prod hPres).integral_comp (hEm.prodMap hEm) P
  have hA : (A*A).trace = ∫ p, P p ∂ν.prod ν := by
    unfold A hermiteUpperRayCovariance
    exact (integral_finiteFeatureKernel_sq_eq_covariance_trace ν f
      (fun i j ↦ (integrable_gaussianHermiteFunction_mul i.val j.val).restrict)).symm
  change (A*A).trace = _
  rw [hA, ← h, Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hδ.le, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p ↦ by
    change δ^2 * (finiteFeatureKernel f (φ p.1) (φ p.2))^2 = _
    simp only [hermiteSoftEdgeKernel, shiftedExtendedHermiteKernel, sub_self, mul_zero, exp_zero,
      one_mul, lt_self_iff_false, ite_false, sub_zero, mul_pow, δ, φ, f, finiteFeatureKernel]

private theorem hermiteSoftEdgeKernel_sameTime_sq_le_diag_mul (n : ℕ) (s x y : ℝ) :
    let T (_ : Fin 1) := s
    (hermiteSoftEdgeKernel n T (0,x) (0,y))^2 ≤
      hermiteSoftEdgeKernel n T (0,x) (0,x) * hermiteSoftEdgeKernel n T (0,y) (0,y) := by
  intro T
  let f (i : Fin (n+1)) (x : ℝ) := sqrt (hermiteSoftEdgeSpatialMesh (n+1)) *
    gaussianHermiteFunction i.val (hermiteSoftEdgePosition (n+1) x)
  have he (u v : ℝ) : hermiteSoftEdgeKernel n T (0,u) (0,v) = finiteFeatureKernel f u v :=
    congrFun (congrFun (hermiteSoftEdgeKernel_sameTime_eq_finiteFeature n T 0) u) v
  simp_rw [he, finiteFeatureKernel, ← pow_two]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun i ↦ f i x) (fun i ↦ f i y)

private theorem hermiteSoftEdgeKernel_sameTime_diag_nonneg (n : ℕ) (s x : ℝ) :
    0 ≤ hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ s) (0,x) (0,x) := by
  rw [show hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ s) (0,x) (0,x) =
      finiteFeatureKernel (fun i : Fin (n+1) ↦ fun x ↦
        sqrt (hermiteSoftEdgeSpatialMesh (n+1)) *
        gaussianHermiteFunction i.val (hermiteSoftEdgePosition (n+1) x)) x x from
    congrFun (congrFun (hermiteSoftEdgeKernel_sameTime_eq_finiteFeature n (fun _ : Fin 1 ↦ s) 0) x) x]
  unfold finiteFeatureKernel
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The trace defect of the finite upper-ray Hermite covariance converges
to the energy of the Airy kernel across the cutoff. -/
theorem tendsto_hermiteUpperRayCovariance_trace_defect (s b : ℝ) :
    Tendsto (fun n : ℕ ↦
      let A := hermiteUpperRayCovariance (n+1) (hermiteSoftEdgePosition (n+1) b)
      A.trace - (A*A).trace) atTop
      (𝓝 (∫ x in Ioi b, ∫ y in Iic b, airyKernel x y^2)) := by
  let T (_ : Fin 1) := s
  let q (x : ℝ) := ((0:Fin 1),x)
  let μ := (volume : Measure ℝ).restrict (Ioi b)
  let H (n : ℕ) (p : ℝ × ℝ) := hermiteSoftEdgeKernel n T (q p.1) (q p.2) ^ 2
  let H₀ (p : ℝ × ℝ) := airyKernel p.1 p.2 ^ 2
  let A (n : ℕ) := hermiteUpperRayCovariance (n+1) (hermiteSoftEdgePosition (n+1) b)
  have hPres := measurePreserving_oneTimeUpperRay b
  have mq : Measurable q := measurable_const.prodMk measurable_id
  have mH (n : ℕ) : Measurable (H n) := ((measurable_hermiteSoftEdgeKernel n T).comp
    ((mq.comp measurable_fst).prodMk (mq.comp measurable_snd))).pow_const 2
  have hE := (hermiteOccupiedSoftEdgeConvergence T).to_extended
  obtain ⟨g,ig,hg₀,hg⟩ := hE.2 (fun _ ↦ b)
  have hi : Integrable (g ∘ q) μ := hPres.integrable_comp_of_integrable ig
  have hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ p ∂μ.prod μ, ‖H n p‖ ≤ (g ∘ q) p.1 * (g ∘ q) p.2 := by
    filter_upwards [hg] with n hn
    have hS : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ioi b ∧ p.2 ∈ Ioi b := by
      apply (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Ioi).inter
        (measurable_snd measurableSet_Ioi))).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact ⟨hx,hy⟩
    filter_upwards [hS] with p hp
    have hD (x : ℝ) (hx : x ∈ Ioi b) :
        hermiteSoftEdgeKernel n T (q x) (q x) ≤ (g ∘ q) x := by
      exact (Real.le_norm_self _).trans (hn (q x) hx (q x) hx)
    rw [show ‖H n p‖ = H n p from Real.norm_of_nonneg (sq_nonneg _)]
    exact (hermiteSoftEdgeKernel_sameTime_sq_le_diag_mul n s p.1 p.2).trans
      (mul_le_mul (hD p.1 hp.1) (hD p.2 hp.2)
        (hermiteSoftEdgeKernel_sameTime_diag_nonneg n s p.2) (hg₀ _))
  have hPt : ∀ᵐ p ∂μ.prod μ, Tendsto (fun n ↦ H n p) atTop (𝓝 (H₀ p)) :=
    ae_of_all _ fun p ↦ by
      simpa only [H,H₀,q,extendedAiryKernel_eq_airyKernel] using (hE.1 (q p.1) (q p.2)).pow 2
  have hSq := tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ ↦ (g ∘ q) p.1 * (g ∘ q) p.2)
    (Eventually.of_forall fun n ↦ (mH n).aestronglyMeasurable) hB (hi.mul_prod hi) hPt
  have hSq' : Tendsto (fun n ↦ (A n * A n).trace) atTop
      (𝓝 (∫ x in Ioi b, ∫ y in Ioi b, airyKernel x y^2)) := by
    have hI : Integrable H₀ (μ.prod μ) :=
      (integrable_airyKernel_sq_upperRay_prod b).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [← integral_prod H₀ hI]
    exact hSq.congr fun n ↦ (hermiteUpperRayCovariance_trace_mul_self_eq_edge n s b).symm
  rw [← airyKernel_upperRay_trace_sub_sq_eq]
  exact (tendsto_hermiteUpperRayCovariance_trace s b).sub hSq'

/-- The stationary finite Hermite count generating function with a
variance-sensitive exponential bound. -/
theorem noncollidingOUStationaryLaw_upperRay_pgf_le_variance (n : ℕ) (b : ℝ)
    {θ : ℝ} (hθ : |θ| ≤ 2) :
    let A := hermiteUpperRayCovariance n b
    (∫ x : Fin n → ℝ, (exp θ)^(configurationAboveCount x b) ∂noncollidingOUStationaryLaw n) ≤
      exp (θ*A.trace+2*θ^2*(A.trace-(A*A).trace)) := by
  intro A
  let f (i : Fin n) := gaussianHermiteFunction i.val
  let μ := (volume : Measure ℝ).restrict (Ioi b)
  have hI (i j : Fin n) : Integrable (fun x ↦ f i x*f j x) := integrable_gaussianHermiteFunction_mul _ _
  have hSub := finiteFeatureCovariance_posSemidef_sub (μ := μ) (ν := volume) Measure.restrict_le_self f hI
  rw [show finiteFeatureCovariance volume f = 1 from finiteFeatureCovariance_hermite_volume n] at hSub
  have hA := finiteFeatureCovariance_posSemidef_sub
    (μ := (0 : Measure ℝ)) (ν := μ) (Measure.zero_le _) f (fun i j ↦ (hI i j).restrict)
  have hZ : finiteFeatureCovariance (0 : Measure ℝ) f = 0 := by ext i j; simp [finiteFeatureCovariance]
  rw [hZ, sub_zero] at hA
  rw [noncollidingOUStationaryLaw_upperRay_pgf]
  unfold A hermiteUpperRayCovariance
  exact det_one_add_exp_smul_le_variance_trace hA hSub hθ

end HalfSpaceKPZ.Polymer
