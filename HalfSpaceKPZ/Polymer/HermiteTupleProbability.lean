module

public import HalfSpaceKPZ.Polymer.FredholmProjectionMarginal
public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeCountIdentity
public import HalfSpaceKPZ.Polymer.HermiteEnsembleGap
public import HalfSpaceKPZ.Polymer.NoncollidingOUPathMarkov

/-! # Finite Hermite tuple probabilities at the soft edge -/

noncomputable section
public section

open MeasureTheory Matrix Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem stationaryLaw_eq_normalized_kernelDetMeasure (n : ℕ) :
    noncollidingOUStationaryLaw n =
      (↑n.factorial : ℝ≥0∞)⁻¹ • kernelDetMeasure volume
        (finiteFeatureKernel fun i : Fin n ↦ gaussianHermiteFunction i.val) n := by
  let f (i : Fin n) := gaussianHermiteFunction i.val
  let K := finiteFeatureKernel f
  let D (x : Fin n → ℝ) := ENNReal.ofReal (Matrix.of fun i j ↦ K (x i) (x j)).det
  have mD : Measurable D :=
    (measurable_finiteFeatureKernelDet f (fun i ↦ (continuous_gaussianHermiteFunction i.val).measurable) n).ennreal_ofReal
  change _ = (↑n.factorial : ℝ≥0∞)⁻¹ • (Measure.pi fun _ ↦ volume).withDensity D
  rw [← withDensity_smul _ mD]
  unfold noncollidingOUStationaryLaw
  congr 1
  funext x
  rw [noncollidingOUStationaryWeight_div_integral_eq_hermiteDet_sq]
  have hDet : (Matrix.of fun i j ↦ K (x i) (x j)).det = hermiteDet x^2 := by
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ f i (x j)
    have e : (Matrix.of fun i j ↦ K (x i) (x j)) = Bᵀ * B := by
      ext i j
      simp [K, B, finiteFeatureKernel, Matrix.mul_apply, Function.swap]
    rw [e, Matrix.det_mul, Matrix.det_transpose, pow_two]
    rfl
  dsimp only [D]
  rw [Pi.smul_apply, smul_eq_mul, hDet, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- The one-time scaled Hermite kernel is a Gram kernel of the
edge-scaled Hermite modes. -/
theorem hermiteSoftEdgeKernel_sameTime_eq_finiteFeature {k : ℕ} (n : ℕ)
    (t : Fin k → ℝ) (j : Fin k) :
    (fun x y ↦ hermiteSoftEdgeKernel n t (j,x) (j,y)) =
      finiteFeatureKernel (fun i : Fin (n+1) ↦ fun x ↦
        √(hermiteSoftEdgeSpatialMesh (n+1)) *
          gaussianHermiteFunction i.val (hermiteSoftEdgePosition (n+1) x)) := by
  funext x y
  simp only [hermiteSoftEdgeKernel, shiftedExtendedHermiteKernel, sub_self, mul_zero,
    Real.exp_zero, one_mul, lt_self_iff_false, ite_false, sub_zero, finiteFeatureKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : 0 ≤ hermiteSoftEdgeSpatialMesh (n+1) := by unfold hermiteSoftEdgeSpatialMesh; positivity
  have hs := Real.mul_self_sqrt h
  linear_combination -(gaussianHermiteFunction i.val (hermiteSoftEdgePosition (n+1) x) *
    gaussianHermiteFunction i.val (hermiteSoftEdgePosition (n+1) y)) * hs

private theorem map_volume_hermiteSoftEdgeCoordinate (N : ℕ) (hN : 0 < N) :
    (volume : Measure ℝ).map (hermiteSoftEdgeCoordinate N) =
      ENNReal.ofReal (hermiteSoftEdgeSpatialMesh N) • volume := by
  let δ := hermiteSoftEdgeSpatialMesh N
  let v := 2*√(N : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have eq : hermiteSoftEdgeCoordinate N = (δ⁻¹ * ·) ∘ (-v + ·) := by
    funext x
    change δ⁻¹ * (x-v) = δ⁻¹ * (-v+x)
    ring
  rw [eq, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_left_eq_self,
    Real.map_volume_mul_left (inv_ne_zero hδ.ne'), inv_inv, abs_of_pos hδ]

private theorem integral_tupleDet_scaled (n m : ℕ) (s : ℝ) (S : Set (Fin m → ℝ))
    (mS : MeasurableSet S) :
    let T (x : Fin m → ℝ) := hermiteSoftEdgeCoordinate (n+1) ∘ x
    let K := finiteFeatureKernel fun i : Fin (n+1) ↦ gaussianHermiteFunction i.val
    kernelDetMeasure volume K m (T ⁻¹' S) =
      kernelDetMeasure volume (fun x y ↦ hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ s) (0,x) (0,y)) m S := by
  intro T K
  let δ := hermiteSoftEdgeSpatialMesh (n+1)
  let φ := hermiteSoftEdgePosition (n+1)
  let f (i : Fin (n+1)) := gaussianHermiteFunction i.val
  let ν := Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ))
  have hδ : 0 < δ := by unfold δ hermiteSoftEdgeSpatialMesh; positivity
  have hφ (x : ℝ) : φ (hermiteSoftEdgeCoordinate (n+1) x) = x := by
    change 2*√((n+1:ℕ):ℝ) + δ*(δ⁻¹*(x-2*√((n+1:ℕ):ℝ))) = x
    rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    ring
  have mT₀ : Measurable (hermiteSoftEdgeCoordinate (n+1)) := by
    unfold hermiteSoftEdgeCoordinate
    fun_prop
  have mT : Measurable T := Measurable.of_eval fun i ↦ mT₀.comp (measurable_pi_apply i)
  have hMap : ν.map T = (ENNReal.ofReal δ)^m • ν := by
    have hSigma : SigmaFinite ((volume : Measure ℝ).map (hermiteSoftEdgeCoordinate (n+1))) := by
      rw [map_volume_hermiteSoftEdgeCoordinate _ (Nat.succ_pos _)]
      exact SMul.sigmaFinite δ.toNNReal
    rw [show ν.map T = Measure.pi (fun _ : Fin m ↦
      volume.map (hermiteSoftEdgeCoordinate (n+1))) from
        Measure.pi_map_pi (hμ := fun _ ↦ hSigma) (fun _ ↦ mT₀.aemeasurable)]
    simp_rw [map_volume_hermiteSoftEdgeCoordinate _ (Nat.succ_pos _)]
    refine @Measure.pi_eq (Fin m) (fun _ ↦ ℝ) _ _
      (fun _ ↦ ENNReal.ofReal δ • volume) (fun _ ↦ SMul.sigmaFinite δ.toNNReal) _
      (fun A _ ↦ ?_)
    rw [smul_apply, Measure.pi_pi, smul_eq_mul]
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let D (x : Fin m → ℝ) := ENNReal.ofReal (Matrix.of fun i j ↦ K (φ (x i)) (φ (x j))).det
  have mφ : Measurable φ := by unfold φ hermiteSoftEdgePosition; fun_prop
  have mD : Measurable D := by
    have mf (i : Fin (n+1)) : Measurable (f i) := (continuous_gaussianHermiteFunction i.val).measurable
    let A (x : Fin m → ℝ) (i : Fin m) := φ (x i)
    have mA : Measurable A := Measurable.of_eval fun i ↦ mφ.comp (measurable_pi_apply i)
    exact ((measurable_finiteFeatureKernelDet f mf m).comp mA).ennreal_ofReal
  have hD (x : Fin m → ℝ) : ENNReal.ofReal (Matrix.of fun i j ↦ K (x i) (x j)).det = D (T x) := by
    simp [D, T, Function.comp_def, hφ]
  unfold kernelDetMeasure
  rw [withDensity_apply _ (mT mS), withDensity_apply _ mS]
  rw [show (fun x : Fin m → ℝ ↦ ENNReal.ofReal (Matrix.of fun i j ↦ K (x i) (x j)).det) =
    fun x ↦ D (T x) from funext hD]
  change (∫⁻ x in T ⁻¹' S, D (T x) ∂ν) = _
  rw [← lintegral_indicator (mT mS)]
  have he : (T ⁻¹' S).indicator (D ∘ T) = (S.indicator D) ∘ T := by
    funext x
    by_cases hx : T x ∈ S <;> simp [hx]
  rw [show (fun x ↦ D (T x)) = D ∘ T from rfl, he]
  simp only [Function.comp_def]
  rw [
    ← lintegral_map ((mD.indicator mS)) mT, hMap, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator mS, ← lintegral_const_mul _ (mD.indicator mS)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    have hM : (Matrix.of fun i j ↦ hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ s) (0,x i) (0,x j)) =
        δ • (Matrix.of fun i j ↦ K (φ (x i)) (φ (x j))) := by
      ext i j
      simp [hermiteSoftEdgeKernel, shiftedExtendedHermiteKernel, δ, K, φ, finiteFeatureKernel]
    rw [hM, Matrix.det_smul, Fintype.card_fin, ENNReal.ofReal_mul (pow_nonneg hδ.le _),
      ENNReal.ofReal_pow hδ.le]
  · simp [hx]

/-- A tuple of distinct particles in a one-time Hermite soft-edge
configuration is bounded by its correlation determinant integral. -/
theorem noncollidingOUChain_edge_exists_embedding_le {k : ℕ} (n m : ℕ)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) (j : Fin (k+1))
    {S : Set (Fin m → ℝ)} (mS : MeasurableSet S) :
    noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
      {ω | ∃ e : Fin m ↪ Fin (n+1), hermiteSoftEdgeConfiguration n ω j ∘ e ∈ S} ≤
      kernelDetMeasure volume (fun x y ↦
        hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ t j) (0,x) (0,y)) m S := by
  let F (x : Fin m → ℝ) := hermiteSoftEdgeCoordinate (n+1) ∘ x
  have mF : Measurable F := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun x : Fin m → ℝ ↦ hermiteSoftEdgeCoordinate (n+1) (x i))
    unfold hermiteSoftEdgeCoordinate
    fun_prop
  let E := {x : Fin (n+1) → ℝ | ∃ e : Fin m ↪ Fin (n+1), x ∘ e ∈ F ⁻¹' S}
  have mE : MeasurableSet E := by
    rw [show E = ⋃ e : Fin m ↪ Fin (n+1), (fun x ↦ x ∘ e) ⁻¹' (F ⁻¹' S) by
      ext x; simp [E]]
    exact MeasurableSet.iUnion fun e ↦ (Measurable.of_eval fun i ↦ measurable_pi_apply (e i)) (mF mS)
  let ev (ω : ℕ → Fin (n+1) → ℝ) := ω j.val
  change (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)) (ev ⁻¹' E) ≤ _
  rw [← Measure.map_apply (measurable_pi_apply j.val) mE, noncollidingOUChain_map_eval,
    stationaryLaw_eq_normalized_kernelDetMeasure, ← integral_tupleDet_scaled n m (t j) S mS]
  exact normalized_kernelDetMeasure_exists_embedding_le volume
    (fun i : Fin (n+1) ↦ gaussianHermiteFunction i.val)
    (fun i ↦ (continuous_gaussianHermiteFunction i.val).measurable)
    (fun i l ↦ integrable_gaussianHermiteFunction_mul i.val l.val)
    (finiteFeatureCovariance_hermite_volume (n+1)) (mF mS)

end HalfSpaceKPZ.Polymer
