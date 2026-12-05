module

public import HalfSpaceKPZ.Polymer.HermiteUnboundedKernel
public import HalfSpaceKPZ.Polymer.FredholmGauge
public import HalfSpaceKPZ.Polymer.HermiteAiryMehlerLimit

/-! # Finite Hermite Fredholm gap identity in soft-edge coordinates -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

theorem measurePreserving_hermiteGap_affine {k : ℕ} (b : Fin (k+1) → ℝ)
    (s δ : ℝ) (hδ : 0 < δ) :
    MeasurePreserving (fun p : Fin (k+1) × ℝ ↦ (p.1,s+δ*p.2))
      (ENNReal.ofReal δ • extendedAiryGapRegion b)
      ((hermiteObservationMeasure k).restrict {p | s+δ*b p.1 < p.2}) := by
  let ψ (x : ℝ) := s+δ*x
  let φ := Prod.map (id : Fin (k+1) → Fin (k+1)) ψ
  let T : Set (Fin (k+1) × ℝ) := {p | s+δ*b p.1 < p.2}
  have mψ : Measurable ψ := by unfold ψ; fun_prop
  have mφ : Measurable φ := measurable_id.prodMap mψ
  have mT : MeasurableSet T :=
    measurableSet_lt ((measurable_of_countable (ψ ∘ b)).comp measurable_fst) measurable_snd
  refine ⟨mφ,?_⟩
  have he : {p : Fin (k+1) × ℝ | b p.1 < p.2} = φ ⁻¹' T := by
    ext p
    change b p.1 < p.2 ↔ s+δ*b p.1 < s+δ*p.2
    exact ⟨fun h ↦ by linarith only [mul_lt_mul_of_pos_left h hδ],
      fun h ↦ lt_of_mul_lt_mul_left (lt_of_add_lt_add_left h) hδ.le⟩
  have hψ : (volume : Measure ℝ).map ψ = ENNReal.ofReal δ⁻¹ • volume := by
    change (volume : Measure ℝ).map ((s + ·) ∘ (δ * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hδ.ne',
      abs_of_pos (inv_pos.mpr hδ), Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
  have hFull : (ENNReal.ofReal δ • hermiteObservationMeasure k).map φ = hermiteObservationMeasure k := by
    rw [Measure.map_smul _ mφ.aemeasurable]
    unfold hermiteObservationMeasure φ
    rw [← Measure.map_prod_map _ _ measurable_id mψ, Measure.map_id, hψ,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul hδ.le, mul_inv_cancel₀ hδ.ne',
      ENNReal.ofReal_one, one_smul]
  change (ENNReal.ofReal δ • (hermiteObservationMeasure k).restrict
      {p | b p.1 < p.2}).map φ = (hermiteObservationMeasure k).restrict T
  rw [← Measure.restrict_smul, he, ← Measure.restrict_map mφ mT, hFull]

theorem shiftedExtendedHermiteKernel_gauge {k : ℕ} (N : ℕ) (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (p q : Fin (k+1) × ℝ) :
    shiftedExtendedHermiteKernel N (t p.1) p.2 (t q.1) q.2 =
      exp (-(N:ℝ)*t p.1) * unshiftedExtendedHermiteKernel N t p q * (exp (-(N:ℝ)*t q.1))⁻¹ := by
  rw [← exp_neg]
  unfold shiftedExtendedHermiteKernel unshiftedExtendedHermiteKernel
  let A := exp (-(N:ℝ)*t p.1)
  let B := exp (-(-(N:ℝ)*t q.1))
  let O := ∑ i : Fin N, exp ((i.val:ℝ)*(t p.1-t q.1)) *
    gaussianHermiteFunction i.val p.2 * gaussianHermiteFunction i.val q.2
  let M := if p.1 < q.1 then symmetricMehlerKernel (t q.1-t p.1) p.2 q.2 else 0
  change _ = A*(O-M)*B
  rw [show A*(O-M)*B = A*O*B-A*M*B by ring]
  dsimp only [A,B,O,M]
  congr 1
  · rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (((i.val:ℝ)-N)*(t p.1-t q.1)) =
      -(N:ℝ)*t p.1 + (i.val:ℝ)*(t p.1-t q.1) + -(-(N:ℝ)*t q.1) by ring]
    simp only [exp_add]
    ring
  · by_cases hpq : p.1 < q.1
    · simp only [ite_eq_left hpq,ite_eq_left (ht hpq)]
      rw [show (N:ℝ)*(t q.1-t p.1) = -(N:ℝ)*t p.1 + -(-(N:ℝ)*t q.1) by ring, exp_add]
      ring
    · have hn : ¬ t p.1 < t q.1 := fun h ↦ hpq (ht.lt_iff_lt.mp h)
      simp only [ite_eq_right hpq,ite_eq_right hn,mul_zero,zero_mul]

/-- The symmetric-window limit is the exact scaled extended Hermite
Fredholm determinant for every fixed particle count. -/
theorem tendsto_hermiteSymmetricWindowGap_softEdge {k : ℕ} (n : ℕ)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) (b : Fin (k+1) → ℝ) :
    Tendsto (hermiteSymmetricWindowGap (n+1) k (hermiteSoftEdgeCorrelations n t ht)
      (fun j ↦ if hj : j < k+1 then hermiteSoftEdgePosition (n+1) (b ⟨j,hj⟩) else 0)) atTop
      (𝓝 (gramFredholmDet (extendedAiryGapRegion b) (hermiteSoftEdgeKernel n t))) := by
  let N := n+1
  let μ := hermiteObservationMeasure k
  let r := hermiteSoftEdgeCorrelations n t ht
  let τ (j : Fin (k+1)) := hermiteSoftEdgeTimeMesh N*t j
  let s := 2*√(N:ℝ)
  let δ := hermiteSoftEdgeSpatialMesh N
  let B₀ (j : ℕ) := if hj : j < k+1 then hermiteSoftEdgePosition N (b ⟨j,hj⟩) else 0
  let φ (p : Fin (k+1) × ℝ) := (p.1,s+δ*p.2)
  let U := unshiftedExtendedHermiteKernel N τ
  have hδ : 0 < δ := by unfold δ hermiteSoftEdgeSpatialMesh N; positivity
  have hτ : StrictMono τ := by
    intro i j h
    exact mul_lt_mul_of_pos_left (ht h) (by unfold hermiteSoftEdgeTimeMesh N; positivity)
  have hStep (p q : Fin (k+1)) (h : q.val = p.val+1) : -Real.log (r p.val) = τ q-τ p := by
    have hq : p.val+1 < k+1 := h ▸ q.isLt
    have he : (⟨p.val+1,hq⟩ : Fin (k+1)) = q := (Fin.ext h).symm
    simp only [r,hermiteSoftEdgeCorrelations,dite_eq_left hq,Real.log_exp,neg_neg,he]
    change hermiteSoftEdgeTimeMesh N * (t q-t p) = _
    simp only [τ,mul_sub]
  have hU := hermiteUnboundedWindowKernel_eq_unshifted τ hτ r hStep N
  have hPhys := tendsto_hermiteSymmetricWindowGap_unbounded_assembled N k r B₀
  rw [hU] at hPhys
  have hBe (j : Fin (k+1)) : B₀ j.val = s+δ*b j := by
    simp only [B₀,dite_eq_left j.isLt,hermiteSoftEdgePosition]
    rfl
  have he : {p : Fin (k+1) × ℝ | B₀ p.1.val < p.2} = {p | s+δ*b p.1 < p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq,hBe]
  rw [he] at hPhys
  have hPres := measurePreserving_hermiteGap_affine b s δ hδ
  have mU : Measurable (Function.uncurry U) := by
    change Measurable (Function.uncurry (unshiftedExtendedHermiteKernel N τ))
    rw [← hU]
    unfold hermiteUnboundedWindowKernel
    exact measurable_compactExtendedKernel _
      ((continuous_labelledStepKernel (k := k) (ouMehlerPropagator r)
        (fun j ↦ continuous_symmetricMehlerKernel _)).measurable) k _ _
      (fun i ↦ (continuous_labelledMode 0 _ (continuous_gaussianHermiteFunction i.val)).measurable)
      (fun i ↦ (continuous_labelledMode k _ (continuous_gaussianHermiteFunction i.val)).measurable)
  have hMap := gramFredholmDet_eq_of_measurePreserving hPres U mU
  let _ : SigmaFinite (extendedAiryGapRegion b) := by
    unfold extendedAiryGapRegion
    infer_instance
  rw [gramFredholmDet_smul_measure _ hδ] at hMap
  let w (p : Fin (k+1) × ℝ) := exp (-(N:ℝ)*τ p.1)
  have hGauge : hermiteSoftEdgeKernel n t =
      (fun p q ↦ w p * (δ*U (φ p) (φ q)) * (w q)⁻¹) := by
    funext p q
    change δ*shiftedExtendedHermiteKernel N (τ (φ p).1) (φ p).2 (τ (φ q).1) (φ q).2 = _
    rw [shiftedExtendedHermiteKernel_gauge N τ hτ (φ p) (φ q)]
    change δ*(w p*U (φ p) (φ q)*(w q)⁻¹) = _
    ring
  rw [hGauge, gramFredholmDet_conjugate _ _ w (fun p ↦ (exp_pos _).ne'), hMap]
  exact hPhys

/-- The exact fixed-rank cutoff limit holds at every rank. -/
theorem hermiteSymmetricWindowGapFredholmLimit_proved {k : ℕ}
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) : HermiteSymmetricWindowGapFredholmLimit t ht :=
  fun b ↦ Eventually.of_forall fun n ↦ tendsto_hermiteSymmetricWindowGap_softEdge n t ht b

/-- The genuine maxima probability equals the finite-rank multitime
Hermite Fredholm determinant for every rank and threshold. -/
theorem hermiteSoftEdgeMaximaLaw_gap_eq {k : ℕ} (n : ℕ) (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (b : Fin (k+1) → ℝ) :
    (hermiteSoftEdgeMaximaLaw n t ht).real (Iic b) =
      gramFredholmDet (extendedAiryGapRegion b) (hermiteSoftEdgeKernel n t) :=
  tendsto_nhds_unique (tendsto_hermiteSymmetricWindowGap_maxima n t ht b)
    (tendsto_hermiteSymmetricWindowGap_softEdge n t ht b)

/-- The genuine scaled OU maxima law has the exact finite-rank multitime
Hermite Fredholm determinant. -/
theorem hermiteMultitimeGapIdentity_proved {k : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t) :
    HermiteMultitimeGapIdentity t ht :=
  hermiteMultitimeGapIdentity_of_symmetricWindowGapFredholmLimit t ht
    (hermiteSymmetricWindowGapFredholmLimit_proved t ht)

/-- The occupied Hermite soft-edge estimates suffice for Airy rectangle
positivity at all distinct observation times. -/
theorem extendedAiryGapFunction_rectangle_nonneg_of_occupiedSoftEdge {k : ℕ}
    (t : Fin (k+1) → ℝ) (ht : Function.Injective t)
    (hE : ∀ s : Fin (k+1) → ℝ, StrictMono s → HermiteOccupiedSoftEdgeConvergence s)
    (a b : Fin (k+1) → ℝ) (hab : a ≤ b) :
    0 ≤ gapRectangleIncrement (extendedAiryGapFunction t) a b :=
  extendedAiryGapFunction_rectangle_nonneg_of_occupiedHermite t ht
    (fun s hs ↦ hermiteMultitimeGapIdentity_proved s hs) hE a b hab

end HalfSpaceKPZ.Polymer
