module

public import HalfSpaceKPZ.Polymer.HermiteUpperRayPGF
public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeGapIdentity
public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeOccupiedLimit

/-! # Convergence of the one-time Hermite trace under edge scaling -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem measurePreserving_scaledUpperRay {δ v : ℝ} (hδ : 0 < δ) (b : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ v+δ*x)
      (ENNReal.ofReal δ • volume.restrict (Ioi b)) (volume.restrict (Ioi (v+δ*b))) := by
  let φ (x : ℝ) := v+δ*x
  have mφ : Measurable φ := by unfold φ; fun_prop
  have hAll : (volume : Measure ℝ).map φ = ENNReal.ofReal δ⁻¹ • volume := by
    change (volume : Measure ℝ).map ((v + ·) ∘ (δ * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_left hδ.ne',
      abs_of_pos (inv_pos.mpr hδ),Measure.map_smul _ (by fun_prop),map_add_left_eq_self]
  have hTop : φ ⁻¹' Ioi (v+δ*b) = Ioi b := by
    ext x
    change v+δ*b < v+δ*x ↔ b<x
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left (lt_of_add_lt_add_left h) hδ.le,
      fun h ↦ by linarith only [mul_lt_mul_of_pos_left h hδ]⟩
  refine ⟨mφ,?_⟩
  rw [← Measure.restrict_smul,← hTop,← Measure.restrict_map mφ measurableSet_Ioi,
    Measure.map_smul _ mφ.aemeasurable,hAll,smul_smul,← ENNReal.ofReal_mul hδ.le,
    mul_inv_cancel₀ hδ.ne',ENNReal.ofReal_one,one_smul]

/-- The restricted covariance trace is the integral of the edge-scaled
diagonal, including the exact spatial Jacobian. -/
theorem hermiteUpperRayCovariance_trace_eq_edgeDiagonal (n : ℕ) (s b : ℝ) :
    (hermiteUpperRayCovariance (n+1) (hermiteSoftEdgePosition (n+1) b)).trace =
      ∫ x in Ioi b, hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ s) (0,x) (0,x) := by
  let δ := hermiteSoftEdgeSpatialMesh (n+1)
  let v := 2*Real.sqrt ((n+1:ℕ):ℝ)
  let φ (x : ℝ) := v+δ*x
  let H (x : ℝ) := ∑ i : Fin (n+1), (gaussianHermiteFunction i.val x)^2
  have hδ : 0 < δ := by unfold δ hermiteSoftEdgeSpatialMesh; positivity
  have hPres := measurePreserving_scaledUpperRay (v := v) hδ b
  have hH : Measurable H :=
    Finset.measurable_sum _ fun i _ ↦ (continuous_gaussianHermiteFunction i.val).measurable.pow_const 2
  rw [hermiteUpperRayCovariance_trace]
  change (∫ x in Ioi (φ b), H x) = _
  rw [← hPres.map_eq,integral_map hPres.measurable.aemeasurable hH.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal hδ.le,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change δ*H (φ x) = _
    simp only [hermiteSoftEdgeKernel,shiftedExtendedHermiteKernel,sub_self,mul_zero,Real.exp_zero,
      one_mul,lt_self_iff_false,ite_false,sub_zero,δ,H,φ,v,hermiteSoftEdgePosition,pow_two]

private theorem measurePreserving_oneTimeUpperRay (b : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ ((0:Fin 1),x)) (volume.restrict (Ioi b))
      (extendedAiryGapRegion (fun _ : Fin 1 ↦ b)) := by
  refine ⟨measurable_const.prodMk measurable_id,?_⟩
  unfold extendedAiryGapRegion
  have hS : {p : Fin 1 × ℝ | b < p.2} = {(0:Fin 1)} ×ˢ Ioi b := by
    ext p
    simp only [mem_ofPred_eq,mem_prod,mem_singleton_iff,Set.mem_Ioi,Subsingleton.elim p.1 0,true_and]
  rw [hS,← Measure.prod_restrict,Measure.restrict_singleton,Measure.count_singleton,one_smul,
    Measure.dirac_prod]

/-- At each real cutoff the edge-scaled Hermite count trace converges to
the actual Airy intensity trace above that cutoff. -/
theorem tendsto_hermiteUpperRayCovariance_trace (s b : ℝ) :
    Tendsto (fun n : ℕ ↦ (hermiteUpperRayCovariance (n+1) (hermiteSoftEdgePosition (n+1) b)).trace)
      atTop (𝓝 (∫ x in Ioi b, airyKernel x x)) := by
  let T (_ : Fin 1) := s
  let q (x : ℝ) := ((0:Fin 1),x)
  let μ := (volume : Measure ℝ).restrict (Ioi b)
  let H (n : ℕ) (x : ℝ) := hermiteSoftEdgeKernel n T (q x) (q x)
  have hPres := measurePreserving_oneTimeUpperRay b
  have mq : Measurable q := measurable_const.prodMk measurable_id
  have mH (n : ℕ) : Measurable (H n) := by
    change Measurable (Function.uncurry (hermiteSoftEdgeKernel n T) ∘ (fun x ↦ (q x,q x)))
    exact (measurable_hermiteSoftEdgeKernel n T).comp (mq.prodMk mq)
  have hE := (hermiteOccupiedSoftEdgeConvergence T).to_extended
  obtain ⟨g,ig,_,hg⟩ := hE.2 (fun _ ↦ b)
  have hi : Integrable (g ∘ q) μ := hPres.integrable_comp_of_integrable ig
  have hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ, ‖H n x‖ ≤ (g ∘ q) x := by
    filter_upwards [hg] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hn (q x) hx (q x) hx
  have hPt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ H n x) atTop (𝓝 (airyKernel x x)) :=
    ae_of_all _ fun x ↦ by
      simpa only [H,q,extendedAiryKernel_eq_airyKernel] using hE.1 (q x) (q x)
  have ht := tendsto_integral_filter_of_dominated_convergence (g ∘ q)
    (Eventually.of_forall fun n ↦ (mH n).aestronglyMeasurable) hB hi hPt
  rw [show (fun n : ℕ ↦ (hermiteUpperRayCovariance (n+1) (hermiteSoftEdgePosition (n+1) b)).trace) =
    (fun n ↦ ∫ x, H n x ∂μ) from funext (fun n ↦ hermiteUpperRayCovariance_trace_eq_edgeDiagonal n s b)]
  exact ht

end HalfSpaceKPZ.Polymer
