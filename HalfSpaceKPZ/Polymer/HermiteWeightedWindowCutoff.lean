module

public import HalfSpaceKPZ.Polymer.HermiteWindowCutoff
public import HalfSpaceKPZ.Polymer.HermiteCompactCountFredholm
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity

/-! # Removal of the finite Hermite window for count generating functions -/

noncomputable section
public section

open Filter MeasureTheory Real Set Matrix
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The compact Hermite determinant with a measurable deletion weight
on the labelled observation space. -/
@[expose] def hermiteSymmetricWindowCountFredholm (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1)
    (d : Fin (k+1) × ℝ → ℝ) (m : ℕ) : ℝ :=
  let C := Icc (-(m:ℝ)) (m:ℝ)
  gramFredholmDet ((compactLabelledMeasure k C).withDensity
    (fun p : Fin (k+1) × C ↦ ENNReal.ofReal (d (p.1,p.2.val))))
    (compactLabelledKernel k C (ouMehlerPropagator r)
      (fun i : Fin n ↦ gaussianHermiteFunction i.val) (fun i : Fin n ↦ gaussianHermiteFunction i.val))

set_option maxHeartbeats 1000000 in
/-- A bounded deletion weight preserves the Hermite cutoff limit. The
unweighted kernel envelope still dominates the weighted observation
measure, while the assembled propagators use the original reference. -/
theorem tendsto_hermiteSymmetricWindowCountFredholm_unbounded (n k : ℕ)
    (r : ℕ → Ioo (0:ℝ) 1) (d : Fin (k+1) × ℝ → ℝ)
    (md : Measurable d) (hd : ∀ p, d p ≤ 1) :
    Tendsto (hermiteSymmetricWindowCountFredholm n k r d) atTop
      (𝓝 (gramFredholmDet ((hermiteObservationMeasure k).withDensity (fun p ↦ ENNReal.ofReal (d p)))
        (hermiteUnboundedWindowKernel n k r))) := by
  let X := Fin (k+1) × ℝ
  let μ := hermiteObservationMeasure k
  let C (m : ℕ) := Icc (-(m:ℝ)) (m:ℝ)
  let A (m : ℕ) : Set X := {p | p.2 ∈ C m}
  let ν := μ.withDensity (fun p ↦ ENNReal.ofReal (d p))
  let Q := ouMehlerPropagator r
  let ψ (i : Fin n) := gaussianHermiteFunction i.val
  let F (i : Fin n) := labelledMode (k := k) 0 (ψ i)
  let G (i : Fin n) := labelledMode (k := k) k (ψ i)
  let B := labelledStepKernel (k := k) Q
  have mA (m : ℕ) : MeasurableSet (A m) := measurableSet_Icc.preimage measurable_snd
  let _ : SigmaFinite ν := by unfold ν; infer_instance
  have hν : ν ≤ μ := by
    calc
      ν ≤ μ.withDensity 1 := withDensity_mono
        (Filter.Eventually.of_forall fun x ↦ by simpa using ENNReal.ofReal_le_ofReal (hd x))
      _ = μ := withDensity_one
  have hA (p : X) : ∀ᶠ m : ℕ in atTop, p ∈ A m := by
    obtain ⟨j,hj⟩ := exists_nat_ge |p.2|
    filter_upwards [eventually_ge_atTop j] with m hm
    exact abs_le.mp (hj.trans (Nat.cast_le.mpr hm))
  have cQ (j : ℕ) := continuous_symmetricMehlerKernel (-Real.log (r j))
  have cΨ (i : Fin n) := continuous_gaussianHermiteFunction i.val
  have mB := (continuous_labelledStepKernel (k := k) Q cQ).measurable
  have mF (i : Fin n) := (continuous_labelledMode (k := k) 0 (ψ i) (cΨ i)).measurable
  have mG (i : Fin n) := (continuous_labelledMode (k := k) k (ψ i) (cΨ i)).measurable
  obtain ⟨a,L,ha,hL,hPb,hψ⟩ := exists_hermite_labelled_product_envelope n k r
  let w (p : X) := exp (-a*p.2^2)
  have hw (p : X) : 0 ≤ w p := (exp_pos _).le
  have hw₁ (p : X) : w p ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
  have hI : Integrable w μ :=
    (integrable_exp_neg_mul_sq ha).comp_snd (Measure.count : Measure (Fin (k+1)))
  have hI₂ : Integrable (fun p ↦ w p*w p) μ := by
    refine hI.mono' (hI.aestronglyMeasurable.mul hI.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw p) (hw p))]
    exact mul_le_of_le_one_right (hw p) (hw₁ p)
  have hE (i : Fin n) (s : ℕ) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ p, ‖labelledMode (k := k) s (ψ i) p‖ ≤ D*w p := by
    obtain ⟨D,hD,hU⟩ := hψ i
    refine ⟨D,hD,fun p ↦ ?_⟩
    by_cases hs : p.1.val = s
    · rw [labelledMode,ite_eq_left hs]
      exact hU p.2
    · simp only [labelledMode,ite_eq_right hs,norm_zero]
      exact mul_nonneg hD (hw p)
  obtain ⟨hPairLim,hEst⟩ := compactExtendedKernel_cutoff_estimates μ A mA hA w hw hI₂
    B mB L hL hPb k F G mF mG (fun i ↦ hE i 0) (fun i ↦ hE i k)
  have hPres (m : ℕ) : MeasurePreserving (fun p : Fin (k+1) × C m ↦ (p.1,p.2.val))
      (compactLabelledMeasure k (C m)) (μ.restrict (A m)) :=
    measurePreserving_compactLabelledMeasure k measurableSet_Icc
  have hAm (m : ℕ) : (propagationPairing (μ.restrict (A m)) B k F G).det =
      (hermiteCompactPairing n k r (fun _ ↦ C m)).det := by
    let _ := compactLabelledMeasure_isFiniteMeasure k (C := C m) isCompact_Icc
    have hEq := propagationPairing_comp_of_measurePreserving B mB k (hPres m) F G mF mG
    have hCmp := propagationPairing_compactChainPairing (k := k) (C := C m) isCompact_Icc
      (fun _ ↦ C m) (fun _ ↦ Subset.rfl) Q cQ ψ ψ cΨ cΨ
    change propagationPairing (labelledTimeMeasure (k := k) (fun _ ↦ compactSpatialMeasure (C m) (C m)))
      (labelledStepKernel (fun j (x y : C m) ↦ Q j x.val y.val)) k
      (fun i ↦ labelledMode 0 (ψ i ∘ Subtype.val)) (fun i ↦ labelledMode k (ψ i ∘ Subtype.val)) =
        propagationPairing (μ.restrict (A m)) B k F G at hEq
    rw [← hEq, hCmp, Matrix.det_transpose]
    rfl
  have hZ := tendsto_nhds_unique
    ((show Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) from continuous_id.matrix_det).continuousAt.tendsto.comp hPairLim)
    ((tendsto_det_hermiteCompactPairing_symmetric_cut n k r).congr' (Eventually.of_forall fun m ↦ (hAm m).symm))
  have hNZ : (propagationPairing μ B k F G).det ≠ 0 := by
    rw [hZ]
    exact (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (r j.val).2.1 i.val).ne'
  obtain ⟨hK,E,hE₀,hEB⟩ := hEst hNZ
  have hFd := tendsto_gramFredholmDet_restrict_of_kernel_limit ν A mA hA
    (fun m ↦ compactExtendedKernel (μ.restrict (A m)) B k F G) (compactExtendedKernel μ B k F G)
    (fun _ ↦ measurable_compactExtendedKernel B mB k F G mF mG) (fun p ↦ E*w p)
    ((hI.const_mul E).mono_measure hν) (fun p ↦ mul_nonneg hE₀ (hw p))
    (hEB.mono fun m hm p q ↦ (hm p q).trans
      (mul_le_of_le_one_right (mul_nonneg hE₀ (hw p)) (hw₁ q))) hK
  refine hFd.congr' (Eventually.of_forall fun m ↦ ?_)
  let _ := compactLabelledMeasure_isFiniteMeasure k (C := C m) isCompact_Icc

  have hCut : MeasurePreserving (fun p : Fin (k+1) × C m ↦ (p.1,p.2.val))
      ((compactLabelledMeasure k (C m)).withDensity (fun p ↦ ENNReal.ofReal (d (p.1,p.2.val))))
      (ν.restrict (A m)) := by
    refine ⟨(hPres m).measurable,?_⟩
    rw [show ν.restrict (A m) = (μ.restrict (A m)).withDensity (fun p ↦ ENNReal.ofReal (d p)) by
      unfold ν
      exact restrict_withDensity (mA m) _]
    exact map_withDensity_of_comp (hPres m) (fun p ↦ ENNReal.ofReal (d p)) md.ennreal_ofReal
  have hKer := compactExtendedKernel_comp_of_measurePreserving B mB k (hPres m) F G mF mG
  have hMap := gramFredholmDet_eq_of_measurePreserving hCut
    (compactExtendedKernel (μ.restrict (A m)) B k F G) (measurable_compactExtendedKernel B mB k F G mF mG)
  rw [← hMap]
  unfold hermiteSymmetricWindowCountFredholm compactLabelledKernel
  congr 1
  funext p q
  exact (hKer p q).symm

/-- Compact Fredholm generators converge to the generating function of
the genuine finite OU paths as the windows exhaust the line. -/
theorem tendsto_hermiteSymmetricWindowCountFredholm_pathWeight (n k : ℕ)
    (r : ℕ → Ioo (0:ℝ) 1) (w : ℕ → ℝ → ℝ) (mw : ∀ j, Measurable (w j))
    (hw₀ : ∀ j x, 0 ≤ w j x) (hw₁ : ∀ j x, w j x ≤ 1) :
    Tendsto (hermiteSymmetricWindowCountFredholm n k r (fun p ↦ 1-w p.1.val p.2)) atTop
      (𝓝 (∫ ω : ℕ → Fin n → ℝ, ∏ j : Fin (k+1), ∏ i : Fin n, w j.val (ω j.val i)
        ∂noncollidingOUChain n r)) := by
  let Z := ∏ j : Fin k, ∏ i : Fin n, (r j.val : ℝ)^i.val
  have hZ : Z ≠ 0 := (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (r j.val).2.1 i.val).ne'
  let C (m : ℕ) := Icc (-(m:ℝ)) m
  let ψ (i : Fin n) := gaussianHermiteFunction i.val
  let Q := ouMehlerPropagator r
  let L := ∫ ω : ℕ → Fin n → ℝ, ∏ j : Fin (k+1), ∏ i : Fin n, w j.val (ω j.val i) ∂noncollidingOUChain n r
  let U (m : ℕ) := (finiteMeasureChainPairing (compactOUWeightedMeasure (C m) w) Q ψ k ψ).det
  let V (m : ℕ) := (hermiteCompactPairing n k r (fun _ ↦ C m)).det
  have hU : Tendsto U atTop (𝓝 (L*Z)) :=
    ((tendsto_hermiteCompactCountPairing_fullPath n k r w mw hw₀ hw₁).mul_const Z).congr fun m ↦
      div_mul_cancel₀ (U m) hZ
  have hV : Tendsto V atTop (𝓝 Z) := tendsto_det_hermiteCompactPairing_symmetric_cut n k r
  have h := hU.div hV hZ
  rw [mul_div_cancel_right₀ L hZ] at h
  refine h.congr' ?_
  filter_upwards [hV.eventually_ne hZ] with m hm
  have hCne : (C m).Nonempty := ⟨0,⟨neg_nonpos.mpr (Nat.cast_nonneg m),Nat.cast_nonneg m⟩⟩
  exact (gramFredholmDet_compactLabelledKernel_weighted k isCompact_Icc hCne w mw hw₀ hw₁ Q
    (fun j ↦ continuous_symmetricMehlerKernel (-Real.log (r j))) ψ ψ
    (fun _ ↦ continuous_gaussianHermiteFunction _) (fun _ ↦ continuous_gaussianHermiteFunction _) hm).symm

end HalfSpaceKPZ.Polymer
