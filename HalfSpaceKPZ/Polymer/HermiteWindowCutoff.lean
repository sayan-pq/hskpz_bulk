module

public import HalfSpaceKPZ.Polymer.HermiteSymmetricWindowGap
public import HalfSpaceKPZ.Polymer.HermiteGaussianEnvelope
public import HalfSpaceKPZ.Polymer.CompactWindowTransport
public import HalfSpaceKPZ.Polymer.CutoffFredholm

/-! # Removal of the symmetric Hermite window on the real line -/

noncomputable section

public section

open Filter MeasureTheory Real Set Matrix
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The unbounded measure of all labelled spatial observations. -/
@[expose] def hermiteObservationMeasure (k : ℕ) : Measure (Fin (k+1) × ℝ) :=
  (Measure.count : Measure (Fin (k+1))).prod volume

instance (k : ℕ) : SigmaFinite (hermiteObservationMeasure k) := by
  unfold hermiteObservationMeasure
  infer_instance

/-- On the real line, the extended kernel built from the unbounded endpoint pairing. -/
@[expose] def hermiteUnboundedWindowKernel (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1) :
    (Fin (k+1) × ℝ) → (Fin (k+1) × ℝ) → ℝ :=
  compactExtendedKernel (hermiteObservationMeasure k) (labelledStepKernel (ouMehlerPropagator r)) k
    (fun i : Fin n ↦ labelledMode 0 (gaussianHermiteFunction i.val))
    (fun i : Fin n ↦ labelledMode k (gaussianHermiteFunction i.val))

private theorem gaussian_exponent_antitone {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    exp (-b*x^2) ≤ exp (-a*x^2) := exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x)])

theorem exists_hermite_labelled_product_envelope (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      (∀ p q : Fin (k+1) × ℝ, ‖labelledStepKernel (ouMehlerPropagator r) p q‖ ≤
        C*exp (-c*p.2^2)*exp (-c*q.2^2)) ∧
      (∀ i : Fin n, ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖gaussianHermiteFunction i.val x‖ ≤ D*exp (-c*x^2)) := by
  have h (j : Fin (k+1)) := symmetricMehlerKernel_gaussian_bound
    (h := -Real.log (r j.val)) (neg_pos.mpr (Real.log_neg (r j.val).2.1 (r j.val).2.2))
  choose Q d hQ hd hP using h
  let a := Finset.univ.inf' Finset.univ_nonempty d
  have ha : 0 < a :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ ↦ hd j)
  let c := min (1/8:ℝ) a
  let C := ∑ j, Q j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ hQ j
  refine ⟨c,C,lt_min (by norm_num) ha,hC,?_,?_⟩
  · intro p q
    by_cases hpq : q.1.val = p.1.val+1
    · have hc : c ≤ d p.1 := (min_le_right _ _).trans (Finset.inf'_le d (Finset.mem_univ _))
      have hCj : Q p.1 ≤ C := Finset.single_le_sum (fun j _ ↦ hQ j) (Finset.mem_univ _)
      rw [labelledStepKernel, ite_eq_left hpq]
      change ‖symmetricMehlerKernel (-Real.log (r p.1.val)) p.2 q.2‖ ≤ _
      exact (hP p.1 p.2 q.2).trans
        (mul_le_mul (mul_le_mul hCj (gaussian_exponent_antitone hc p.2) (exp_pos _).le hC)
          (gaussian_exponent_antitone hc q.2) (exp_pos _).le (mul_nonneg hC (exp_pos _).le))
    · simp only [labelledStepKernel,ite_eq_right hpq,norm_zero]
      positivity
  · intro i
    obtain ⟨D,hD,hF⟩ := gaussianHermiteFunction_gaussian_bound i.val
    refine ⟨D,hD,fun x ↦ (hF x).trans (mul_le_mul_of_nonneg_left ?_ hD)⟩
    rw [show -x^2/8 = -(1/8:ℝ)*x^2 by ring]
    exact gaussian_exponent_antitone (min_le_left _ _) x

set_option maxHeartbeats 1000000 in
/-- At each fixed particle count the compact Fredholm determinants converge
to the Fredholm determinant of the assembled unbounded Hermite kernel. -/
theorem tendsto_hermiteSymmetricWindowGap_unbounded_assembled (n k : ℕ)
    (r : ℕ → Ioo (0:ℝ) 1) (B₀ : ℕ → ℝ) :
    Tendsto (hermiteSymmetricWindowGap n k r B₀) atTop
      (𝓝 (gramFredholmDet ((hermiteObservationMeasure k).restrict {p | B₀ p.1.val < p.2})
        (hermiteUnboundedWindowKernel n k r))) := by
  let X := Fin (k+1) × ℝ
  let μ := hermiteObservationMeasure k
  let C (m : ℕ) := Icc (-(m:ℝ)) (m:ℝ)
  let A (m : ℕ) : Set X := {p | p.2 ∈ C m}
  let T : Set X := {p | B₀ p.1.val < p.2}
  let Q := ouMehlerPropagator r
  let ψ (i : Fin n) := gaussianHermiteFunction i.val
  let F (i : Fin n) := labelledMode (k := k) 0 (ψ i)
  let G (i : Fin n) := labelledMode (k := k) k (ψ i)
  let B := labelledStepKernel (k := k) Q
  have mA (m : ℕ) : MeasurableSet (A m) := measurableSet_Icc.preimage measurable_snd
  have mT : MeasurableSet T :=
    measurableSet_lt ((measurable_of_countable (B₀ ∘ Fin.val)).comp measurable_fst) measurable_snd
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
  have hFd := tendsto_gramFredholmDet_restrict_of_kernel_limit (μ.restrict T) A mA hA
    (fun m ↦ compactExtendedKernel (μ.restrict (A m)) B k F G) (compactExtendedKernel μ B k F G)
    (fun _ ↦ measurable_compactExtendedKernel B mB k F G mF mG) (fun p ↦ E*w p)
    ((hI.const_mul E).restrict) (fun p ↦ mul_nonneg hE₀ (hw p))
    (hEB.mono fun m hm p q ↦ (hm p q).trans
      (mul_le_of_le_one_right (mul_nonneg hE₀ (hw p)) (hw₁ q))) hK
  refine hFd.congr' (Eventually.of_forall fun m ↦ ?_)
  let _ := compactLabelledMeasure_isFiniteMeasure k (C := C m) isCompact_Icc
  have hCut : MeasurePreserving (fun p : Fin (k+1) × C m ↦ (p.1,p.2.val))
      ((compactLabelledMeasure k (C m)).restrict (labelledSpatialGap (fun j ↦ Iic (B₀ j))))
      ((μ.restrict T).restrict (A m)) := by
    rw [show labelledSpatialGap (k := k) (C := C m) (fun j ↦ Iic (B₀ j)) =
        (fun p : Fin (k+1) × C m ↦ (p.1,p.2.val)) ⁻¹' T by
      ext p
      change (¬ p.2.val ≤ B₀ p.1.val) ↔ B₀ p.1.val < p.2.val
      exact not_le]
    exact measurePreserving_compactLabelledMeasure_restrict k (C := C m) measurableSet_Icc mT
  have hKer := compactExtendedKernel_comp_of_measurePreserving B mB k (hPres m) F G mF mG
  have hMap := gramFredholmDet_eq_of_measurePreserving hCut
    (compactExtendedKernel (μ.restrict (A m)) B k F G) (measurable_compactExtendedKernel B mB k F G mF mG)
  rw [← hMap]
  unfold hermiteSymmetricWindowGap compactLabelledKernel
  congr 1
  funext p q
  exact (hKer p q).symm

end HalfSpaceKPZ.Polymer
