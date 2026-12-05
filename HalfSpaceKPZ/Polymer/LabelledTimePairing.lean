module

public import HalfSpaceKPZ.Polymer.LabelledTimeMeasure

/-! # Endpoint propagation on successive labelled times -/

noncomputable section

public section

open Filter MeasureTheory Set Matrix
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The successive backward spatial integrations starting at observation (j). -/
@[expose] def labelledBackward {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X)
    (K : ℕ → X → X → ℝ) (u : X → ℝ) : ℕ → ℕ → X → ℝ
  | 0, _ => u
  | m+1, j => fun x ↦ ∫ y, K j x y * labelledBackward μ K u m (j+1) y ∂μ (j+1)

section Compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {k : ℕ}
  (μ : ℕ → Measure X) [∀ j, IsFiniteMeasure (μ j)]
  (K : ℕ → X → X → ℝ) (cK : ∀ j, Continuous (Function.uncurry (K j)))

private theorem exists_nonneg_bound {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (f : Y → ℝ) (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖f p‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun p ↦ (hC p (mem_univ _)).trans (le_max_left _ _)⟩

include cK in
private theorem backwardMode_labelled (u : X → ℝ) (cu : Continuous u) (m : ℕ)
    (j : Fin (k+1)) (x : X) :
    backwardMode (labelledTimeMeasure (k := k) μ) (labelledStepKernel K) (labelledMode k u) m (j,x) =
      if j.val+m = k then labelledBackward μ K u m j.val x else 0 := by
  let M := labelledTimeMeasure (k := k) μ
  let B := labelledStepKernel (k := k) K
  let g := labelledMode (k := k) k u
  have cB := continuous_labelledStepKernel (k := k) K cK
  have cg := continuous_labelledMode (k := k) k u cu
  obtain ⟨C,hC₀,hC⟩ := exists_nonneg_bound (Function.uncurry B) cB
  obtain ⟨D,_hD₀,hD⟩ := exists_nonneg_bound g cg
  induction m generalizing j x with
  | zero => rfl
  | succ m ih =>
    let f (p : Fin (k+1) × X) := B (j,x) p * backwardMode M B g m p
    have mf : Measurable f :=
      (cB.measurable.comp (measurable_const.prodMk measurable_id)).mul
        (measurable_backwardMode M B g cB.measurable cg.measurable m)
    have hbound (p : Fin (k+1) × X) : ‖f p‖ ≤ C*(D*(C*M.real univ)^m) := by
      change ‖B (j,x) p * backwardMode M B g m p‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hC ((j,x),p))
        (norm_backwardMode_le M B g C D hC₀ (fun x y ↦ hC (x,y)) hD m p)
        (norm_nonneg _) hC₀
    change (∫ p, f p ∂M) = _
    rw [integral_labelledTimeMeasure μ f mf _ hbound]
    by_cases hj : j.val < k
    · let s : Fin (k+1) := ⟨j.val+1, by omega⟩
      rw [Finset.sum_eq_single s]
      · have he : (j.val+(m+1) = k) ↔ (s.val+m = k) := by dsimp [s]; omega
        simp only [f,B,M,g,labelledStepKernel,show s.val = j.val+1 from rfl,ite_true]
        simp_rw [ih s]
        by_cases h : s.val+m = k
        · simp only [h,he.mpr h,ite_true]
          rfl
        · have hN : j.val+(m+1) ≠ k := fun hn ↦ h (he.mp hn)
          simp [h,hN]
      · intro a _ ha
        have h : a.val ≠ j.val+1 := fun he ↦ ha (Fin.ext he)
        simp [f,B,labelledStepKernel,h]
      · simp
    · have hNo (a : Fin (k+1)) : a.val ≠ j.val+1 := by have := a.isLt; omega
      have hLen : j.val+(m+1) ≠ k := by omega
      simp [f,B,labelledStepKernel,hNo,hLen]

include cK in
/-- Only the backward path that ends at the terminal label survives. -/
theorem propagatedTerminal_labelled {ι : Type*} (G : ι → X → ℝ)
    (cG : ∀ i, Continuous (G i)) (i : ι) (j : Fin (k+1)) (x : X) :
    propagatedTerminal (labelledTimeMeasure (k := k) μ) (labelledStepKernel K) k
      (fun i ↦ labelledMode k (G i)) i (j,x) = labelledBackward μ K (G i) (k-j.val) j.val x := by
  let M := labelledTimeMeasure (k := k) μ
  let B := labelledStepKernel (k := k) K
  let g := labelledMode (k := k) k (G i)
  have cB := continuous_labelledStepKernel (k := k) K cK
  have cg := continuous_labelledMode (k := k) k (G i) (cG i)
  obtain ⟨C,hC₀,hC⟩ := exists_nonneg_bound (Function.uncurry B) cB
  obtain ⟨D,_hD₀,hD⟩ := exists_nonneg_bound g cg
  rw [propagatedTerminal_eq_sum_backwardMode M B g cB.measurable cg.measurable C D
    hC₀ (fun p q ↦ hC (p,q)) hD (fun i ↦ labelledMode k (G i)) i rfl]
  simp only [M,B,g,backwardMode_labelled μ K cK (G i) (cG i)]
  by_cases hj : j.val = k
  · simp [labelledMode,hj,labelledBackward]
  · let l := k-j.val-1
    have hl : l ∈ Finset.range k := by
      have := j.isLt
      rw [Finset.mem_range]
      dsimp [l]
      omega
    have he : j.val+(l+1) = k := by have := j.isLt; dsimp [l]; omega
    have hlen : l+1 = k-j.val := by have := j.isLt; dsimp [l]; omega
    rw [Finset.sum_eq_single l]
    · rw [ite_eq_left he,hlen]
      simp [labelledMode,hj]
    · intro m _ hm
      have h : j.val+(m+1) ≠ k := by omega
      simp [h]
    · exact fun h ↦ (h hl).elim

include cK in
/-- The small endpoint matrix is precisely the scalar backward-chain pairing. -/
theorem propagationPairing_labelled {ι : Type*} (F G : ι → X → ℝ)
    (cF : ∀ i, Continuous (F i)) (cG : ∀ i, Continuous (G i)) :
    propagationPairing (labelledTimeMeasure (k := k) μ) (labelledStepKernel K) k
      (fun i ↦ labelledMode 0 (F i)) (fun i ↦ labelledMode k (G i)) =
      Matrix.of (fun i j ↦ ∫ x, F i x * labelledBackward μ K (G j) k 0 x ∂μ 0) := by
  ext i j
  let M := labelledTimeMeasure (k := k) μ
  let B := labelledStepKernel (k := k) K
  let F₀ (i : ι) := labelledMode (k := k) 0 (F i)
  let G₀ (j : ι) := labelledMode (k := k) k (G j)
  let f (p : Fin (k+1) × X) := F₀ i p * propagatedTerminal M B k G₀ j p
  have cB := continuous_labelledStepKernel (k := k) K cK
  have cF₀ := continuous_labelledMode (k := k) 0 (F i) (cF i)
  have cG₀ := continuous_labelledMode (k := k) k (G j) (cG j)
  have mf : Measurable f :=
    cF₀.measurable.mul (measurable_propagatedTerminal B cB.measurable k G₀ j cG₀.measurable)
  obtain ⟨C,hC₀,hC⟩ := exists_nonneg_bound (Function.uncurry B) cB
  obtain ⟨D,_hD₀,hD⟩ := exists_nonneg_bound (G₀ j) cG₀
  obtain ⟨E,hE₀,hE⟩ := exists_nonneg_bound (F₀ i) cF₀
  have hbound (p : Fin (k+1) × X) :
      ‖f p‖ ≤ E*(D+∑ m ∈ Finset.range k, D*(C*M.real univ)^(m+1)) := by
    change ‖F₀ i p * propagatedTerminal M B k G₀ j p‖ ≤ _
    rw [norm_mul,propagatedTerminal_eq_sum_backwardMode M B (G₀ j)
      cB.measurable cG₀.measurable C D hC₀ (fun p q ↦ hC (p,q)) hD G₀ j rfl]
    refine mul_le_mul (hE p) ((norm_add_le _ _).trans (add_le_add (hD p)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))))
      (norm_nonneg _) hE₀
    exact norm_backwardMode_le M B (G₀ j) C D hC₀ (fun p q ↦ hC (p,q)) hD (m+1) p
  change (∫ p, f p ∂M) = _
  rw [integral_labelledTimeMeasure μ f mf _ hbound, Finset.sum_eq_single (0 : Fin (k+1))]
  · simp only [f,F₀,labelledMode,Fin.val_zero,ite_true]
    simp only [M,B,G₀,propagatedTerminal_labelled μ K cK G cG,Fin.val_zero,Nat.sub_zero]
    rfl
  · intro j _ hj
    simp [f,F₀,labelledMode,hj]
  · simp

end Compact

end HalfSpaceKPZ.Polymer
