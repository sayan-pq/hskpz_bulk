module

public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgePositivity

/-! # Positive acceptance for a block above a single continuous wall -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- Strictly ordered endpoint vectors, each lying above the lower wall,
give positive probability to the ordered Brownian bridge block above that wall. -/
theorem brownianBridgeFamilyReferenceKernel_band_pos_above {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n 1 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1)
    (h₀ : ∀ i j, p.2.2.1 j 0 < p.1 i) (h₁ : ∀ i j, p.2.2.1 j T < p.2.1 i) :
    0 < brownianBridgeFamilyReferenceKernel σ hT p (brownianBridgeBandEvent T p.2.2.1 p.2.2.2) := by
  let lower := p.2.2.1 0
  have hK : IsCompact (Iic T) := by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
  obtain ⟨M,hM⟩ := (((hK.image lower.continuous).union (Set.finite_range p.1).isCompact).union
    (Set.finite_range p.2.1).isCompact).bddAbove
  let upper : C(ℝ≥0,ℝ) := ContinuousMap.const _ (M+1)
  have hWall (t : ℝ≥0) (ht : t ≤ T) : lower t < upper t :=
    (hM (Or.inl (Or.inl ⟨t,ht,rfl⟩))).trans_lt (lt_add_one M)
  have hX (i : Fin n) : lower 0 < p.1 i ∧ p.1 i < upper 0 :=
    ⟨h₀ i 0,(hM (Or.inl (Or.inr ⟨i,rfl⟩))).trans_lt (lt_add_one M)⟩
  have hY (i : Fin n) : lower T < p.2.1 i ∧ p.2.1 i < upper T :=
    ⟨h₁ i 0,(hM (Or.inr ⟨i,rfl⟩)).trans_lt (lt_add_one M)⟩
  obtain ⟨g,hg₀,hg₁,hg⟩ := exists_brownianAvoidingBridge_template_between hT lower upper p.1 p.2.1
    hWall hx hy hX hY
  refine brownianBridgeFamilyReferenceKernel_band_pos_of_template hσ hT p g hg₀ hg₁ ?_
  refine ⟨hg.1,fun i j t ht ↦ ?_,fun _ j ↦ Fin.elim0 j⟩
  rw [Subsingleton.elim j 0]
  exact hg.2.1 i 0 t ht

end HalfSpaceKPZ
