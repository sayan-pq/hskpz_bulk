import SixVertexJams.OrderedCouplingGlue
import SixVertexJams.RowBridgePathMeasure

/-!
# Ordered couplings for the interpolated lattice bridges
-/

namespace SixVertexJams.RowBridge

open Brownian Probe MeasureTheory

noncomputable section

private theorem rescaledColumnPath_cell {n : ℕ} (hn : 0 < n) (a v R : ℝ)
    (cols : Fin (n + 1) → ℤ) (t : UnitTime) (i : Fin n)
    (hl : (i.val : ℝ) ≤ (n : ℝ) * (t : ℝ)) (hr : (n : ℝ) * (t : ℝ) ≤ (i.val : ℝ) + 1) :
    let θ := (n : ℝ) * (t : ℝ) - i.val
    rescaledColumnPath a v R cols t =
      (1 - θ) * rescaledColumnPath a v R cols (bridgeGrid n i.castSucc) +
        θ * rescaledColumnPath a v R cols (bridgeGrid n i.succ) := by
  let z (i : Fin n) := (cols i.succ : ℝ) - (cols i.castSucc : ℝ) - v
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hGrid (j : Fin (n + 1)) :
      walkInterpolation z (bridgeGrid n j) = realPrefix z j.val := by
    have hMul : (n : ℝ) * (bridgeGrid n j : ℝ) = j.val := mul_div_cancel₀ _ hN
    rw [← rawWalkInterpolation_eq_walkInterpolation, hMul, rawWalkInterpolation_nat]
  simp only [rescaledColumnPath, ContinuousMap.add_apply, ContinuousMap.const_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  change _ + R⁻¹ * walkInterpolation z t =
    (1 - ((n : ℝ) * t.val - i.val)) * (_ + R⁻¹ * walkInterpolation z (bridgeGrid n i.castSucc)) +
      ((n : ℝ) * t.val - i.val) * (_ + R⁻¹ * walkInterpolation z (bridgeGrid n i.succ))
  rw [walkInterpolation_apply_cell_convex z t i hl hr, hGrid, hGrid]
  simp only [Fin.val_succ, Fin.coe_castSucc]
  ring

theorem rescaledArray_mono {m n B : ℕ} (hn : 0 < n) (o : ℤ) (a v : ℝ) {R : ℝ} (hR : 0 < R)
    {x y : Array m n B} (h : x ≤ y) (j : Fin (m + 1)) (t : UnitTime) :
    rescaledArray o a v R x j t ≤ rescaledArray o a v R y j t := by
  obtain ⟨i, hi, hi'⟩ := exists_walkInterpolation_cell hn t
  let θ : ℝ := (n : ℝ) * t.val - i.val
  have hθ : 0 ≤ θ := sub_nonneg.mpr hi
  have hθ' : 0 ≤ 1 - θ := by dsimp [θ]; linarith only [hi']
  have hGrid (k : Fin (n + 1)) :
      rescaledArray o a v R x j (bridgeGrid n k) ≤ rescaledArray o a v R y j (bridgeGrid n k) := by
    rw [rescaledArray_grid hn, rescaledArray_grid hn]
    refine div_le_div_of_nonneg_right (sub_le_sub_right (sub_le_sub_right ?_ _) _) hR.le
    have hxy : (x (j, k)).val ≤ (y (j, k)).val := h (j, k)
    unfold column
    exact_mod_cast add_le_add_right (show ((x (j, k)).val : ℤ) ≤ ((y (j, k)).val : ℤ) by exact_mod_cast hxy) o
  have hx := rescaledColumnPath_cell hn a v R (scalarColumns o (rankPath x j)) t i hi hi'
  have hy := rescaledColumnPath_cell hn a v R (scalarColumns o (rankPath y j)) t i hi hi'
  change rescaledArray o a v R x j t =
    (1 - θ) * rescaledArray o a v R x j (bridgeGrid n i.castSucc) +
      θ * rescaledArray o a v R x j (bridgeGrid n i.succ) at hx
  change rescaledArray o a v R y j t =
    (1 - θ) * rescaledArray o a v R y j (bridgeGrid n i.castSucc) +
      θ * rescaledArray o a v R y j (bridgeGrid n i.succ) at hy
  rw [hx, hy]
  exact add_le_add (mul_le_mul_of_nonneg_left (hGrid i.castSucc) hθ')
    (mul_le_mul_of_nonneg_left (hGrid i.succ) hθ)

set_option maxHeartbeats 700000 in
/-- Simultaneous coupling of three lattice bridges in a common scaled path
space whenever their endpoints and walls are ordered. -/
theorem exists_rescaledBridge_orderedCoupling {m n B : ℕ} (hn : 0 < n)
    (W : Weights) (hW : W.admissible) (o : ℤ) {D₁ D₂ D₃ : Data m n B}
    (h₁₂ : D₁.Ordered D₂) (h₂₃ : D₂.Ordered D₃)
    (h₁ : 0 < partition W o D₁) (h₂ : 0 < partition W o D₂) (h₃ : 0 < partition W o D₃)
    (a v : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ κ : ProbabilityMeasure (LineEnsemble.Block m × LineEnsemble.Block m × LineEnsemble.Block m),
      (∀ᵐ z ∂(κ : Measure (LineEnsemble.Block m × LineEnsemble.Block m × LineEnsemble.Block m)),
        (∀ i t, z.1 i t ≤ z.2.1 i t) ∧ (∀ i t, z.2.1 i t ≤ z.2.2 i t)) ∧
      κ.map Prod.fst = rescaledBridgeLaw W o D₁ h₁ a v R ∧
      κ.map (Prod.fst ∘ Prod.snd) =
        rescaledBridgeLaw W o D₂ h₂ a v R ∧
      κ.map (Prod.snd ∘ Prod.snd) =
        rescaledBridgeLaw W o D₃ h₃ a v R := by
  obtain ⟨L, hL⟩ := Coupling.rowBridge_exists_orderedCoupling W hW o h₁₂ h₁ h₂
  obtain ⟨H, hH⟩ := Coupling.rowBridge_exists_orderedCoupling W hW o h₂₃ h₂ h₃
  obtain ⟨ν, hOrder, hLeft, hMid, hRight⟩ :=
    Coupling.exists_orderedTripleMeasure hL hH (sum_mass h₁)
  let X := Array m n B
  let f : X → LineEnsemble.Block m := rescaledArray o a v R
  let F : X × X × X → LineEnsemble.Block m × LineEnsemble.Block m × LineEnsemble.Block m :=
    fun x => (f x.1, f x.2.1, f x.2.2)
  have hF : Measurable F := measurable_of_countable _
  have hf : Measurable f := measurable_of_countable _
  let κ := ν.map F
  have hmap (p : X × X × X → X) (q : LineEnsemble.Block m × LineEnsemble.Block m ×
      LineEnsemble.Block m → LineEnsemble.Block m) (hq : Measurable q) (heq : q ∘ F = f ∘ p)
      (D : Data m n B) (hD : 0 < partition W o D)
      (hP : ∀ x, ((ν : Measure (X × X × X)).map p) {x} = ENNReal.ofReal (mass W o D x)) :
      κ.map q = rescaledBridgeLaw W o D hD a v R := by
    apply Subtype.ext
    change (((ν : Measure (X × X × X)).map F).map q) = (probabilityMeasure W o D hD).map f
    rw [Measure.map_map hq hF, heq, ← Measure.map_map hf (measurable_of_countable p)]
    congr 1
    apply Measure.ext_of_singleton
    intro x
    rw [hP, probabilityMeasure_singleton]
  refine ⟨κ, ?_, hmap _ _ continuous_fst.measurable rfl D₁ h₁ hLeft,
    hmap _ _ (continuous_fst.comp continuous_snd).measurable rfl D₂ h₂ hMid,
    hmap _ _ (continuous_snd.comp continuous_snd).measurable rfl D₃ h₃ hRight⟩
  have hm : MeasurableSet {z : LineEnsemble.Block m × LineEnsemble.Block m × LineEnsemble.Block m |
      (∀ i t, z.1 i t ≤ z.2.1 i t) ∧ (∀ i t, z.2.1 i t ≤ z.2.2 i t)} := by
    apply IsClosed.measurableSet
    simp only [Set.setOf_and, Set.setOf_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop))
  exact (ae_map_iff hF.aemeasurable hm).mpr (hOrder.mono fun x hx =>
    ⟨rescaledArray_mono hn o a v hR hx.1, rescaledArray_mono hn o a v hR hx.2⟩)

end

end SixVertexJams.RowBridge
