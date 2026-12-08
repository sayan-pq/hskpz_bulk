import AggarwalHuang.DysonActualCappedGaussianStrip
import AggarwalHuang.DysonCappedFarArcPairExterior

/-! # The actual capped arcs supply every finite mixed-kernel geometric premise -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_capped_mixed_residue_geometry {n : ℕ} (x : Fin n → ℝ)
    {S X : ℝ → ℂ} {GA GB : VerticalGraph} {r R T cL cR : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (left e : Bool)
    (hUpperX : ∀ q,0 < (X q).im)
    (hX : ∀ q ∈ Icc (-R) R,cL < (X q).re ∧ (X q).re < cR)
    (hC : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),
      cL < ((C.selectArc left).path q).re ∧ ((C.selectArc left).path q).re < cR)
    (hNodes : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),
      ∀ i,(C.selectArc left).path q ≠ (x i:ℂ)) :
    ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict
      (Icc (-R) R ×ˢ Icc (if left then -T-1 else r) (if left then -r else T+1)),
      ((C.selectArc left).path p.2).re < cR ∧ (X p.1).re < cR ∧
      cL < ((C.selectArc left).path p.2).re ∧ cL < (X p.1).re ∧
      (∀ i,(C.selectArc left).path p.2 ≠ (x i:ℂ)) ∧
      (∀ i,poleStripReflection e (X p.1) ≠ (x i:ℂ)) ∧
      ((GA.path ((C.selectArc left).path p.2).im).re < ((C.selectArc left).path p.2).re ↔ left=false) ∧
      ((GB.path ((C.selectArc left).path p.2).im).re < ((C.selectArc left).path p.2).re ↔ left=false) := by
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  refine ⟨(hC p.2 hp.2).2,(hX p.1 hp.1).2,(hC p.2 hp.2).1,(hX p.1 hp.1).1,
    hNodes p.2 hp.2,?_,?_,?_⟩
  · intro i he
    have h := congrArg Complex.im he
    have hPos := hUpperX p.1
    cases e
    · simp only [poleStripReflection,Bool.false_eq_true,↓reduceIte,Complex.ofReal_im] at h
      linarith only [h,hPos]
    · simp only [poleStripReflection,↓reduceIte,Complex.conj_im,Complex.ofReal_im] at h
      linarith only [h,hPos]
  · cases left
    · simpa [DysonRealCappedFarArcPair.selectArc] using (C.right_data p.2 hp.2).2.1
    · simpa [DysonRealCappedFarArcPair.selectArc] using (not_lt_of_ge (C.left_data p.2 hp.2).2.1.le)
  · cases left
    · simpa [DysonRealCappedFarArcPair.selectArc] using (C.right_data p.2 hp.2).2.2
    · simpa [DysonRealCappedFarArcPair.selectArc] using (not_lt_of_ge (C.left_data p.2 hp.2).2.2.le)

end
end AggarwalHuang
