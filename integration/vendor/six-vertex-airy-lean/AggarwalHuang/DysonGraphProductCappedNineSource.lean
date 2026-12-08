import AggarwalHuang.DysonPhysicalGraphProductNineSource
import AggarwalHuang.DysonCappedNinePhysicalIntegral

/-! # The actual capped graph-product contour has an exact nine-piece formula -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem exists_dyson_graphs_with_capped_native_nine_piece_formula
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (haAbs : |a| ≤ P) (hbAbs : |b| ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
 : ∃ D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁,
      ∃ D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂,
    ∀ (Z₁ Z₂ : Fin 2 → C(Ioi (0:ℝ),ℂ))
    (_hZ₁ : ∀ i q,0 < (Z₁ i q).im) (_hZ₂ : ∀ i q,0 < (Z₂ i q).im)
    (_hPhase₁ : ∀ i q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ i q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (_hPhase₂ : ∀ i q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ i q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (_hUpper₁ : ∀ r,0 < (S₁ r).im) (_hUpper₂ : ∀ r,0 < (S₂ r).im)
    (_hSPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (_hSPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (_hZero₁ : S₁ 0=stieltjesSpectralPoint u₂ v₂) (_hZero₂ : S₂ 0=stieltjesSpectralPoint u₁ v₁) (e f : Bool),
    ∀ᶠ q : (Fin 2×Fin 2 → Ioi (0:ℝ)) in Filter.pi (fun _ => atTop),∀ l₁ r₁ l₂ r₂ : ℝ,
      let P := dysonCappedPhysicalPieces S₁ hS₁ hSD₁ l₁ r₁ (Z₁ 0 (q (0,0))) (Z₁ 1 (q (0,1)))
      let Q := dysonCappedPhysicalPieces S₂ hS₂ hSD₂ l₂ r₂ (Z₂ 0 (q (1,0))) (Z₂ 1 (q (1,1)))
      ∀ (_hlr₁ : l₁ < r₁) (_hlr₂ : l₂ < r₂) (α₁ γ₁ δ₁ β₁ α₂ γ₂ δ₂ β₂ : ℝ)
        (U : DysonContourArc α₁ β₁) (V : DysonContourArc α₂ β₂)
        (_hαγ₁ : α₁ < γ₁) (_hγδ₁ : γ₁ < δ₁) (_hδβ₁ : δ₁ < β₁)
        (_hαγ₂ : α₂ < γ₂) (_hγδ₂ : γ₂ < δ₂) (_hδβ₂ : δ₂ < β₂)
        (_hU : ∀ i,EqOn (fun z => (if e then (P i).2.2.conjugate else (P i).2.2).path
          (affineIntervalParameter (P i).1 (P i).2.1 (threePieceIntervalLower α₁ γ₁ δ₁ i)
            (threePieceIntervalUpper γ₁ δ₁ β₁ i) z)) U.path
          (Icc (threePieceIntervalLower α₁ γ₁ δ₁ i) (threePieceIntervalUpper γ₁ δ₁ β₁ i)))
        (_hV : ∀ i,EqOn (fun z => (if f then (Q i).2.2.conjugate else (Q i).2.2).path
          (affineIntervalParameter (Q i).1 (Q i).2.1 (threePieceIntervalLower α₂ γ₂ δ₂ i)
            (threePieceIntervalUpper γ₂ δ₂ β₂ i) z)) V.path
          (Icc (threePieceIntervalLower α₂ γ₂ δ₂ i) (threePieceIntervalUpper γ₂ δ₂ β₂ i))),
      let F := dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph
      Integrable (dysonNativeProductKernel U V F)
        ((volume.restrict (Ioc α₁ β₁)).prod (volume.restrict (Ioc α₂ β₂))) ∧
        U.integral (fun z => V.integral (F z))=
          ∑ i : Fin 3×Fin 3,(if e then (P i.1).2.2.conjugate else (P i.1).2.2).integral (fun z =>
            (if f then (Q i.2).2.2.conjugate else (Q i.2).2.2).integral (F z)) := by
  obtain ⟨D₁,D₂,hUniform⟩ := exists_dyson_graphs_with_nine_physical_products_integrable
    x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX haAbs hbAbs hab ha hb hShift
  refine ⟨D₁,D₂,?_⟩
  intro Z₁ Z₂ hZ₁ hZ₂ hPhase₁ hPhase₂ S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂ hSPhase₁ hSPhase₂ hZero₁ hZero₂ e f
  filter_upwards [hUniform Z₁ Z₂ hZ₁ hZ₂ hPhase₁ hPhase₂ S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂
    hSPhase₁ hSPhase₂ hZero₁ hZero₂ e f] with q hq l₁ r₁ l₂ r₂
  dsimp only
  intro hlr₁ hlr₂ α₁ γ₁ δ₁ β₁ α₂ γ₂ δ₂ β₂ U V hαγ₁ hγδ₁ hδβ₁ hαγ₂ hγδ₂ hδβ₂ hU hV
  exact dyson_capped_native_integral_eq_nine_physical_pieces U V hαγ₁ hγδ₁ hδβ₁ hαγ₂ hγδ₂ hδβ₂
    S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hlr₁ hlr₂ (Z₁ 0 (q (0,0))) (Z₁ 1 (q (0,1)))
    (Z₂ 0 (q (1,0))) (Z₂ 1 (q (1,1))) (hZ₁ _ _) (hZ₁ _ _) (hZ₂ _ _) (hZ₂ _ _) e f hU hV
    (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph)
    (hq l₁ r₁ l₂ r₂)

end
end AggarwalHuang
