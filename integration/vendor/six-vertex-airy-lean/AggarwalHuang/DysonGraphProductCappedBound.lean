import AggarwalHuang.DysonGraphProductCappedNineSource
import AggarwalHuang.DysonPhysicalRemainderLimit

/-! # Actual capped graph-product contours retain the source logarithmic bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem exists_dyson_graphs_with_capped_native_log_eight_bound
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
    ∀ {α : Type*} (𝓕 : Filter α) (Q₁ Q₂ : Fin 2 → α → Ioi (0:ℝ))
      (_hQ₁ : ∀ i,Tendsto (Q₁ i) 𝓕 atTop) (_hQ₂ : ∀ i,Tendsto (Q₂ i) 𝓕 atTop)
      (l₁ r₁ l₂ r₂ : α → ℝ) (_hlr₁ : ∀ q,l₁ q < r₁ q) (_hlr₂ : ∀ q,l₂ q < r₂ q),
    ∀ᶠ q in 𝓕,
      let P₁ := dysonCappedPhysicalPieces S₁ hS₁ hSD₁ (l₁ q) (r₁ q) (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q))
      let P₂ := dysonCappedPhysicalPieces S₂ hS₂ hSD₂ (l₂ q) (r₂ q) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q))
      ∀ (α₁ γ₁ δ₁ β₁ α₂ γ₂ δ₂ β₂ : ℝ) (U : DysonContourArc α₁ β₁) (V : DysonContourArc α₂ β₂)
        (_hαγ₁ : α₁ < γ₁) (_hγδ₁ : γ₁ < δ₁) (_hδβ₁ : δ₁ < β₁)
        (_hαγ₂ : α₂ < γ₂) (_hγδ₂ : γ₂ < δ₂) (_hδβ₂ : δ₂ < β₂)
        (_hU : ∀ i,EqOn (fun z => (if e then (P₁ i).2.2.conjugate else (P₁ i).2.2).path
          (affineIntervalParameter (P₁ i).1 (P₁ i).2.1 (threePieceIntervalLower α₁ γ₁ δ₁ i)
            (threePieceIntervalUpper γ₁ δ₁ β₁ i) z)) U.path
          (Icc (threePieceIntervalLower α₁ γ₁ δ₁ i) (threePieceIntervalUpper γ₁ δ₁ β₁ i)))
        (_hV : ∀ i,EqOn (fun z => (if f then (P₂ i).2.2.conjugate else (P₂ i).2.2).path
          (affineIntervalParameter (P₂ i).1 (P₂ i).2.1 (threePieceIntervalLower α₂ γ₂ δ₂ i)
            (threePieceIntervalUpper γ₂ δ₂ β₂ i) z)) V.path
          (Icc (threePieceIntervalLower α₂ γ₂ δ₂ i) (threePieceIntervalUpper γ₂ δ₂ β₂ i))),
      let F := dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph
      Integrable (dysonNativeProductKernel U V F)
        ((volume.restrict (Ioc α₁ β₁)).prod (volume.restrict (Ioc α₂ β₂))) ∧
        ‖U.integral (fun z => V.integral (F z))‖ ≤ (1024*(10:ℝ)^36)*(Real.log P)^8+1 := by
  obtain ⟨D₁,D₂,hUniform⟩ := exists_dyson_graphs_with_full_radial_product_log_eight_bound
    x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX haAbs hbAbs hab ha hb hShift
  refine ⟨D₁,D₂,?_⟩
  intro Z₁ Z₂ hZ₁ hZ₂ hPhase₁ hPhase₂ S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂ hSPhase₁ hSPhase₂ hZero₁ hZero₂ e f α 𝓕 Q₁ Q₂ hQ₁ hQ₂ l₁ r₁ l₂ r₂ hlr₁ hlr₂
  have hPpos : 0 < P := by linarith only [hP]
  have hShiftPos : 0 < (10000*P^10)⁻¹ := by positivity
  have hNe : a ≠ b := by
    intro he
    rw [he,sub_self,abs_zero] at hShift
    linarith only [hShiftPos,hShift]
  have hGraphNe : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂ := by
    simpa only [hGraph₁,hGraph₂] using hNe
  let F := dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph
  let K := fun (i : Fin 3×Fin 3) q => dysonPhysicalContourProductTerm S₁ S₂ hS₁ hSD₁ hS₂ hSD₂
    (l₁ q) (r₁ q) (l₂ q) (r₂ q) (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f F i.1 i.2
  have hFull := hUniform S₁ S₂ hS₁ hS₂ hUpper₁ hUpper₂ hZero₁ hZero₂
    (fun r => by simpa only [hGraph₂] using hSPhase₁ r)
    (fun r => by simpa only [hGraph₁] using hSPhase₂ r) e f
  have hIntegral : Integrable (dysonPositiveRadialProductKernel S₁ S₂ e f F) (volume.prod volume) := by
    simpa only [F,hGraph₁,hGraph₂] using hFull.1
  have hFullBound : (∫ p,‖dysonPositiveRadialProductKernel S₁ S₂ e f F p‖ ∂volume.prod volume) ≤
      (1024*(10:ℝ)^36)*(Real.log P)^8 := by simpa only [F,hGraph₁,hGraph₂] using hFull.2.1
  have hCore (q : α) : ‖K (1,1) q‖ ≤ (1024*(10:ℝ)^36)*(Real.log P)^8 := by
    exact (norm_dysonPhysicalContourProductTerm_core_le S₁ S₂ hS₁ hSD₁ hS₂ hSD₂
      (hlr₁ q).le (hlr₂ q).le (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f F hIntegral).trans hFullBound
  have hNoncore (i : Fin 3×Fin 3) (hi : i ≠ (1,1)) : Tendsto (K i) 𝓕 (𝓝 0) :=
    tendsto_canonical_dyson_noncore_physical_piece_zero x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ hGraphNe A hX
      Z₁ Z₂ hZ₁ hZ₂ hPhase₁ hPhase₂ S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂ hSPhase₁ hSPhase₂ e f
      𝓕 Q₁ Q₂ hQ₁ hQ₂ l₁ r₁ l₂ r₂ (fun q => (hlr₁ q).le) (fun q => (hlr₂ q).le) i.1 i.2 hi
  have hBound := eventually_norm_finite_sum_le_core_add K (1,1) zero_lt_one hNoncore hCore
  have hNine := eventually_canonical_dyson_nine_physical_products_integrable x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ hGraphNe A hX
    Z₁ Z₂ hZ₁ hZ₂ hPhase₁ hPhase₂ S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂ hSPhase₁ hSPhase₂ e f hIntegral
  let qMap := fun q (i : Fin 2×Fin 2) => if i.1=0 then Q₁ i.2 q else Q₂ i.2 q
  have hMap : Tendsto qMap 𝓕 (Filter.pi (fun _ : Fin 2×Fin 2 => (atTop : Filter (Ioi (0:ℝ))))) := by
    apply Filter.tendsto_pi.mpr
    rintro ⟨i,j⟩
    fin_cases i
    · exact hQ₁ j
    · exact hQ₂ j
  filter_upwards [hBound,hMap.eventually hNine] with q hq hNineQ
  dsimp only
  intro α₁ γ₁ δ₁ β₁ α₂ γ₂ δ₂ β₂ U V hαγ₁ hγδ₁ hδβ₁ hαγ₂ hγδ₂ hδβ₂ hU hV
  have hFormula := dyson_capped_native_integral_eq_nine_physical_pieces U V hαγ₁ hγδ₁ hδβ₁ hαγ₂ hγδ₂ hδβ₂
    S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ (hlr₁ q) (hlr₂ q) (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q))
    (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) (hZ₁ _ _) (hZ₁ _ _) (hZ₂ _ _) (hZ₂ _ _) e f hU hV F
    (hNineQ (l₁ q) (r₁ q) (l₂ q) (r₂ q))
  refine ⟨hFormula.1,?_⟩
  rw [hFormula.2]
  exact hq

end
end AggarwalHuang
