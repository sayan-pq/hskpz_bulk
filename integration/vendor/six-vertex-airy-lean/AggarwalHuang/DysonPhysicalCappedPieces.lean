import AggarwalHuang.DysonCanonicalPhysicalGraphProductPieces

/-! # The actual physical cap, core, cap pieces and their joint integrability -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

def dysonCappedPhysicalPieces (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (l u : ℝ) (zLeft zRight : ℂ) :
    Fin 3 → (Σ a : ℝ,Σ b : ℝ,DysonContourArc a b) :=
  ![⟨0,zLeft.im,(VerticalGraph.vertical zLeft.re).arc 0 zLeft.im⟩,
    ⟨l,u,c1DysonContourArc S hDiff hDeriv l u⟩,
    ⟨zRight.im,0,(VerticalGraph.vertical zRight.re).arc zRight.im 0⟩]


theorem dysonNativeProductKernel_first_vertical_reverse {l u : ℝ}
    (U h : ℝ) (e : Bool) (V : DysonContourArc l u) (F : ℂ → ℂ → ℂ) :
    dysonNativeProductKernel (if e then ((VerticalGraph.vertical U).arc h 0).conjugate else (VerticalGraph.vertical U).arc h 0) V F=
      dysonNativeProductKernel (if e then ((VerticalGraph.vertical U).arc 0 h).conjugate else (VerticalGraph.vertical U).arc 0 h) V F := by
  cases e <;> rfl

theorem dysonNativeProductKernel_second_vertical_reverse {l u : ℝ}
    (V : DysonContourArc l u) (U h : ℝ) (e : Bool) (F : ℂ → ℂ → ℂ) :
    dysonNativeProductKernel V (if e then ((VerticalGraph.vertical U).arc h 0).conjugate else (VerticalGraph.vertical U).arc h 0) F=
      dysonNativeProductKernel V (if e then ((VerticalGraph.vertical U).arc 0 h).conjugate else (VerticalGraph.vertical U).arc 0 h) F := by
  cases e <;> rfl

theorem eventually_canonical_dyson_nine_physical_products_integrable {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hab : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (Z₁ Z₂ : Fin 2 → C(Ioi (0:ℝ),ℂ))
    (hZ₁ : ∀ i q,0 < (Z₁ i q).im) (hZ₂ : ∀ i q,0 < (Z₂ i q).im)
    (hPhase₁ : ∀ i q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ i q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hPhase₂ : ∀ i q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ i q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hSPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hSPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ)) (e f : Bool)
    (hFull : Integrable (dysonPositiveRadialProductKernel S₁ S₂ e f
      (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph))
      (volume.prod volume)) :
    ∀ᶠ q : (Fin 2×Fin 2 → Ioi (0:ℝ)) in Filter.pi (fun _ => atTop),∀ l₁ r₁ l₂ r₂ : ℝ,
      let P := dysonCappedPhysicalPieces S₁ hS₁ hSD₁ l₁ r₁ (Z₁ 0 (q (0,0))) (Z₁ 1 (q (0,1)))
      let Q := dysonCappedPhysicalPieces S₂ hS₂ hSD₂ l₂ r₂ (Z₂ 0 (q (1,0))) (Z₂ 1 (q (1,1)))
      ∀ i j : Fin 3,IntegrableOn
        (dysonNativeProductKernel (if e then (P i).2.2.conjugate else (P i).2.2)
          (if f then (Q j).2.2.conjugate else (Q j).2.2)
          (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph))
        (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume) := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let L : Filter (Fin 2×Fin 2 → Ioi (0:ℝ)) := Filter.pi (fun _ => atTop)
  have hRows (i : Fin 2) :=
    eventually_canonical_dyson_physical_cap_radial_product_integrable x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ hab A hSource
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) (Z₁ i) (hZ₁ i) (hPhase₁ i)
      S₂ hS₂ hSD₂ hUpper₂ hSPhase₂ e f
  have hCols (i : Fin 2) :=
    eventually_canonical_dyson_physical_cap_radial_product_integrable x ht hv₂ hv₁ hMass₂ hMass₁ D₂ D₁ hab.symm A hSource
      (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)) (Z₂ i) (hZ₂ i) (hPhase₂ i)
      S₁ hS₁ hSD₁ hUpper₁ hSPhase₁ f e
  have hCorners (i j : Fin 2) := eventually_dyson_physical_double_cap_product_integrable x ht a b A hSource
    D₁.graph D₂.graph D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound
    (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁))
    (Z₁ i) (Z₂ j) (hZ₁ i) (hZ₂ j) (hPhase₁ i) (hPhase₂ j) e f
  have hRows' := Filter.eventually_all.mpr (fun i : Fin 2 => (Filter.tendsto_eval_pi (fun _ : Fin 2×Fin 2 => (atTop : Filter (Ioi (0:ℝ)))) (0,i)).eventually (hRows i))
  have hCols' := Filter.eventually_all.mpr (fun i : Fin 2 => (Filter.tendsto_eval_pi (fun _ : Fin 2×Fin 2 => (atTop : Filter (Ioi (0:ℝ)))) (1,i)).eventually (hCols i))
  have hCorners' := Filter.eventually_all.mpr (fun i : Fin 2×Fin 2 =>
    ((Filter.tendsto_eval_pi (fun _ : Fin 2×Fin 2 => (atTop : Filter (Ioi (0:ℝ)))) (0,i.1)).prodMk
      (Filter.tendsto_eval_pi (fun _ : Fin 2×Fin 2 => (atTop : Filter (Ioi (0:ℝ)))) (1,i.2))).eventually (hCorners i.1 i.2))
  filter_upwards [hRows',hCols',hCorners'] with q hRow hCol hCorner l₁ r₁ l₂ r₂
  have hCC := dyson_physical_reflected_radial_product_integrable x t a b l₁ r₁ l₂ r₂ D₁.graph D₂.graph
    S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ e f hFull
  have hRC (i : Fin 2) := hRow i l₂ r₂
  have hCR (j : Fin 2) := dyson_physical_graph_product_integrable_swap x t a b D₁.graph D₂.graph
    (if e then (c1DysonContourArc S₁ hS₁ hSD₁ l₁ r₁).conjugate else c1DysonContourArc S₁ hS₁ hSD₁ l₁ r₁)
    (if f then ((VerticalGraph.vertical (Z₂ j (q (1,j))).re).arc 0 (Z₂ j (q (1,j))).im).conjugate
      else (VerticalGraph.vertical (Z₂ j (q (1,j))).re).arc 0 (Z₂ j (q (1,j))).im)
    (hCol j l₁ r₁)
  let z₁₀ := Z₁ 0 (q (0,0))
  let z₁₁ := Z₁ 1 (q (0,1))
  let z₂₀ := Z₂ 0 (q (1,0))
  let z₂₁ := Z₂ 1 (q (1,1))
  let F := dysonGraphTwoPoleOuterKernel x t a b D₁.graph D₂.graph
  dsimp only
  intro i j
  fin_cases i <;> fin_cases j
  · exact hCorner (0,0)
  · exact hRC 0
  · change IntegrableOn (dysonNativeProductKernel
      (if e then ((VerticalGraph.vertical z₁₀.re).arc 0 z₁₀.im).conjugate else (VerticalGraph.vertical z₁₀.re).arc 0 z₁₀.im)
      (if f then ((VerticalGraph.vertical z₂₁.re).arc z₂₁.im 0).conjugate else (VerticalGraph.vertical z₂₁.re).arc z₂₁.im 0) F)
      (uIcc (0:ℝ) z₁₀.im ×ˢ uIcc z₂₁.im 0) (volume.prod volume)
    rw [dysonNativeProductKernel_second_vertical_reverse,uIcc_comm z₂₁.im 0]
    exact hCorner (0,1)
  · exact hCR 0
  · exact hCC
  · change IntegrableOn (dysonNativeProductKernel
      (if e then (c1DysonContourArc S₁ hS₁ hSD₁ l₁ r₁).conjugate else c1DysonContourArc S₁ hS₁ hSD₁ l₁ r₁)
      (if f then ((VerticalGraph.vertical z₂₁.re).arc z₂₁.im 0).conjugate else (VerticalGraph.vertical z₂₁.re).arc z₂₁.im 0) F)
      (uIcc l₁ r₁ ×ˢ uIcc z₂₁.im 0) (volume.prod volume)
    rw [dysonNativeProductKernel_second_vertical_reverse,uIcc_comm z₂₁.im 0]
    exact hCR 1
  · change IntegrableOn (dysonNativeProductKernel
      (if e then ((VerticalGraph.vertical z₁₁.re).arc z₁₁.im 0).conjugate else (VerticalGraph.vertical z₁₁.re).arc z₁₁.im 0)
      (if f then ((VerticalGraph.vertical z₂₀.re).arc 0 z₂₀.im).conjugate else (VerticalGraph.vertical z₂₀.re).arc 0 z₂₀.im) F)
      (uIcc z₁₁.im 0 ×ˢ uIcc (0:ℝ) z₂₀.im) (volume.prod volume)
    rw [dysonNativeProductKernel_first_vertical_reverse,uIcc_comm z₁₁.im 0]
    exact hCorner (1,0)
  · change IntegrableOn (dysonNativeProductKernel
      (if e then ((VerticalGraph.vertical z₁₁.re).arc z₁₁.im 0).conjugate else (VerticalGraph.vertical z₁₁.re).arc z₁₁.im 0)
      (if f then (c1DysonContourArc S₂ hS₂ hSD₂ l₂ r₂).conjugate else c1DysonContourArc S₂ hS₂ hSD₂ l₂ r₂) F)
      (uIcc z₁₁.im 0 ×ˢ uIcc l₂ r₂) (volume.prod volume)
    rw [dysonNativeProductKernel_first_vertical_reverse,uIcc_comm z₁₁.im 0]
    exact hRC 1
  · change IntegrableOn (dysonNativeProductKernel
      (if e then ((VerticalGraph.vertical z₁₁.re).arc z₁₁.im 0).conjugate else (VerticalGraph.vertical z₁₁.re).arc z₁₁.im 0)
      (if f then ((VerticalGraph.vertical z₂₁.re).arc z₂₁.im 0).conjugate else (VerticalGraph.vertical z₂₁.re).arc z₂₁.im 0) F)
      (uIcc z₁₁.im 0 ×ˢ uIcc z₂₁.im 0) (volume.prod volume)
    rw [dysonNativeProductKernel_first_vertical_reverse,dysonNativeProductKernel_second_vertical_reverse,
      uIcc_comm z₁₁.im 0,uIcc_comm z₂₁.im 0]
    exact hCorner (1,1)

end
end AggarwalHuang
