import AggarwalHuang.DysonPhysicalCappedPieces
import AggarwalHuang.DysonFullRadialGraphProductBound

/-! # Source-only genuine joint integrability of all nine physical graph-product pieces -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem exists_dyson_graphs_with_nine_physical_products_integrable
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
      ∀ i j : Fin 3,IntegrableOn
        (dysonNativeProductKernel (if e then (P i).2.2.conjugate else (P i).2.2)
          (if f then (Q j).2.2.conjugate else (Q j).2.2)
          (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph))
        (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume) := by
  obtain ⟨D₁,D₂,hUniform⟩ := exists_dyson_graphs_with_full_radial_product_log_eight_bound
    x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX haAbs hbAbs hab ha hb hShift
  refine ⟨D₁,D₂,?_⟩
  intro Z₁ Z₂ hZ₁ hZ₂ hPhase₁ hPhase₂ S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂ hSPhase₁ hSPhase₂ hZero₁ hZero₂ e f
  have hPpos : 0 < P := by linarith only [hP]
  have hPos : 0 < (10000*P^10)⁻¹ := by positivity
  have hNe : a ≠ b := by
    intro he
    rw [he,sub_self,abs_zero] at hShift
    linarith only [hPos,hShift]
  have hFull := (hUniform S₁ S₂ hS₁ hS₂ hUpper₁ hUpper₂ hZero₁ hZero₂
    (fun r => by simpa only [hGraph₂] using hSPhase₁ r)
    (fun r => by simpa only [hGraph₁] using hSPhase₂ r) e f).1
  apply eventually_canonical_dyson_nine_physical_products_integrable x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂
    (by simpa only [hGraph₁,hGraph₂] using hNe) A hX Z₁ Z₂ hZ₁ hZ₂ hPhase₁ hPhase₂
    S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂ hSPhase₁ hSPhase₂ e f
  simpa only [hGraph₁,hGraph₂] using hFull

end
end AggarwalHuang
