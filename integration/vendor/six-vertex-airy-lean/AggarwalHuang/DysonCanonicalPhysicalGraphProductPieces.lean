import AggarwalHuang.DysonGraphProductPhysicalPieces
import AggarwalHuang.DysonDescentGraphRadialAvoidance

/-! # Actual retained descent graphs give the cap rows of the physical nine-piece product -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem eventually_canonical_dyson_physical_cap_radial_product_integrable {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hab : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=offset+(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hSUpper : ∀ r,0 < (S r).im)
    (hSPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (e f : Bool) :
    ∀ᶠ q in atTop,∀ l u : ℝ,
      let cap := (VerticalGraph.vertical (Z q).re).arc 0 (Z q).im
      let core := c1DysonContourArc S hDiff hDeriv l u
      IntegrableOn (dysonNativeProductKernel (if e then cap.conjugate else cap)
        (if f then core.conjugate else core) (dysonGraphTwoPoleOuterKernel x t
          (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph))
        (uIcc (0:ℝ) (Z q).im ×ˢ uIcc l u) (volume.prod volume) := by
  have hκ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hOff₁ := D₁.ae_avoids_own_radial_ascent S hSUpper hSPhase volume f
  have hOff₂ := D₂.ae_avoids_other_radial_ascent hab.symm (show ‖dysonSaddleHessian x u₁ v₁‖/2 ≠ 0 by positivity)
    S hSUpper (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁))
    (fun r => by simpa only [div_mul_eq_mul_div] using hSPhase r) volume f
  obtain ⟨_,_,hBound⟩ := exists_dyson_whole_radial_graphProduct_cap_bound x ht hκ
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) A hSource D₁.graph D₂.graph
    D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound
    offset (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)) Z hUpper hPhase
    S hDiff hDeriv hSUpper hSPhase e f hOff₁ hOff₂
  filter_upwards [hBound] with q hq l u
  exact dyson_physical_reflected_cap_radial_product_integrable x t
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) (Z q).re (Z q).im l u (hUpper q).le
    D₁.graph D₂.graph S hDiff hDeriv e f hq.1

theorem eventually_dyson_physical_double_cap_product_integrable {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (offset₁ offset₂ : ℂ) (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hUpper₁ : ∀ q,0 < (Z₁ q).im) (hUpper₂ : ∀ q,0 < (Z₂ q).im)
    (hPhase₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=offset₁+(q.val:ℂ))
    (hPhase₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=offset₂+(q.val:ℂ)) (e f : Bool) :
    ∀ᶠ q : Ioi (0:ℝ)×Ioi (0:ℝ) in atTop ×ˢ atTop,
      let cap₁ := (VerticalGraph.vertical (Z₁ q.1).re).arc 0 (Z₁ q.1).im
      let cap₂ := (VerticalGraph.vertical (Z₂ q.2).re).arc 0 (Z₂ q.2).im
      IntegrableOn (dysonNativeProductKernel (if e then cap₁.conjugate else cap₁)
        (if f then cap₂.conjugate else cap₂) (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂))
        (uIcc (0:ℝ) (Z₁ q.1).im ×ˢ uIcc (0:ℝ) (Z₂ q.2).im) (volume.prod volume) := by
  have hReal₁ := tendsto_abs_re_shifted_ascent_atTop x ht b offset₁ Z₁ hUpper₁ hPhase₁
  have hReal₂ := tendsto_abs_re_shifted_ascent_atTop x ht a offset₂ Z₂ hUpper₂ hPhase₂
  have hQ : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop := tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  have hData₁ := (hReal₁.eventually_ge_atTop (max (B₁+1) (B₂+1))).and
    ((hReal₁.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1)).and (hQ.eventually_ge_atTop (-offset₁.re)))
  have hData₂ := (hReal₂.eventually_ge_atTop (max (B₁+1) (B₂+1))).and
    ((hReal₂.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1)).and (hQ.eventually_ge_atTop (-offset₂.re)))
  filter_upwards [hData₁.prod_mk hData₂] with q hq
  have hP₁ : 0 ≤ (finiteDysonPhase t b x (verticalLinePoint (Z₁ q.1).re (Z₁ q.1).im)).re := by
    rw [show verticalLinePoint (Z₁ q.1).re (Z₁ q.1).im=Z₁ q.1 from Complex.re_add_im _,hPhase₁]
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith only [hq.1.2.2]
  have hP₂ : 0 ≤ (finiteDysonPhase t a x (verticalLinePoint (Z₂ q.2).re (Z₂ q.2).im)).re := by
    rw [show verticalLinePoint (Z₂ q.2).re (Z₂ q.2).im=Z₂ q.2 from Complex.re_add_im _,hPhase₂]
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith only [hq.2.2.2]
  apply dyson_physical_reflected_cap_product_integrable x t a b (Z₁ q.1).re (Z₂ q.2).re
    (Z₁ q.1).im (Z₂ q.2).im (hUpper₁ q.1).le (hUpper₂ q.2).le G₁ G₂ e f
  exact (dyson_vertical_cap_product_integrable_integral_norm_le x ht a b A (Z₁ q.1).re (Z₂ q.2).re
    (Z₁ q.1).im (Z₂ q.2).im hSource (hUpper₁ q.1) (hUpper₂ q.2) hq.1.2.1 hq.2.2.1 hP₁ hP₂
    G₁ G₂ hB₁ hVel₁ hM₁ hB₂ hVel₂ hM₂ hq.1.1 hq.2.1 e f).1

end
end AggarwalHuang
