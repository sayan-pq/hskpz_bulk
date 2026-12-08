import AggarwalHuang.DysonClosingStripBudgetLimit

/-! # The combined native close-strip mass vanishes on growing contour families -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem dyson_closing_strip_native_family_tendsto_zero
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t a b A : ℝ}
    (ht : 0 < t) (hab : b ≤ a) (hSource : ∀ i,|x i| ≤ A)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume) (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (L X cR cL : α → ℝ) (hL : Tendsto L l atTop)
    (s₁ u₁ s₂ u₂ : α → ℝ) (U : ∀ q,DysonContourArc (s₁ q) (u₁ q))
    (V : ∀ q,DysonContourArc (s₂ q) (u₂ q))
    (hOrder : ∀ᶠ q in l,s₁ q ≤ u₁ q ∧ s₂ q ≤ u₂ q)
    {CX CW : ℝ} (hCX : 0 ≤ CX) (d k : ℕ)
    (hRadius : ∀ᶠ q in l,0 ≤ X q ∧ X q ≤ CX*(1+L q)^d)
    (hMass : ∀ᶠ q in l,
      0 ≤ (∫ r in s₁ q..u₁ q,‖(U q).velocity r‖)*(∫ r in s₂ q..u₂ q,‖(V q).velocity r‖) ∧
      (∫ r in s₁ q..u₁ q,‖(U q).velocity r‖)*(∫ r in s₂ q..u₂ q,‖(V q).velocity r‖) ≤ CW*(1+L q)^k)
    (left : Bool) :
    let S := fun q => if left then leftClosingStrip (L q) (X q) (cR q) (cL q)
      else rightClosingStrip (L q) (X q) (cR q) (cL q)
    let K := fun q => (S q ×ˢ S q).indicator (fun z : ℂ × ℂ =>
      dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR q) (cL q) z.1 z.2)
    let F := fun q => ((Icc (s₁ q) (u₁ q)) ×ˢ (Icc (s₂ q) (u₂ q))).indicator
      (fun p : ℝ × ℝ => (U q).velocity p.1*(V q).velocity p.2*K q ((U q).path p.1,(V q).path p.2))
    (∀ᶠ q in l,Integrable (F q) (volume.prod volume)) ∧
    Tendsto (fun q => ∫ p,‖F q p‖ ∂volume.prod volume) l (𝓝 0) ∧
    Tendsto (fun q => (V q).integral (fun z => (U q).integral (fun w => K q (w,z)))) l (𝓝 0) := by
  intro S K F
  let W := fun q => (∫ r in s₁ q..u₁ q,‖(U q).velocity r‖)*(∫ r in s₂ q..u₂ q,‖(V q).velocity r‖)
  let B := fun q => if left then dysonLeftCrossStripBudget x t a b GA (L q) (X q)
    else dysonRightCrossStripBudget x t a b GB (L q) (X q)
  have hGrowth : ∀ᶠ q in l,0 ≤ X q ∧ X q ≤ CX*(1+L q)^d ∧ 0 ≤ W q ∧ W q ≤ CW*(1+L q)^k := by
    filter_upwards [hRadius,hMass] with q hX hW
    exact ⟨hX.1,hX.2,hW.1,hW.2⟩
  have hBudget : Tendsto (fun q => B q*W q) l (𝓝 0) := by
    cases left
    · exact tendsto_dyson_right_closing_strip_budget_mul_velocity_zero x ht a b GB L X W hL hCX d k hGrowth
    · exact tendsto_dyson_left_closing_strip_budget_mul_velocity_zero x ht a b GA L X W hL hCX d k hGrowth
  have hData : ∀ᶠ q in l,Integrable (F q) (volume.prod volume) ∧
      (∫ p,‖F q p‖ ∂volume.prod volume) ≤ B q*W q ∧
      ‖(V q).integral (fun z => (U q).integral (fun w => K q (w,z)))‖ ≤ B q*W q := by
    filter_upwards [hL.eventually_ge_atTop 0,hL.eventually_ge_atTop (2*|a|),hL.eventually_ge_atTop (2*|b|),
      hL.eventually_ge_atTop (A+1),hL.eventually_ge_atTop (max (BA+1) (BB+1)),hOrder,hRadius]
      with q hL0 ha hb hA hG hO hX
    cases left
    · have h := dyson_right_cross_strip_native_integrable_bound x ht hab hL0 hX.1 ha hb hSource hA GA GB
        hBA hBB hVB hMB hG (cR q) (cL q) hO.1 hO.2 (U q) (V q)
      simpa only [F,K,S,B,W,Bool.false_eq_true,if_false,mul_assoc] using h
    · have h := dyson_left_cross_strip_native_integrable_bound x ht hab hL0 hX.1 ha hb hSource hA GA GB
        hBA hVA hMA hBB hG (cR q) (cL q) hO.1 hO.2 (U q) (V q)
      simpa only [F,K,S,B,W,if_true,mul_assoc] using h
  exact ⟨hData.mono fun _ h => h.1,
    squeeze_zero' (Eventually.of_forall fun q => integral_nonneg (fun _ => norm_nonneg _))
      (hData.mono fun _ h => h.2.1) hBudget,
    squeeze_zero_norm' (hData.mono fun _ h => h.2.2) hBudget⟩

end
end AggarwalHuang
