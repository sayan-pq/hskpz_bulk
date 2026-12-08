import AggarwalHuang.DysonMixedSteepPhaseGapStrong
import AggarwalHuang.DysonAscentGraphCrossingSign

/-!
# Mixed graph cuts agree with the ascent arm outside the critical core

The actual summed phase gap excludes any graph crossing once the
ascent phase exceeds the inverse-square cutoff. Continuity and the
two real ends determine the cut on each entire tail. No ordering of
the two descent graphs is assumed.
-/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 700000

theorem pos_of_continuous_nonzero_right_tail {g : ℝ → ℝ} (hCont : Continuous g)
    {r : ℝ} (hNo : ∀ s, r ≤ s → g s ≠ 0) (hPos : ∀ᶠ s in atTop, 0 < g s) :
    0 < g r := by
  by_contra hBad
  obtain ⟨b,hb,hgb⟩ := ((eventually_gt_atTop r).and hPos).exists
  obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc hb.le hCont.continuousOn
    (show (0:ℝ) ∈ Icc (g r) (g b) from ⟨le_of_not_gt hBad,hgb.le⟩)
  exact hNo z hz.1 hgz

theorem neg_of_continuous_nonzero_left_tail {g : ℝ → ℝ} (hCont : Continuous g)
    {r : ℝ} (hNo : ∀ s, s ≤ r → g s ≠ 0) (hNeg : ∀ᶠ s in atBot, g s < 0) :
    g r < 0 := by
  by_contra hBad
  obtain ⟨a,ha,hga⟩ := ((eventually_lt_atBot r).and hNeg).exists
  obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc ha.le hCont.continuousOn
    (show (0:ℝ) ∈ Icc (g a) (g r) from ⟨hga.le,le_of_not_gt hBad⟩)
  exact hNo z hz.2 hgz

theorem dyson_mixed_radial_graph_ne_of_phase_cutoff {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ A P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : VerticalGraph)
    (hGraph : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S : ℝ → ℂ) (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    {r : ℝ} (hCut : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*r^2/2) :
    (G.path (S r).im).re ≠ (S r).re := by
  intro hCollision
  have hSame : G.path (S r).im = S r := Complex.ext hCollision (G.im_path _)
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let ca := finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)
  let q := ca.re-(finiteDysonPhase t a x (S r)).re
  let R := ‖dysonSaddleHessian x u₂ v₂‖*r^2/2
  have hGP := hGraph (S r).im (hUpper r)
  rw [hSame] at hGP
  have hq : 0 ≤ q := sub_nonneg.mpr hGP.2
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hCritical₁ := dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl
  have hCritical₂ := dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl
  have hExact : finiteDysonPhase t a x (S r) = ca-(q:ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.ofReal_re]
      dsimp only [q]
      ring
    · simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
      exact hGP.1
  have hW : finiteDysonPhase t a x (S r) = dysonCriticalPhase x ht a+(((-1:ℝ)*q:ℝ):ℂ) := by
    rw [hCritical₁,hExact]
    push_cast
    ring
  have hZ : finiteDysonPhase t b x (S r) = dysonCriticalPhase x ht b-(((-1:ℝ)*R:ℝ):ℂ) := by
    rw [hCritical₂,hPhase r]
    dsimp only [R]
    push_cast
    ring
  have hGap := (dyson_mixed_steep_commonCap_sum_phase_gap x ht hv₁ hv₂ hMass₁ hMass₂
    rfl rfl hP hN hT hInv hA hAP hX ha hb hShift hq hR
      (show (P^2)⁻¹ ≤ q+R by dsimp only [R]; linarith only [hCut,hq])
      (σ := -1) (by norm_num) hW hZ).1
  rw [sub_self,norm_zero] at hGap
  have hε := (inverse_square_phase_cutoff_mem hP).1
  dsimp only [R] at hGap
  linarith only [hGap,hCut,hq,hε]

theorem dyson_mixed_radial_graph_rightCut_iff_pos_of_phase_cutoff {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P B : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : VerticalGraph) (hBound : ∀ y, |(G.path y).re| ≤ B)
    (hGraph : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S : ℝ → ℂ) (hCont : Continuous S) (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) {r : ℝ}
    (hCut : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*r^2/2) :
    (G.path (S r).im).re < (S r).re ↔ 0 < r := by
  let g (q : ℝ) := (S q).re-(G.path (S q).im).re
  have hGCont : Continuous g :=
    (Complex.continuous_re.comp hCont).sub
      (Complex.continuous_re.comp (G.continuous_path.comp (Complex.continuous_im.comp hCont)))
  have hPos : ∀ᶠ q in atTop, 0 < g q := by
    filter_upwards [hRight.eventually_ge_atTop (B+1)] with q hq
    have hB := (abs_le.mp (hBound (S q).im)).2
    dsimp only [g]
    linarith only [hq,hB]
  have hNeg : ∀ᶠ q in atBot, g q < 0 := by
    filter_upwards [(tendsto_atBot.mp hLeft) (-B-1)] with q hq
    have hB := (abs_le.mp (hBound (S q).im)).1
    dsimp only [g]
    linarith only [hq,hB]
  have hr0 : r ≠ 0 := by
    intro hZero
    rw [hZero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] at hCut
    exact (inverse_square_phase_cutoff_mem hP).1.not_ge hCut
  have hNo (q : ℝ) (hSquare : r^2 ≤ q^2) : g q ≠ 0 := by
    have hCutQ : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*q^2/2 :=
      hCut.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare (norm_nonneg _)) (by norm_num))
    exact sub_ne_zero.mpr (dyson_mixed_radial_graph_ne_of_phase_cutoff x ht hv₁ hv₂ hMass₁ hMass₂
      hP hN hT hInv hA hAP hX ha hb hShift G hGraph S hUpper hPhase hCutQ).symm
  by_cases hr : 0 < r
  · have hGR : 0 < g r := pos_of_continuous_nonzero_right_tail hGCont
      (fun q hq => hNo q ((sq_le_sq₀ hr.le (hr.le.trans hq)).mpr hq)) hPos
    exact ⟨fun _ => hr,fun _ => sub_pos.mp hGR⟩
  · have hrNeg : r < 0 := lt_of_le_of_ne (le_of_not_gt hr) hr0
    have hGR : g r < 0 := neg_of_continuous_nonzero_left_tail hGCont (fun q hq => by
      apply hNo q
      have h := (sq_le_sq₀ (neg_nonneg.mpr hrNeg.le) (neg_nonneg.mpr (hq.trans hrNeg.le))).mpr (neg_le_neg hq)
      simpa only [neg_sq] using h) hNeg
    exact ⟨fun h => False.elim (not_lt_of_ge (sub_neg.mp hGR).le h),fun h => False.elim (hr h)⟩

end
end AggarwalHuang
