module

public import HalfSpaceKPZ.Polymer.WhittakerBumpStadeIntegrability
public import HalfSpaceKPZ.Polymer.WhittakerOddBoundaryAbsolute
public import HalfSpaceKPZ.Polymer.WhittakerTerminalBranching

/-! # Bump–Stade pairing of adjacent ranks with one coordinate fixed -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 350000

@[expose] def whittakerPinnedUpper {n : ℕ} (α : Fin (n+2) → ℂ)
    (y : Fin (n+1) → ℝ) : ℂ :=
  grskComplexWhittakerIntegral (fun i ↦ -α i)
    (fun i ↦ -Fin.snoc (α := fun _ ↦ ℝ) y 0 i)

theorem measurable_whittakerPinnedUpper {n : ℕ} (α : Fin (n+2) → ℂ) :
    Measurable (whittakerPinnedUpper α) := by
  apply (measurable_grskComplexWhittakerIntegral _).comp
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last,neg_zero]
    exact measurable_const
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_neg

theorem whittakerPinnedUpper_eq_integral {n : ℕ} (α : Fin (n+2) → ℂ)
    (y : Fin (n+1) → ℝ) :
    whittakerPinnedUpper α y =
      ∫ z : Fin (n+1) → ℝ, whittakerTerminalLaplace 1 (whittakerLogCoordinates z) *
        whittakerBaxterKernel (α (Fin.last (n+1))) (whittakerLogCoordinates y) (whittakerLogCoordinates z) *
          grskComplexWhittakerIntegral (fun i ↦ -α i.castSucc) (fun i ↦ -z i) := by
  have hRank := rank_step_log_integral (fun i ↦ -α i) (Fin.snoc (α := fun _ ↦ ℝ) y 0)
  symm
  simp_rw [whittakerBaxter_absorb_terminal _ zero_lt_one,log_one,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,one_mul]
  exact hRank

/-- Fixing the last coordinate of the upper Whittaker function at one
gives the adjacent-rank Gamma product on the positive overlap strip. -/
theorem whittakerPinnedUpper_pairing {n : ℕ}
    (α : Fin (n+2) → ℂ) (β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) :
    let W (β : Fin (n+1) → ℂ) (y : Fin (n+1) → ℝ) :=
      grskComplexWhittakerIntegral (fun i ↦ -β i) (fun i ↦ -y i)
    Integrable (fun y ↦ whittakerPinnedUpper α y*W β y) ∧
      (∫ y, whittakerPinnedUpper α y*W β y) = ∏ i, ∏ j, Complex.Gamma (α i+β j) := by
  intro W
  let X := Fin (n+1) → ℝ
  let a := α (Fin.last (n+1))
  let α' (i : Fin (n+1)) := α i.castSucc
  let B (z : X) := whittakerTerminalLaplace 1 (whittakerLogCoordinates z)
  let Q (p : ℂ) (y z : X) := whittakerBaxterKernel p (whittakerLogCoordinates y) (whittakerLogCoordinates z)
  let F (z : X × X) := (B z.1*W α' z.1)*(Q a z.2 z.1*W β z.2)
  let G := ∏ j, Complex.Gamma (a+β j)
  let C := ∏ j, Real.Gamma (a.re+(β j).re)
  let β₀ (j : Fin (n+1)) : ℂ := ((β j).re:ℂ)
  have hStrip (j : Fin (n+1)) : 0 < (a-(-β j)).re := by
    rw [sub_neg_eq_add]
    exact h (Fin.last (n+1)) j
  have hEig (z : X) := integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n a (fun i ↦ -β i) hStrip z
  have mW (c : Fin (n+1) → ℂ) : Measurable (W c) :=
    (measurable_grskComplexWhittakerIntegral (fun i ↦ -c i)).comp (measurable_neg (G := X))
  have mB : Measurable B := (continuous_whittakerTerminalLaplace_logs 1).measurable
  have mQbase : Measurable (fun z : X × X ↦ Q a z.1 z.2) :=
    (continuous_whittakerBaxterKernel_logs (n := n+1) a).measurable
  have mQ : Measurable (fun z : X × X ↦ Q a z.2 z.1) := by
    change Measurable ((fun z : X × X ↦ Q a z.1 z.2) ∘ Prod.swap)
    exact mQbase.comp measurable_swap
  have mF : Measurable F := by
    unfold F
    exact ((mB.mul (mW α')).comp (measurable_fst : Measurable (Prod.fst : X × X → X))).mul
      (mQ.mul ((mW β).comp (measurable_snd : Measurable (Prod.snd : X × X → X))))
  have hB (z : X) : B z = (exp (-1*exp (-z (Fin.last n))):ℂ) := by
    unfold B whittakerTerminalLaplace whittakerLogCoordinates
    rw [exp_neg,div_eq_mul_inv,Complex.ofReal_exp]
  have hMain (c : Fin (n+1) → ℂ) (hc : ∀ i j, 0 < (α' i+c j).re) :
      Integrable (fun z : X ↦ B z*W α' z*W c z) := by
    have hi := integrable_grskComplexBumpStade_southeast_laplace α' c hc zero_lt_one
    have hp := (Measure.measurePreserving_neg (volume : Measure X)).integrable_comp_of_integrable hi
    apply hp.congr
    exact ae_of_all _ fun z ↦ by
      change (exp (-1*exp (-z (Fin.last n))):ℂ)*W c z*W α' z = _
      rw [← hB]
      ring
  have hF : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff mF.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun z ↦ ?_
      change Integrable (fun y : X ↦ (B z*W α' z)*(Q a y z*W β y))
      exact (hEig z).1.const_mul (B z*W α' z)
    have hb₀ (i j : Fin (n+1)) : 0 < (α' i+β₀ j).re := by
      simpa only [α',β₀,Complex.add_re,Complex.ofReal_re] using h i.castSucc j
    apply ((hMain β₀ hb₀).norm.const_mul C).mono'
      mF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hEq (y : X) : ‖Q a y z‖ = ‖Q (a.re:ℂ) y z‖ := by
      apply Complex.ofReal_injective
      rw [ofReal_norm_whittakerBaxterKernel,ofReal_norm_whittakerBaxterKernel,Complex.ofReal_re]
    have hBound := integral_whittakerAdjointBaxter_norm_le a.re (fun i ↦ -β i)
      (fun i ↦ by simpa only [Complex.neg_re,sub_neg_eq_add,Complex.add_re] using h _ i) z
    have hZ : (∫ y : X, ‖F (z,y)‖) = ‖B z*W α' z‖*(∫ y : X, ‖Q (a.re:ℂ) y z*W β y‖) := by
      change (∫ y : X, ‖(B z*W α' z)*(Q a y z*W β y)‖) = _
      simp_rw [norm_mul (B z*W α' z),norm_mul (Q a _ _),hEq,← norm_mul (Q (a.re:ℂ) _ _),integral_const_mul]
    rw [hZ]
    calc
      _ ≤ ‖B z*W α' z‖*(C*‖W β₀ z‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [C,W,Q,β₀,Complex.neg_re,sub_neg_eq_add,Complex.ofReal_neg] using hBound
      _ = _ := by rw [norm_mul (B z*W α' z)]; ring
  have hFiber (y : X) : (∫ z : X, F (z,y)) = whittakerPinnedUpper α y*W β y := by
    rw [whittakerPinnedUpper_eq_integral,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      change (B z*W α' z)*(Q a y z*W β y) = (B z*Q a y z*W α' z)*W β y
      ring)
  refine ⟨hF.integral_prod_right.congr (ae_of_all _ hFiber),?_⟩
  simp_rw [← hFiber]
  rw [← integral_integral_swap (f := fun z y ↦ F (z,y)) hF]
  have hZ (z : X) : (∫ y : X, F (z,y)) = G*(B z*W α' z*W β z) := by
    change (∫ y : X, (B z*W α' z)*(Q a y z*W β y)) = _
    rw [integral_const_mul]
    have hG : (∫ y : X, Q a y z*W β y) = G*W β z := by
      simpa only [sub_neg_eq_add] using (hEig z).2
    rw [hG]
    ring
  simp_rw [hZ,integral_const_mul]
  have hBS := integral_grskComplexWhittaker_mul_southeast_laplace α' β (fun i j ↦ h i.castSucc j) zero_lt_one
  let E := MeasurableEquiv.neg X
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg volume
  have hH := hE.integral_comp'
    (fun d : X ↦ (exp (-1*exp (d (Fin.last n))):ℂ) *
      grskComplexWhittakerIntegral (fun i ↦ -β i) d * grskComplexWhittakerIntegral (fun i ↦ -α' i) d)
  simp only [log_one,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul] at hBS
  have he : (∫ z : X, B z*W α' z*W β z) =
      ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (α' p.1+β p.2) := by
    rw [← hBS,← hH]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      change B z*W α' z*W β z = (exp (-1*exp (-z (Fin.last n))):ℂ)*W β z*W α' z
      rw [← hB]
      ring)
  rw [he,Fintype.prod_prod_type (fun p : Fin (n+1) × Fin (n+1) ↦ Complex.Gamma (α' p.1+β p.2)),
    Fin.prod_univ_castSucc (fun i : Fin (n+2) ↦ ∏ j, Complex.Gamma (α i+β j))]
  exact mul_comm G (∏ i, ∏ j, Complex.Gamma (α' i+β j))

end HalfSpaceKPZ.Polymer
