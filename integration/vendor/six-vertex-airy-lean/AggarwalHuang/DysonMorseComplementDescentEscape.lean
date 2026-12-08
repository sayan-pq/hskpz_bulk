import AggarwalHuang.DysonMorseComplementHighDescent

/-!
# Descending phase curves away from the real axis escape infinity

The entire inverse-heat integrand has only real source zeros. Its norm
has a positive minimum on every compact set at positive height. An
actual descending phase curve above a high seed therefore escapes all
compact sets; no endpoint classification is assumed.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem tendsto_norm_atTop_of_gaussian_image_zero_and_height_lower_bound
    {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) {h : ℝ} (hh : 0 < h)
    {A : Type*} {l : Filter A} {W : A → ℂ}
    (hImage : Tendsto (fun q => gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q)) l (𝓝 0))
    (hHeight : ∀ᶠ q in l,h ≤ (W q).im) :
    Tendsto (fun q => ‖W q‖) l atTop := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hF : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  apply tendsto_atTop.mpr
  intro R
  let K : Set ℂ := Metric.closedBall 0 R ∩ {w | h ≤ w.im}
  have hKC : IsCompact K := (isCompact_closedBall (0:ℂ) R).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hPos (w : ℂ) (hw : w ∈ K) : 0 < ‖F w‖ := by
    apply norm_pos_iff.mpr
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    have hIm := congrArg Complex.im he
    simp only [Complex.ofReal_im] at hIm
    exact (not_le_of_gt hh) (hIm ▸ hw.2)
  obtain ⟨δ,hδ,hLower⟩ := hKC.exists_forall_le' hF.norm.continuousOn hPos
  have hSmall : ∀ᶠ q in l,‖F (W q)‖ < δ := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hImage δ hδ
  filter_upwards [hSmall,hHeight] with q hq hy
  by_contra hNot
  have hMem : W q ∈ K := ⟨by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (lt_of_not_ge hNot).le,hy⟩
  exact (not_le_of_gt hq) (hLower (W q) hMem)

theorem tendsto_gaussian_image_on_descending_positive_branch_zero {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (s : ℂ) (W : Ioi (0:ℝ) → ℂ)
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=finiteDysonPhase t E x s-(q.val:ℂ)) :
    Tendsto (fun q => gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q)) atTop (𝓝 0) := by
  have hVal : Tendsto (fun q : Ioi (0:ℝ) => q.val) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  have hReal : Tendsto (fun q : Ioi (0:ℝ) => (finiteDysonPhase t E x s).re-q.val) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [(tendsto_atTop.mp hVal) ((finiteDysonPhase t E x s).re-b)] with q hq
    linarith only [hq]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := Real.tendsto_exp_atBot.comp hReal
  convert h using 1
  funext q
  rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E (hUpper q),hPhase q,
    Complex.sub_re,Complex.ofReal_re]
  rfl

theorem tendsto_norm_dyson_descending_branch_atTop_of_high_seed {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (q₀ : Ioi (0:ℝ)) (hSeed : Real.sqrt ((m+1:ℕ)*t) < (W q₀).im) :
    Tendsto (fun q => ‖W q‖) atTop atTop := by
  apply tendsto_norm_atTop_of_gaussian_image_zero_and_height_lower_bound x t
    (dysonGraphEdge t x u v) (hUpper q₀)
    (tendsto_gaussian_image_on_descending_positive_branch_zero x t (dysonGraphEdge t x u v)
      (stieltjesSpectralPoint u v) W hUpper hPhase)
  filter_upwards [eventually_ge_atTop q₀] with q hq
  exact dyson_descending_branch_im_ge_of_high_seed x ht hv hMass W hUpper hPhase q₀ hSeed hq

end
end AggarwalHuang
