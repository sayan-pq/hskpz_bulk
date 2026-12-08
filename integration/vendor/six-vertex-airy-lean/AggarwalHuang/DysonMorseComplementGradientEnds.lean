import AggarwalHuang.DysonMorseComplementGradientNodes
import AggarwalHuang.CompactZeroControl
import AggarwalHuang.DysonCircularPhaseResidue

/-!
# Genuine vanishing velocity at descending phase ends

A descending branch may approach a source node or complex infinity.
Compactness combines the verified limits at both types of endpoint, so no
endpoint classification or assumed limiting velocity is needed.
-/

namespace AggarwalHuang

open Set Filter Complex
open scoped Topology

noncomputable section

theorem gaussianInverseHeatIntegrand_eq_zero_iff_exists_start {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (w : ℂ) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w=0 ↔
      ∃ i,w=(x i:ℂ) := by
  classical
  constructor
  · intro hZero
    by_contra hNo
    have hNot (i : Fin n) : w ≠ (x i:ℂ) := fun hi => hNo ⟨i,hi⟩
    exact gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E w hNot hZero
  · rintro ⟨i,rfl⟩
    unfold gaussianInverseHeatIntegrand dysonStartingPolynomial
    rw [Lagrange.eval_nodal]
    have hProd : (∏ j : Fin n,((x i:ℂ)-(x j:ℂ)))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hProd,zero_mul]

theorem deriv_finiteDysonPhase_eq_phaseGradient_upper {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) {w : ℂ} (hw : 0 < w.im) :
    deriv (finiteDysonPhase t E x) w=finiteDysonPhaseGradient x t E w := by
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))
  exact (hasDerivAt_finiteDysonPhase x ht E w hSlit).deriv

theorem tendsto_inv_deriv_phase_of_gaussian_image_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    {A : Type*} {l : Filter A} {W : A → ℂ}
    (hUpper : ∀ᶠ a in l,0 < (W a).im)
    (hImage : Tendsto (fun a => gaussianInverseHeatIntegrand
      (dysonStartingPolynomial x) t E (W a)) l (𝓝 0)) :
    Tendsto (fun a => (deriv (finiteDysonPhase t E x) (W a))⁻¹) l (𝓝 0) := by
  have hZero (z : ℂ) (hz : gaussianInverseHeatIntegrand
      (dysonStartingPolynomial x) t E z=0) :
      Tendsto (fun w => (finiteDysonPhaseGradient x t E w)⁻¹) (𝓝[≠] z) (𝓝 0) := by
    obtain ⟨i,rfl⟩ := (gaussianInverseHeatIntegrand_eq_zero_iff_exists_start x t E z).mp hz
    exact tendsto_inv_phaseGradient_at_source_zero x t E i
  have hAvoid : ∀ᶠ a in l,gaussianInverseHeatIntegrand
      (dysonStartingPolynomial x) t E (W a) ≠ 0 := hUpper.mono fun a ha => by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i hi
    have := congrArg Complex.im hi
    simp only [Complex.ofReal_im] at this
    exact ha.ne' this
  have h := tendsto_zero_of_image_zero_and_local_zero_control
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E)
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
    (fun w => (finiteDysonPhaseGradient x t E w)⁻¹)
    (tendsto_inv_phaseGradient_cobounded_zero x ht E) hZero hImage hAvoid
  exact h.congr' (hUpper.mono fun a ha => by
    dsimp only
    rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht E ha])

theorem tendsto_inv_deriv_phase_on_descending_ray_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E θ : ℝ) {A : ℝ}
    (W : Iio A → ℂ) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=(q.val:ℂ)+(θ:ℂ)*I) :
    Tendsto (fun q => (deriv (finiteDysonPhase t E x) (W q))⁻¹) atBot (𝓝 0) :=
  tendsto_inv_deriv_phase_of_gaussian_image_zero x ht E
    (Eventually.of_forall hUpper)
    (tendsto_gaussianInverseHeatIntegrand_phaseRay_atBot x t E θ W hUpper hPhase)

theorem tendsto_inv_deriv_phase_on_descending_positive_branch_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (s : ℂ)
    (W : Ioi (0:ℝ) → ℂ) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=finiteDysonPhase t E x s-(q.val:ℂ)) :
    Tendsto (fun q => (deriv (finiteDysonPhase t E x) (W q))⁻¹) atTop (𝓝 0) := by
  have hVal : Tendsto (fun q : Ioi (0:ℝ) => q.val) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  have hReal : Tendsto (fun q : Ioi (0:ℝ) => (finiteDysonPhase t E x s).re-q.val)
      atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [(tendsto_atTop.mp hVal) ((finiteDysonPhase t E x s).re-b)] with q hq
    linarith only [hq]
  have hImage : Tendsto (fun q => gaussianInverseHeatIntegrand
      (dysonStartingPolynomial x) t E (W q)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := Real.tendsto_exp_atBot.comp hReal
    convert h using 1
    funext q
    rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E (hUpper q),hPhase q,
      Complex.sub_re,Complex.ofReal_re]
    rfl
  exact tendsto_inv_deriv_phase_of_gaussian_image_zero x ht E
    (Eventually.of_forall hUpper) hImage

end
end AggarwalHuang
