import AggarwalHuang.DysonPhaseRayLimits
import AggarwalHuang.DysonHalfPhaseGradientDefect

/-!
# The true inverse phase gradient vanishes at complex infinity

The linear term dominates the finite reciprocal sum. Consequently actual
ascending phase rays have vanishing reciprocal-gradient velocity at their
infinite endpoint, without a velocity-limit premise.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def finiteDysonPhaseGradient {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (w : ℂ) : ℂ :=
  (w-(E:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹

theorem exists_large_norm_phaseGradient_lower_bound {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) :
    ∃ R : ℝ,0 < R ∧ ∀ w : ℂ,R ≤ ‖w‖ → ‖w‖/(2*t) ≤ ‖finiteDysonPhaseGradient x t E w‖ := by
  let A := ∑ i,|x i|
  let R := max (A+1) (2*(|E|+t*(n:ℝ))+1)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hx (i : Fin n) : |x i| ≤ A := Finset.single_le_sum
    (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  refine ⟨R,lt_of_lt_of_le (by linarith only [hA]) (le_max_left _ _),?_⟩
  intro w hw
  let S := ∑ i,(w-(x i:ℂ))⁻¹
  let G := finiteDysonPhaseGradient x t E w
  have hWSource : A+1 ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hWLarge : 2*(|E|+t*(n:ℝ))+1 ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hInv (i : Fin n) : ‖(w-(x i:ℂ))⁻¹‖ ≤ 1 := by
    have hTri := norm_add_le (w-(x i:ℂ)) (x i:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hTri
    have hDist : 1 ≤ ‖w-(x i:ℂ)‖ := by linarith only [hTri,hWSource,hx i]
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hDist
  have hS : ‖S‖ ≤ (n:ℝ) := by
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hInv i)).trans_eq (by simp))
  have hFirst : ‖w-(E:ℂ)‖/t ≤ ‖G‖+(n:ℝ) := by
    have h := norm_sub_le G S
    have hEq : G-S=(w-(E:ℂ))/(t:ℂ) := by dsimp only [G,S,finiteDysonPhaseGradient]; ring
    rw [hEq,norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le] at h
    linarith only [h,hS]
  have hTri := norm_add_le (w-(E:ℂ)) (E:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hTri
  have hMul := (div_le_iff₀ ht).mp hFirst
  apply (div_le_iff₀ (mul_pos (by norm_num) ht)).mpr
  change ‖w‖ ≤ ‖G‖*(2*t)
  nlinarith only [hMul,hTri,hWLarge]

theorem tendsto_norm_phaseGradient_cobounded_atTop {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) :
    Tendsto (fun w : ℂ => ‖finiteDysonPhaseGradient x t E w‖) (Bornology.cobounded ℂ) atTop := by
  obtain ⟨R,-,hR⟩ := exists_large_norm_phaseGradient_lower_bound x ht E
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [eventually_cobounded_le_norm (max R (2*t*M))] with w hw
  have hBound := hR w ((le_max_left _ _).trans hw)
  have hLarge : 2*t*M ≤ ‖w‖ := (le_max_right _ _).trans hw
  exact (le_div_iff₀ (by positivity : 0 < 2*t)).mpr (by nlinarith only [hLarge]) |>.trans hBound

theorem tendsto_inv_phaseGradient_cobounded_zero {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) :
    Tendsto (fun w : ℂ => (finiteDysonPhaseGradient x t E w)⁻¹)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  exact tendsto_inv_atTop_zero.comp (tendsto_norm_phaseGradient_cobounded_atTop x ht E)

theorem tendsto_inv_deriv_phase_on_ascending_ray_zero {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E θ : ℝ) {A : ℝ} (W : Ioi A → ℂ)
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=(q.val:ℂ)+(θ:ℂ)*I) :
    Tendsto (fun q => (deriv (finiteDysonPhase t E x) (W q))⁻¹) atTop (𝓝 0) := by
  have hNorm := tendsto_norm_phaseRay_atTop x t E θ W hUpper hPhase
  have hEscape : Tendsto W atTop (Bornology.cobounded ℂ) := tendsto_norm_atTop_iff_cobounded.mp hNorm
  have h := (tendsto_inv_phaseGradient_cobounded_zero x ht E).comp hEscape
  have hEq (q : Ioi A) : deriv (finiteDysonPhase t E x) (W q)=finiteDysonPhaseGradient x t E (W q) := by
    have hSlit (i : Fin n) : W q-(x i:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (hUpper q).ne'))
    exact (hasDerivAt_finiteDysonPhase x ht E (W q) hSlit).deriv
  simpa only [hEq,Function.comp_def] using h

end
end AggarwalHuang
