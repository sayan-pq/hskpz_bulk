import AggarwalHuang.DysonPhaseHighPoints
import AggarwalHuang.DysonPhaseCriticalEndpoint
import AggarwalHuang.DysonMorseComplementSteepBranches

/-!
# A constructed global descent with a genuine high point

An actual fixed-phase point above any prescribed height and below the
critical real phase seeds global descending continuation. Properness
and the singleton critical fiber supply the saddle endpoint.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_global_descent_with_high_point {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (H : ℝ) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),(∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s-(q.val:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      ∃ q₀ : Ioi (0:ℝ),H < (W q₀).im := by
  intro P s
  obtain ⟨w₀,hwH,hwUpper,hwImag,hwReal⟩ := exists_high_upper_point_fixed_phase_below_real_level x ht
    (dysonGraphEdge t x u v) (Real.pi*((k:ℝ)+1/2)) (P s).re H
  let q₀ := (P s).re-(P w₀).re
  have hq₀ : 0 < q₀ := sub_pos.mpr hwReal
  have hStart : P w₀=P s+(q₀:ℂ)*(-1:ℂ) := by
    apply Complex.ext
    · simp only [mul_neg,mul_one,←sub_eq_add_neg,Complex.sub_re,Complex.ofReal_re]
      dsimp only [q₀]
      ring
    · simp only [mul_neg,mul_one,←sub_eq_add_neg,Complex.sub_im,Complex.ofReal_im,sub_zero]
      exact hwImag.trans hHalf.symm
  obtain ⟨W,hBase,hUpper,hPhase,hInj⟩ := exists_dyson_global_steep_branch x ht hv hMass k hHalf
    (Or.inr (rfl : (-1:ℝ)= -1)) hq₀ hwUpper (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hStart)
  have hPhaseMinus (q : Ioi (0:ℝ)) : P (W q)=P s-(q.val:ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,←sub_eq_add_neg] using hPhase q
  refine ⟨W,hUpper,hPhaseMinus,hInj,?_,⟨q₀,hq₀⟩,?_⟩
  · exact dyson_affine_phase_lift_saddle_endpoint x ht hv hMass k hHalf (-1) W hUpper hPhase
  · rw [hBase]
    exact hwH

end
end AggarwalHuang
