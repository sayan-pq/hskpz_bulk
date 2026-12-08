import AggarwalHuang.DysonGlobalSteepMorseEndpoint
import AggarwalHuang.DysonGlobalSteepHeight

/-!
# Constructed global steep branches with quantitative height

The actual Morse inverse and unit steep directions supply the local
branch. Covering continuation, regular-lift uniqueness and the clipped
height estimate construct a global branch with its saddle endpoint
and a universal exponential height lower bound.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_global_steep_branch_with_height {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hσ : σ=1 ∨ σ= -1) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ), (∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s+(q.val:ℂ)*(σ:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      (∀ q,(Real.sqrt t/4)*Real.exp (-4*q.val) ≤ (W q).im) := by
  intro P s
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,hb,hc,hDes,hAsc,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  have hDirection : ∃ d : ℂ,‖d‖=1 ∧
      dysonSaddleHessian x u v*d^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    rcases hσ with h|h
    · refine ⟨c,hc,?_⟩
      simpa only [h,one_mul] using hAsc
    · refine ⟨b,hb,?_⟩
      simpa only [h,neg_one_mul,Complex.ofReal_neg] using hDes
  obtain ⟨d,hd,hD⟩ := hDirection
  obtain ⟨W,hUpper,hPhase,hInj,-,hEndpoint⟩ :=
    exists_dyson_global_steep_branch_from_morse x ht hv hMass k hHalf hσ hG hSrc hTarget d hd hD
  exact ⟨W,hUpper,hPhase,hInj,hEndpoint,fun q =>
    dyson_global_steep_branch_height_lower_bound x ht hv hMass k hHalf hσ W hUpper hPhase hEndpoint q⟩

end
end AggarwalHuang
