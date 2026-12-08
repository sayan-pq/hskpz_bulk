import AggarwalHuang.ThinRectangleComparison
import AggarwalHuang.InverseHeightLinearizationBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential comparison for inverse-height solutions
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem inverseHeightEquation_thinRectangle_exp_bound
    {F G : ℝ × ℝ → ℝ} {ε B L r : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hF : ContinuousOn F (closedThinRectangle L)) (hG : ContinuousOn G (closedThinRectangle L))
    (hF₂ : ContDiffOn ℝ 2 F (thinRectangle L)) (hG₂ : ContDiffOn ℝ 2 G (thinRectangle L))
    (hFEq : ∀ p ∈ thinRectangle L, SatisfiesInverseHeightEquation F p)
    (hGEq : ∀ p ∈ thinRectangle L, SatisfiesInverseHeightEquation G p)
    (hFy : ∀ p ∈ thinRectangle L, ε ≤ |inverseHeightPartialY F p|)
    (hGy : ∀ p ∈ thinRectangle L, ε ≤ |inverseHeightPartialY G p|)
    (hGyy : ∀ p ∈ thinRectangle L, |inverseHeightSecondY G p| ≤ B)
    (hFB : ∀ p ∈ closedThinRectangle L, |F p| ≤ B)
    (hGB : ∀ p ∈ closedThinRectangle L, |G p| ≤ B)
    (hSides : ∀ p ∈ closedThinRectangle L, p.1 = 0 ∨ p.1 = L⁻¹ → F p = G p) :
    ∀ p ∈ closedThinRectangle L, r-1 ≤ p.2 → p.2 ≤ 1-r →
      |F p-G p| ≤ 8*B*Real.exp
        (-(L/(2*(Real.pi^2*ε⁻¹^4+4*Real.pi^2*B*ε⁻¹^5+1)))*r) := by
  have hOpen : IsOpen (thinRectangle L) := isOpen_Ioo.prod isOpen_Ioo
  have h := verticalDriftEllipticOperator_thinRectangle_abs (r := r)
    (U := fun p => F p-G p) (a := inverseHeightLinearizedDiffusion F)
    (b := inverseHeightLinearizedDrift F G) (A := Real.pi^2*ε⁻¹^4)
    (D := 4*Real.pi^2*B*ε⁻¹^5) (by positivity) (by positivity) hL (by positivity : 0 ≤ 2*B)
    (hF.sub hG) (hF₂.sub hG₂)
    (fun p hp => inverseHeightLinearizedDiffusion_bounds hε (hFy p hp))
    (fun p hp => inverseHeightLinearizedDrift_bound hε (hFy p hp) (hGy p hp) (hGyy p hp))
    (fun p hp => inverseHeightEquation_difference_linearized
      (hF₂.contDiffAt (hOpen.mem_nhds hp)) (hG₂.contDiffAt (hOpen.mem_nhds hp))
      (hFEq p hp) (hGEq p hp)
      (abs_pos.mp (hε.trans_le (hFy p hp)))
      (abs_pos.mp (hε.trans_le (hGy p hp))))
    (fun p hp hs => sub_eq_zero.mpr (hSides p hp hs)) (fun p hp _ =>
      (abs_sub (F p) (G p)).trans (add_le_add (hFB p hp) (hGB p hp) |>.trans_eq (by ring)))
  simpa only [show (4:ℝ)*(2*B)=8*B by ring] using h

end

end AggarwalHuang
