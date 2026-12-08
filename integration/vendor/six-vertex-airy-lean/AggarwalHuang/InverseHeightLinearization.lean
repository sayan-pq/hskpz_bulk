import AggarwalHuang.LinearEllipticMaximumPrinciple

/-!
# Linearization of the inverse-height equation
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem secondDeriv_sub_of_contDiffAt {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y => f y-g y)) x = deriv (deriv f) x-deriv (deriv g) x := by
  have hNear := hf.eventually (by norm_num)
  have hNear' := hg.eventually (by norm_num)
  have hDer : deriv (fun y => f y-g y) =ᶠ[𝓝 x] (fun y => deriv f y-deriv g y) := by
    filter_upwards [hNear,hNear'] with y hfy hgy
    exact ((hfy.differentiableAt (by norm_num)).hasDerivAt.sub
      (hgy.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [hDer.deriv_eq]
  exact ((contDiffAt_deriv_differentiable hf).hasDerivAt.sub
    (contDiffAt_deriv_differentiable hg).hasDerivAt).deriv

theorem inverseHeightPartialY_sub {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    inverseHeightPartialY (fun q => F q-G q) p = inverseHeightPartialY F p-inverseHeightPartialY G p := by
  have hFy := hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hGy := hG.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact ((hFy.differentiableAt (by norm_num)).hasDerivAt.sub
    (hGy.differentiableAt (by norm_num)).hasDerivAt).deriv

theorem inverseHeightSecondT_sub {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    inverseHeightSecondT (fun q => F q-G q) p = inverseHeightSecondT F p-inverseHeightSecondT G p :=
  secondDeriv_sub_of_contDiffAt
    (hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const))
    (hG.comp p.1 (contDiffAt_id.prodMk contDiffAt_const))

theorem inverseHeightSecondY_sub {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    inverseHeightSecondY (fun q => F q-G q) p = inverseHeightSecondY F p-inverseHeightSecondY G p :=
  secondDeriv_sub_of_contDiffAt
    (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id))
    (hG.comp p.2 (contDiffAt_const.prodMk contDiffAt_id))

theorem verticalDriftEllipticOperator_sub {a b F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    verticalDriftEllipticOperator a b (fun q => F q-G q) p =
      verticalDriftEllipticOperator a b F p-verticalDriftEllipticOperator a b G p := by
  simp only [verticalDriftEllipticOperator,inverseHeightPartialY_sub hF hG,
    inverseHeightSecondT_sub hF hG,inverseHeightSecondY_sub hF hG]
  ring

def inverseHeightLinearizedDiffusion (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.pi^2*(inverseHeightPartialY F p)⁻¹^4

def inverseHeightLinearizedDrift (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let u := inverseHeightPartialY F p
  let v := inverseHeightPartialY G p
  (-Real.pi^2*inverseHeightSecondY G p*
    (u⁻¹*v⁻¹^4+u⁻¹^2*v⁻¹^3+u⁻¹^3*v⁻¹^2+u⁻¹^4*v⁻¹))

theorem inverseHeightEquation_difference_linearized {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (hFEq : SatisfiesInverseHeightEquation F p) (hGEq : SatisfiesInverseHeightEquation G p)
    (hFy : inverseHeightPartialY F p ≠ 0) (hGy : inverseHeightPartialY G p ≠ 0) :
    verticalDriftEllipticOperator (inverseHeightLinearizedDiffusion F)
      (inverseHeightLinearizedDrift F G) (fun q => F q-G q) p = 0 := by
  rw [verticalDriftEllipticOperator,inverseHeightPartialY_sub hF hG,
    inverseHeightSecondT_sub hF hG,inverseHeightSecondY_sub hF hG]
  unfold inverseHeightLinearizedDiffusion inverseHeightLinearizedDrift
  dsimp only
  have hFactor :
      -(inverseHeightPartialY F p)⁻¹*(inverseHeightPartialY G p)⁻¹^4*
          (inverseHeightPartialY F p-inverseHeightPartialY G p)-
        (inverseHeightPartialY F p)⁻¹^2*(inverseHeightPartialY G p)⁻¹^3*
          (inverseHeightPartialY F p-inverseHeightPartialY G p)-
        (inverseHeightPartialY F p)⁻¹^3*(inverseHeightPartialY G p)⁻¹^2*
          (inverseHeightPartialY F p-inverseHeightPartialY G p)-
        (inverseHeightPartialY F p)⁻¹^4*(inverseHeightPartialY G p)⁻¹*
          (inverseHeightPartialY F p-inverseHeightPartialY G p) =
      (inverseHeightPartialY F p)⁻¹^4-(inverseHeightPartialY G p)⁻¹^4 := by
    field_simp [hFy,hGy]
    <;> ring
  unfold SatisfiesInverseHeightEquation at hFEq hGEq
  linear_combination hFEq-hGEq+Real.pi^2*inverseHeightSecondY G p*hFactor

end

end AggarwalHuang
