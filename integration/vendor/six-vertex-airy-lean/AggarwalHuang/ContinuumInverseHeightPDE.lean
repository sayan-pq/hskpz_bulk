import AggarwalHuang.ContinuumCharacteristicBurgers

/-!
# The inverse-height equation yields the complex Burgers equation

The elliptic equation for the inverted height is written in rank
coordinates. Pulling density and velocity back by the inverted height
gives the two real equations in physical coordinates. Their complex
combination is Lemma 8.11.
-/

namespace AggarwalHuang

open Filter Complex
open scoped Topology

noncomputable section

def liquidComplexSlope (u ρ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℂ :=
  (u q:ℂ) + (Real.pi:ℂ)*Complex.I*(ρ q:ℂ)

/-- The change of coordinates from the elliptic inverse-height equation
(8.15) to the two real equations underlying (8.9). -/
theorem liquid_equations_of_elliptic_inverseHeight
    {G Gₜ Gᵧ u ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {DG DGₜ DGᵧ Du Dρ : (ℝ × ℝ) →L[ℝ] ℝ}
    (hG : HasFDerivAt G DG p) (hGt : HasFDerivAt Gₜ DGₜ p)
    (hGy : HasFDerivAt Gᵧ DGᵧ p) (hGy0 : Gᵧ p ≠ 0)
    (hDt : DG (1,0) = Gₜ p) (hDy : DG (0,1) = Gᵧ p)
    (hMixed : DGₜ (0,1) = DGᵧ (1,0))
    (hElliptic : DGₜ (1,0) + Real.pi^2*(Gᵧ p)⁻¹^4*DGᵧ (0,1) = 0)
    (hu : HasFDerivAt u Du (p.1,G p)) (hρ : HasFDerivAt ρ Dρ (p.1,G p))
    (hUeq : (fun q : ℝ × ℝ => u (q.1,G q)) =ᶠ[𝓝 p] Gₜ)
    (hΡeq : (fun q : ℝ × ℝ => ρ (q.1,G q)) =ᶠ[𝓝 p] (fun q => -(Gᵧ q)⁻¹)) :
    Du (1,0) + u (p.1,G p)*Du (0,1) = Real.pi^2*ρ (p.1,G p)*Dρ (0,1) ∧
      Dρ (1,0) + u (p.1,G p)*Dρ (0,1) + ρ (p.1,G p)*Du (0,1) = 0 := by
  let Φ (q : ℝ × ℝ) := (q.1,G q)
  let J := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod DG
  have hΦ : HasFDerivAt Φ J p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hG
  have huv := ((hu.comp p hΦ).congr_of_eventuallyEq hUeq.symm).unique hGt
  have hInv := (((hasDerivAt_inv hGy0).neg).hasFDerivAt).comp p hGy
  have hρv := ((hρ.comp p hΦ).congr_of_eventuallyEq hΡeq.symm).unique hInv
  have hU : u (p.1,G p) = Gₜ p := hUeq.eq_of_nhds
  have hR : ρ (p.1,G p) = -(Gᵧ p)⁻¹ := hΡeq.eq_of_nhds
  have huT : Du (1,0) + u (p.1,G p)*Du (0,1) = DGₜ (1,0) := by
    have hh := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (1,0)) huv
    change Du (1,DG (1,0)) = DGₜ (1,0) at hh
    rw [realPairContinuousLinearMap_apply Du (1,DG (1,0))] at hh
    simpa only [one_smul,smul_eq_mul,one_mul,hDt,← hU] using hh
  have huY : Gᵧ p*Du (0,1) = DGₜ (0,1) := by
    have hh := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (0,1)) huv
    change Du (0,DG (0,1)) = DGₜ (0,1) at hh
    rw [realPairContinuousLinearMap_apply Du (0,DG (0,1))] at hh
    simpa only [zero_smul,zero_add,smul_eq_mul,zero_mul,hDy] using hh
  have hrT : Dρ (1,0) + u (p.1,G p)*Dρ (0,1) = ((Gᵧ p)^2)⁻¹*DGᵧ (1,0) := by
    have hh := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (1,0)) hρv
    change Dρ (1,DG (1,0)) = DGᵧ (1,0) * -(-((Gᵧ p)^2)⁻¹) at hh
    rw [realPairContinuousLinearMap_apply Dρ (1,DG (1,0))] at hh
    simpa only [one_smul,smul_eq_mul,one_mul,hDt,← hU,neg_neg,mul_comm] using hh
  have hrY : Gᵧ p*Dρ (0,1) = ((Gᵧ p)^2)⁻¹*DGᵧ (0,1) := by
    have hh := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (0,1)) hρv
    change Dρ (0,DG (0,1)) = DGᵧ (0,1) * -(-((Gᵧ p)^2)⁻¹) at hh
    rw [realPairContinuousLinearMap_apply Dρ (0,DG (0,1))] at hh
    simpa only [zero_smul,zero_add,smul_eq_mul,zero_mul,hDy,neg_neg,mul_comm] using hh
  have hRhoX : Dρ (0,1) = DGᵧ (0,1)/(Gᵧ p)^3 := by
    apply mul_left_cancel₀ hGy0
    rw [hrY]
    field_simp
  constructor
  · rw [huT,hR,hRhoX]
    have hE : Real.pi^2 * -(Gᵧ p)⁻¹*(DGᵧ (0,1)/(Gᵧ p)^3) =
        -(Real.pi^2*(Gᵧ p)⁻¹^4*DGᵧ (0,1)) := by
      field_simp
    rw [hE]
    linarith only [hElliptic]
  · rw [hrT,hR,← hMixed,← huY]
    field_simp
    ring

/-- Lemma 8.11 from (8.15) and the differentiable inverse-height
coordinates. The two real equations combine with the sign in (8.8). -/
theorem complexBurgers_of_elliptic_inverseHeight
    {G Gₜ Gᵧ u ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {DG DGₜ DGᵧ Du Dρ : (ℝ × ℝ) →L[ℝ] ℝ}
    (hG : HasFDerivAt G DG p) (hGt : HasFDerivAt Gₜ DGₜ p)
    (hGy : HasFDerivAt Gᵧ DGᵧ p) (hGy0 : Gᵧ p ≠ 0)
    (hDt : DG (1,0) = Gₜ p) (hDy : DG (0,1) = Gᵧ p)
    (hMixed : DGₜ (0,1) = DGᵧ (1,0))
    (hElliptic : DGₜ (1,0) + Real.pi^2*(Gᵧ p)⁻¹^4*DGᵧ (0,1) = 0)
    (hu : HasFDerivAt u Du (p.1,G p)) (hρ : HasFDerivAt ρ Dρ (p.1,G p))
    (hUeq : (fun q : ℝ × ℝ => u (q.1,G q)) =ᶠ[𝓝 p] Gₜ)
    (hΡeq : (fun q : ℝ × ℝ => ρ (q.1,G q)) =ᶠ[𝓝 p] (fun q => -(Gᵧ q)⁻¹)) :
    ∃ Df : (ℝ × ℝ) →L[ℝ] ℂ,
      HasFDerivAt (liquidComplexSlope u ρ) Df (p.1,G p) ∧
      Df (1,0) + liquidComplexSlope u ρ (p.1,G p)*Df (0,1) = 0 := by
  have h := liquid_equations_of_elliptic_inverseHeight hG hGt hGy hGy0 hDt hDy hMixed hElliptic hu hρ hUeq hΡeq
  have hu' := Complex.ofRealCLM.hasFDerivAt.comp _ hu
  have hr' := Complex.ofRealCLM.hasFDerivAt.comp _ hρ
  have hF := hu'.add (hr'.const_mul ((Real.pi:ℂ)*Complex.I))
  refine ⟨_,hF,?_⟩
  apply Complex.ext
  · simp [liquidComplexSlope,smul_eq_mul,mul_re,mul_im]
    nlinarith only [h.1]
  · simp [liquidComplexSlope,smul_eq_mul,mul_re,mul_im]
    linear_combination Real.pi * h.2

end

end AggarwalHuang
