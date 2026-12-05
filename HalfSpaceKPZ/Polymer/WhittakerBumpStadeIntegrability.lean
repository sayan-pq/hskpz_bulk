module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterAdjoint
import HalfSpaceKPZ.Polymer.WhittakerSpectralTranslation

/-! # Absolute integrability in the southeast GL Bump–Stade identity -/

noncomputable section

public section

open Filter MeasureTheory Real Finset

namespace HalfSpaceKPZ.Polymer

private theorem integrable_grskComplexBumpStade_northwest {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) :
    Integrable (fun d : GRSKAnchorDiag (n+1) ↦ (exp (-1/exp (d 0)):ℂ) *
      grskComplexWhittakerIntegral β d * grskComplexWhittakerIntegral α d) := by
  let X := GRSKAnchorDiag (n+1)
  let Y := GRSKAnchorOff (n+1)
  let e := grskFullAnchorCoordinates (n+1)
  let G (p : (X × Y) × Y) := (exp (-1/exp (p.1.1 0)):ℂ) *
    grskComplexSpectralAnchorWeight β p.1 * grskComplexSpectralAnchorWeight α (p.1.1,p.2)
  have hPt (x : (Fin (n+1) × Fin (n+1)) → ℝ) :
      G (e x) = grskComplexSpectralFullOutputWeight α β (expArray x) := by
    have hL := grskComplexSpectralPatternExponent_congr β (grskExpandAnchorPattern_full_lower x)
    have hU := grskComplexSpectralPatternExponent_congr α (grskExpandAnchorPattern_full_upper x)
    have hd : (e x).1.1 = fun i ↦ x (i,i) := funext (grskFullAnchorCoordinates_diagonal x)
    unfold G grskComplexSpectralAnchorWeight grskComplexSpectralFullOutputWeight
    rw [hL,hU,hd,Complex.ofReal_exp,Complex.exp_add,Complex.exp_add]
    rfl
  have hMe := measurePreserving_grskFullAnchorCoordinates (n+1)
  have hG : Integrable G ((volume.prod volume).prod volume) := by
    apply (hMe.integrable_comp_emb e.measurableEmbedding).mp
    have hEq : G ∘ e = fun x ↦ grskComplexSpectralFullOutputWeight α β (expArray x) := funext hPt
    rw [hEq]
    exact integrable_grskComplexSpectralFullOutputWeight α β h
  have hF (dq : X × Y) :
      (∫ p : Y, G (dq,p)) = (exp (-1/exp (dq.1 0)):ℂ) *
        grskComplexSpectralAnchorWeight β dq * grskComplexWhittakerIntegral α dq.1 := by
    unfold G grskComplexWhittakerIntegral
    change (∫ p : Y, ((exp (-1/exp (dq.1 0)):ℂ)*grskComplexSpectralAnchorWeight β dq) *
      grskComplexSpectralAnchorWeight α (dq.1,p)) = _
    rw [integral_const_mul]
  have hF' (d : X) :
      (∫ q : Y, (exp (-1/exp (d 0)):ℂ) * grskComplexSpectralAnchorWeight β (d,q) *
          grskComplexWhittakerIntegral α d) =
      (exp (-1/exp (d 0)):ℂ)*grskComplexWhittakerIntegral β d*grskComplexWhittakerIntegral α d := by
    rw [integral_mul_const,integral_const_mul]
    rfl
  have hI := hG.integral_prod_left.integral_prod_left
  simp_rw [hF] at hI
  exact hI.congr (ae_of_all _ fun d ↦ hF' d)

/-- The southeast Bump–Stade integrand is absolutely integrable at any
positive Laplace rate and throughout the full spectral strip. -/
theorem integrable_grskComplexBumpStade_southeast_laplace {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) {r : ℝ} (hr : 0 < r) :
    Integrable (fun d : GRSKAnchorDiag (n+1) ↦ (exp (-r*exp (d (Fin.last n))):ℂ) *
      grskComplexWhittakerIntegral (fun j ↦ -β j) d *
      grskComplexWhittakerIntegral (fun j ↦ -α j) d) := by
  let X := GRSKAnchorDiag (n+1)
  let E := whittakerLogReflectEquiv (n+1)
  let F (d : X) := (exp (-1/exp (d 0)):ℂ) *
    grskComplexWhittakerIntegral β d*grskComplexWhittakerIntegral α d
  let G (d : X) := (exp (-1*exp (d (Fin.last n))):ℂ) *
    grskComplexWhittakerIntegral (fun j ↦ -β j) d*grskComplexWhittakerIntegral (fun j ↦ -α j) d
  have hEq : F ∘ E = G := by
    funext d
    change F (E d) = G d
    have hD : E d = grskReflectedLogDiagonal d := whittakerLogReflectEquiv_apply d
    rw [hD]
    unfold F G
    rw [grskComplexWhittakerIntegral_reflect,grskComplexWhittakerIntegral_reflect]
    simp only [grskReflectedLogDiagonal,Fin.rev_zero,Real.exp_neg,div_inv_eq_mul]
  have hG : Integrable G := by
    rw [← hEq]
    exact (measurePreserving_whittakerLogReflectEquiv (n+1)).integrable_comp_of_integrable
      (integrable_grskComplexBumpStade_northwest α β h)
  let c : X := fun _ ↦ -log r
  let e := (Homeomorph.addRight c).toMeasurableEquiv
  let H (d : X) := (exp (-r*exp (d (Fin.last n))):ℂ) *
    grskComplexWhittakerIntegral (fun j ↦ -β j) d*grskComplexWhittakerIntegral (fun j ↦ -α j) d
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume c
  change Integrable H
  refine (he.integrable_comp_emb e.measurableEmbedding).mp ?_
  let C := Complex.exp (-(log r:ℂ)*((∑ i, α i)+(∑ j, β j)))
  have hH : H ∘ e = fun d : X ↦ C*G d := by
    funext d
    change H (fun i ↦ d i+-log r) = _
    unfold H C G
    rw [grskComplexWhittakerIntegral_translate,grskComplexWhittakerIntegral_translate,exp_add,exp_neg,exp_log hr]
    have hScale : -r*(exp (d (Fin.last n))*r⁻¹) = -1*exp (d (Fin.last n)) := by
      field_simp [hr.ne']
    rw [hScale]
    simp only [Complex.ofReal_neg,neg_neg,Finset.sum_neg_distrib,mul_neg]
    rw [mul_add,Complex.exp_add]
    ring_nf
  rw [hH]
  exact hG.const_mul C

end HalfSpaceKPZ.Polymer
