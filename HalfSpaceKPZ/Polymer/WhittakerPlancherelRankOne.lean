module

public import HalfSpaceKPZ.Polymer.WhittakerSpectralTransform
import HalfSpaceKPZ.Polymer.FourierPlancherelIntegral
import Mathlib.MeasureTheory.Measure.Module

/-! # Fourier Plancherel for the rank-one Whittaker transform -/

noncomputable section

public section

open MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- The rank-one Whittaker function is a multiplicative character of the sole coordinate. -/
theorem grskComplexWhittakerIntegral_rankOne (β : Fin 1 → ℂ) (d : GRSKAnchorDiag 1) :
    grskComplexWhittakerIntegral β d = Complex.exp (-(β 0*(d 0:ℂ))) := by
  let : IsEmpty (GRSKStrictLowerIndex 1) := ⟨fun p => by
    have h := p.property
    omega⟩
  rw [grskComplexWhittakerIntegral, integral_unique]
  have h : (volume : Measure (GRSKAnchorOff 1)).real Set.univ = 1 := by
    rw [Measure.volume_pi_eq_dirac (default : GRSKAnchorOff 1)]
    simp [measureReal_def]
  rw [h, one_smul, grskComplexSpectralAnchorWeight, grskComplexSpectralPatternExponent]
  have hi (p : Fin 1 × Fin 1) : ¬ p.2 < p.1 := by
    rw [Subsingleton.elim p.2 p.1]
    exact lt_irrefl _
  simp [grskLowerEnergy,grskLowerIncoming,hi,grskColumnType,
    grskDiagonalProduct,grskDiagonalCell,grskExpandAnchorPattern_diag]

/-- The singleton Sklyanin measure is Lebesgue measure divided by (2π). -/
theorem whittakerSklyaninMeasure_rankOne :
    whittakerSklyaninMeasure 0 = ENNReal.ofReal ((2*Real.pi)⁻¹) • volume := by
  rw [whittakerSklyaninMeasure, ← withDensity_const]
  congr 1
  funext ξ
  congr 1
  have hprod : (∏ p : Fin 1 × Fin 1, if p.1 = p.2 then (1:ℝ) else
      ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    rw [ite_eq_left (Subsingleton.elim p.1 p.2)]
  rw [hprod]
  simp [div_eq_mul_inv]

private def rankOneLogCoordinate : GRSKAnchorDiag 1 ≃ᵐ ℝ :=
  MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)

private theorem measurePreserving_rankOneLogCoordinate :
    MeasurePreserving rankOneLogCoordinate volume volume :=
  volume_preserving_piUnique _

private theorem rankOneTransform_eq_fourier (F : GRSKAnchorDiag 1 → ℂ) (ξ : Fin 1 → ℝ) :
    grskWhittakerTransform F ξ =
      𝓕 (F ∘ rankOneLogCoordinate.symm) (-(2*Real.pi)⁻¹*ξ 0) := by
  rw [grskWhittakerTransform,Real.fourier_real_eq_integral_exp_smul,
    ← measurePreserving_rankOneLogCoordinate.integral_comp'
      (fun x => Complex.exp ((↑(-2*Real.pi*x*(-(2*Real.pi)⁻¹*ξ 0)):ℂ)*Complex.I) •
        (F ∘ rankOneLogCoordinate.symm) x)]
  apply integral_congr_ae
  filter_upwards with d
  simp only [grskComplexWhittakerIntegral_rankOne,← Complex.exp_conj,map_neg,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,neg_mul,neg_neg,Function.comp_apply,MeasurableEquiv.symm_apply_apply,
    smul_eq_mul]
  rw [mul_comm (F d)]
  congr 2
  change ((ξ 0:ℂ)*Complex.I)*(d 0:ℂ) =
    ((2*Real.pi*d 0*((2*Real.pi)⁻¹*ξ 0):ℝ):ℂ)*Complex.I
  have he : 2*Real.pi*d 0*((2*Real.pi)⁻¹*ξ 0) = ξ 0*d 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  rw [he, Complex.ofReal_mul]
  ring

private theorem integrable_of_rankOne_test {F : GRSKAnchorDiag 1 → ℂ} (hF : MemLp F 2)
    {ξ : Fin 1 → ℝ} (h :
      Integrable (fun d => F d*conj (grskComplexWhittakerIntegral (fun j => (ξ j:ℂ)*Complex.I) d))) :
    Integrable F := by
  apply (integrable_norm_iff hF.aestronglyMeasurable).mp
  refine h.norm.congr (ae_of_all _ (fun d => ?_))
  simp [grskComplexWhittakerIntegral_rankOne,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

private theorem integral_classicalFourier_mul_conj {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hf₂ : MemLp f 2) (hg₂ : MemLp g 2) :
    (∫ x, 𝓕 f x*conj (𝓕 g x)) = ∫ x, f x*conj (g x) := by
  have h := Lp.inner_fourier_eq (hg₂.toLp g) (hf₂.toLp f)
  rw [L2.inner_def,L2.inner_def] at h
  have hl : (fun x => 𝓕 f x*conj (𝓕 g x)) =ᵐ[volume]
      (fun x => ⟪(𝓕 (hg₂.toLp g)) x,(𝓕 (hf₂.toLp f)) x⟫_ℂ) := by
    filter_upwards [ae_fourier_integral_eq_Lp hf hf₂,ae_fourier_integral_eq_Lp hg hg₂] with x hx hy
    rw [hx,hy]
    rfl
  have hr : (fun x => f x*conj (g x)) =ᵐ[volume]
      (fun x => ⟪(hg₂.toLp g) x,(hf₂.toLp f) x⟫_ℂ) := by
    filter_upwards [hf₂.coeFn_toLp,hg₂.coeFn_toLp] with x hx hy
    rw [hx,hy]
    rfl
  rwa [integral_congr_ae hl,integral_congr_ae hr]

/-- The existing Whittaker Plancherel statement in rank one follows from Fourier Plancherel. -/
theorem grskWhittakerPlancherel_rankOne : GRSKWhittakerPlancherel 0 := by
  intro F G hF hG hI
  have hp : 0 < 2*Real.pi := by positivity
  have hd : ENNReal.ofReal ((2*Real.pi)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne'
  rw [whittakerSklyaninMeasure_rankOne,Measure.ae_ennreal_smul_measure_eq hd] at hI
  obtain ⟨ξ,hξF,hξG⟩ := hI.exists
  let f := F ∘ rankOneLogCoordinate.symm
  let g := G ∘ rankOneLogCoordinate.symm
  have he := measurePreserving_rankOneLogCoordinate.symm
  have hf₂ : MemLp f 2 := hF.comp_measurePreserving he
  have hg₂ : MemLp g 2 := hG.comp_measurePreserving he
  have hf : Integrable f := he.integrable_comp_of_integrable (integrable_of_rankOne_test hF hξF)
  have hg : Integrable g := he.integrable_comp_of_integrable (integrable_of_rankOne_test hG hξG)
  rw [← he.integral_comp' (fun d => F d*conj (G d))]
  change (∫ x : ℝ, f x*conj (g x)) = _
  rw [← integral_classicalFourier_mul_conj hf hg hf₂ hg₂, whittakerSklyaninMeasure_rankOne,
    integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]
  simp_rw [rankOneTransform_eq_fourier]
  let H (x : ℝ) := 𝓕 f x*conj (𝓕 g x)
  let k := -(2*Real.pi)⁻¹
  change (∫ x : ℝ, H x) = (2*Real.pi)⁻¹ • ∫ ξ : Fin 1 → ℝ, H (k * rankOneLogCoordinate ξ)
  rw [measurePreserving_rankOneLogCoordinate.integral_comp' (fun x => H (k*x)),
    Measure.integral_comp_mul_left,smul_smul]
  have hk : |k⁻¹| = 2*Real.pi := by simp [k,abs_of_pos hp]
  rw [hk, inv_mul_cancel₀ hp.ne',one_smul]

end HalfSpaceKPZ.Polymer
