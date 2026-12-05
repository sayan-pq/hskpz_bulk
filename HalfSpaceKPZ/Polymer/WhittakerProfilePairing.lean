module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesSpectralDet
public import HalfSpaceKPZ.Polymer.WhittakerNormRecovery
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Pairing the square log-gamma profiles from the Barnes norm integral -/

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate ContDiff

namespace HalfSpaceKPZ.Polymer

/-- The same-side Barnes identity needed for the southeast profile. -/
@[expose] def WhittakerSameSideBarnes {n : ℕ} (b : Fin (n+1) → ℝ) : Prop :=
  (∫ ξ : Fin (n+1) → ℝ, (∏ i, whittakerBarnesGammaProduct b b ((ξ i:ℂ)*Complex.I))
      ∂whittakerSklyaninMeasure n) =
    Complex.exp (-(log 2:ℂ)*((∑ i, (b i:ℂ))+(∑ i, (b i:ℂ))))*
      ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma ((b p.1:ℂ)+(b p.2:ℂ))

private theorem norm_sq_grskWhittakerSouthProfile_physical {n : ℕ} (b : Fin (n+1) → ℝ)
    (hb : ∀ i, 0 < b i) {r : ℝ} (hr : 0 < r) :
    ((∫ d, ‖grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r d‖^2:ℝ):ℂ) =
      Complex.exp (-(log (2*r):ℂ)*((∑ i, (b i:ℂ))+(∑ i, (b i:ℂ))))*
        ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma ((b p.1:ℂ)+(b p.2:ℂ)) := by
  let F := grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r
  have hConj (d : GRSKAnchorDiag (n+1)) : conj (F d) = F d := by
    unfold F grskWhittakerSouthProfile
    rw [map_mul,Complex.conj_ofReal,conj_grskComplexWhittakerIntegral]
    simp only [map_neg,Complex.conj_ofReal]
  have hEq (d : GRSKAnchorDiag (n+1)) : ((‖F d‖^2:ℝ):ℂ) =
      (exp (-(2*r)*exp (d (Fin.last n))):ℂ)*
        grskComplexWhittakerIntegral (fun i ↦ -(b i:ℂ)) d*
        grskComplexWhittakerIntegral (fun i ↦ -(b i:ℂ)) d := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hConj]
    unfold F grskWhittakerSouthProfile
    rw [show -(2*r)*exp (d (Fin.last n)) = (-r*exp (d (Fin.last n)))+(-r*exp (d (Fin.last n))) by
      ring,exp_add,Complex.ofReal_mul]
    ring
  change ((∫ d, ‖F d‖^2:ℝ):ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [hEq]
  exact integral_grskComplexWhittaker_mul_southeast_laplace (fun i ↦ (b i:ℂ)) (fun i ↦ (b i:ℂ))
    (fun i j ↦ by simpa only [Complex.add_re,Complex.ofReal_re] using add_pos (hb i) (hb j)) (by positivity)

private theorem southProfile_spectralNorm_pointwise {n : ℕ} (b : Fin (n+1) → ℝ)
    (hb : ∀ i, 0 < b i) {r : ℝ} (hr : 0 < r) (ξ : Fin (n+1) → ℝ) :
    ((‖grskWhittakerTransform (grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r) ξ‖^2:ℝ):ℂ) =
      Complex.exp (-(log r:ℂ)*((∑ i, (b i:ℂ))+(∑ i, (b i:ℂ))))*
        ∏ i, whittakerBarnesGammaProduct b b ((ξ i:ℂ)*Complex.I) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    grskWhittakerTransform_southProfile _ (fun i ↦ by simpa using neg_neg_of_pos (hb i)) ξ hr]
  simp only [neg_neg,sum_neg_distrib,map_mul,← Complex.exp_conj,map_neg,map_add,map_sum,
    Complex.conj_ofReal,Complex.conj_I,mul_neg,map_prod,← Complex.Gamma_conj]
  let S : ℂ := ∑ i, (b i:ℂ)
  let Y : ℂ := ∑ i, (ξ i:ℂ)*Complex.I
  let P : ℂ := ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma ((b p.1:ℂ)+(ξ p.2:ℂ)*Complex.I)
  let Q : ℂ := ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma ((b p.1:ℂ)+ -((ξ p.2:ℂ)*Complex.I))
  have hPQ : (∏ i, whittakerBarnesGammaProduct b b ((ξ i:ℂ)*Complex.I)) = P*Q := by
    unfold whittakerBarnesGammaProduct P Q
    rw [prod_mul_distrib]
    simp only [Fintype.prod_prod_type_right,sub_eq_add_neg]
  rw [hPQ]
  change (Complex.exp (-(log r:ℂ)*(S+Y))*P)*(Complex.exp (-(log r:ℂ)*(S+-Y))*Q) = _
  calc
    _ = Complex.exp (-(log r:ℂ)*(S+Y)+ -(log r:ℂ)*(S+-Y))*(P*Q) := by
      rw [Complex.exp_add]
      ring
    _ = _ := by rw [show -(log r:ℂ)*(S+Y)+ -(log r:ℂ)*(S+-Y) = -(log r:ℂ)*(S+S) by ring]

theorem contDiff_southProfile_spectrum {n : ℕ} (b : Fin (n+1) → ℝ)
    (hb : ∀ i, 0 < b i) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦
      grskWhittakerTransform (grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r) x.ofLp) := by
  have hb' (i : Fin (n+1)) : (-(b i:ℂ)).re < 0 := by simpa using neg_lt_zero.mpr (hb i)
  simp only [grskWhittakerTransform_southProfile (fun i ↦ -(b i:ℂ)) hb' _ hr,neg_neg,sum_neg_distrib]
  have hd (i : Fin (n+1)) : ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦ (x i:ℂ)*Complex.I) := by
    have hc : ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦ x i) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) ↦ ℝ) i).contDiff
    exact (Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const
  apply ContDiff.mul
  · exact (contDiff_const.mul (contDiff_const.add (ContDiff.sum fun i _ ↦ hd i))).cexp
  · exact contDiff_prod fun p _ ↦ contDiff_Gamma_of_pos_re (contDiff_const.add (hd p.2))
      fun x ↦ by simpa [Complex.add_re,Complex.mul_re] using hb p.1

private theorem contDiff_northProfile_spectrum {n : ℕ} (a : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) :
    ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦
      grskWhittakerTransform (grskWhittakerNorthProfile (fun i ↦ (a i:ℂ)) 1) x.ofLp) := by
  have ha' (i : Fin (n+1)) : 0 < (a i:ℂ).re := ha i
  simp only [grskWhittakerTransform_northProfile (fun i ↦ (a i:ℂ)) ha' _ one_pos,log_one,Complex.ofReal_zero,
    neg_zero,zero_mul,Complex.exp_zero,one_mul]
  have hd (i : Fin (n+1)) : ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦ (x i:ℂ)*Complex.I) := by
    have hc : ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦ x i) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) ↦ ℝ) i).contDiff
    exact (Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const
  exact contDiff_prod fun p _ ↦ contDiff_Gamma_of_pos_re (contDiff_const.sub (hd p.2))
    fun x ↦ by simpa [Complex.sub_re,Complex.mul_re] using ha p.1

/-- The southeast physical and spectral norms agree given its exact
same-side Barnes integral, with all Laplace and Fourier constants. -/
theorem southProfile_norm_eq_of_whittakerSameSideBarnes {n : ℕ} (b : Fin (n+1) → ℝ)
    (hb : ∀ i, 0 < b i) (hBarnes : WhittakerSameSideBarnes b) {r : ℝ} (hr : 0 < r) :
    let F := grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r
    let f (x : WhittakerSpectrum n) := grskWhittakerTransform F x.ofLp
    let c := ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)
    Integrable (fun x ↦ ‖f x‖^2*whittakerSpectralWeight x) ∧
      (∫ d, ‖F d‖^2) = c⁻¹*∫ x, ‖f x‖^2*whittakerSpectralWeight x := by
  intro F f c
  let q := Complex.exp (-(log r:ℂ)*((∑ i, (b i:ℂ))+(∑ i, (b i:ℂ))))
  have hPt (x : WhittakerSpectrum n) :
      ((‖f x‖^2*whittakerSpectralWeight x:ℝ):ℂ) =
        q*((∏ i, whittakerBarnesGammaProduct b b ((x i:ℂ)*Complex.I))*(whittakerSpectralWeight x:ℂ)) := by
    rw [Complex.ofReal_mul,show ((‖f x‖^2:ℝ):ℂ) = _ from southProfile_spectralNorm_pointwise b hb hr x.ofLp]
    ring
  have hI : Integrable (fun x : WhittakerSpectrum n ↦ ((‖f x‖^2*whittakerSpectralWeight x:ℝ):ℂ)) :=
    ((integrable_whittakerBarnesGammaProduct_weighted b b hb hb).const_mul q).congr
      (ae_of_all _ fun x ↦ (hPt x).symm)
  refine ⟨hI.re.congr (ae_of_all _ fun _ ↦ rfl),?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← integral_complex_ofReal,← integral_complex_ofReal]
  have hMeasure := integral_whittakerSklyaninMeasure_eq_weighted (n := n)
    (fun ξ ↦ ((‖grskWhittakerTransform F ξ‖^2:ℝ):ℂ))
  dsimp only at hMeasure
  simp only [Complex.real_smul,← Complex.ofReal_mul] at hMeasure
  rw [← hMeasure]
  simp_rw [F,southProfile_spectralNorm_pointwise b hb hr]
  change _ = ∫ ξ, q*(∏ i, whittakerBarnesGammaProduct b b ((ξ i:ℂ)*Complex.I)) ∂whittakerSklyaninMeasure n
  rw [integral_const_mul,hBarnes,integral_complex_ofReal,norm_sq_grskWhittakerSouthProfile_physical b hb hr]
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne',Complex.ofReal_add]
  unfold q
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  ring

/-- The square-profile pairing follows from a single Barnes norm evaluation. -/
theorem grskWhittakerProfilePairing_of_whittakerSameSideBarnes {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hBarnes : WhittakerSameSideBarnes b)
    {r : ℝ} (hr : 0 < r) : GRSKWhittakerProfilePairing a b r := by
  let A (i : Fin (n+1)) := (a i:ℂ)
  let B (i : Fin (n+1)) := -(b i:ℂ)
  let F := grskWhittakerSouthProfile B r
  let G := grskWhittakerNorthProfile A 1
  let f (x : WhittakerSpectrum n) := grskWhittakerTransform F x.ofLp
  let g (x : WhittakerSpectrum n) := grskWhittakerTransform G x.ofLp
  let c := ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)
  have ha' (i : Fin (n+1)) : 0 < (A i).re := ha i
  have hb' (i : Fin (n+1)) : (B i).re < 0 := by simpa [B] using neg_lt_zero.mpr (hb i)
  have mF : Measurable F := measurable_grskWhittakerSouthProfile B r
  have mG : Measurable G := measurable_grskWhittakerNorthProfile A 1
  have hF := memLp_grskWhittakerSouthProfile B hb' hr
  have hG := memLp_grskWhittakerNorthProfile A ha' one_pos
  have hFE : Integrable (fun d ↦ ‖F d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) := by
    simpa only [norm_mul,Complex.norm_conj,grskImaginaryWhittaker,F] using
      (integrable_grskWhittakerSouthProfile_imaginary B hb' (fun _ ↦ 0) hr).norm
  have hGE : Integrable (fun d ↦ ‖G d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) := by
    simpa only [norm_mul,Complex.norm_conj,grskImaginaryWhittaker,G] using
      (integrable_grskWhittakerNorthProfile_imaginary A ha' (fun _ ↦ 0) one_pos).norm
  have hf : ContDiff ℝ ∞ f := contDiff_southProfile_spectrum b hb hr
  have hg : ContDiff ℝ ∞ g := contDiff_northProfile_spectrum a ha
  let D := exp (-log r*∑ i, b i)
  let W (x : WhittakerSpectrum n) := (∏ i, whittakerBarnesGammaProduct b a ((x i:ℂ)*Complex.I))*
    (whittakerSpectralWeight x:ℂ)
  have hEq (x : WhittakerSpectrum n) : ‖f x*conj (g x)*(whittakerSpectralWeight x:ℂ)‖ = D*‖W x‖ := by
    let P := ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma ((b p.1:ℂ)+(x p.2:ℂ)*Complex.I)
    let Q := ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma ((a p.1:ℂ)-(x p.2:ℂ)*Complex.I)
    have hgx : g x = Q := by
      unfold g G Q
      rw [grskWhittakerTransform_northProfile A ha' _ one_pos]
      simp [A,log_one]
    have hfx : f x = Complex.exp (-(log r:ℂ)*((∑ i, (b i:ℂ))+(∑ i, (x i:ℂ)*Complex.I)))*P := by
      unfold f F
      rw [grskWhittakerTransform_southProfile B hb' _ hr]
      simp [B,P,sum_neg_distrib]
    have hW : W x = (P*Q)*(whittakerSpectralWeight x:ℂ) := by
      unfold W whittakerBarnesGammaProduct P Q
      simp only [prod_mul_distrib,Fintype.prod_prod_type_right]
    rw [hgx,hfx,hW]
    simp only [norm_mul,Complex.norm_conj,Complex.norm_exp,D,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.add_re,Complex.re_sum,Complex.I_re,mul_zero,Complex.ofReal_im,
      zero_mul,sub_self,sum_const_zero,add_zero,Complex.neg_im]
    ring_nf
  have hProd : Integrable (fun x ↦ f x*conj (g x)*(whittakerSpectralWeight x:ℂ)) := by
    have hW : Integrable W := integrable_whittakerBarnesGammaProduct_weighted b a hb ha
    have m : Continuous (fun x ↦ f x*conj (g x)*(whittakerSpectralWeight x:ℂ)) :=
      (hf.continuous.mul (Complex.continuous_conj.comp hg.continuous)).mul
        (Complex.continuous_ofReal.comp continuous_whittakerSpectralWeight)
    exact (hW.norm.const_mul D).mono' m.aestronglyMeasurable (ae_of_all _ fun x ↦ (hEq x).le)
  obtain ⟨hSpec,hNorm⟩ := southProfile_norm_eq_of_whittakerSameSideBarnes b hb hBarnes hr
  have hPair := integral_grskWhittaker_pairing_of_norm mF mG hF hG hFE hGE hf hSpec hProd hNorm
  exact hPair.trans (integral_whittakerSklyaninMeasure_eq_weighted
    (fun ξ ↦ grskWhittakerTransform F ξ*conj (grskWhittakerTransform G ξ))).symm

end HalfSpaceKPZ.Polymer
