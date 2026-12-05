module

public import HalfSpaceKPZ.Polymer.WhittakerSpectralTranslation
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The two Whittaker transforms in the square partition Laplace law -/

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The Sklyanin measure with the imaginary spectrum parametrized by a real
vector. The two opposite ordered Gamma factors give a positive pair weight. -/
@[expose] noncomputable def whittakerSklyaninMeasure (n : ℕ) : Measure (Fin (n+1) → ℝ) :=
  volume.withDensity fun ξ ↦ ENNReal.ofReal
    ((∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
      ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹) /
        ((2*π)^(n+1)*(((n+1).factorial:ℕ):ℝ)))

/-- The Whittaker transform of a physical-space function against the
conjugate imaginary-parameter kernel. -/
@[expose] noncomputable def grskWhittakerTransform {n : ℕ} (F : GRSKAnchorDiag (n+1) → ℂ)
    (ξ : Fin (n+1) → ℝ) : ℂ :=
  ∫ d, F d*conj (grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) d)

/-- The spectral Plancherel identity for these Whittaker functions and the
Sklyanin measure, as an explicit input for the square contour formula. -/
@[expose] def GRSKWhittakerPlancherel (n : ℕ) : Prop :=
  ∀ (F G : GRSKAnchorDiag (n+1) → ℂ), MemLp F 2 volume → MemLp G 2 volume →
    (∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      Integrable (fun d ↦ F d*conj (grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) d)) ∧
      Integrable (fun d ↦ G d*conj (grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) d))) →
    (∫ d, F d*conj (G d)) =
      ∫ ξ, grskWhittakerTransform F ξ*conj (grskWhittakerTransform G ξ) ∂whittakerSklyaninMeasure n

@[expose] noncomputable def grskWhittakerNorthProfile {n : ℕ} (α : Fin (n+1) → ℂ) (r : ℝ)
    (d : GRSKAnchorDiag (n+1)) : ℂ :=
  (exp (-r/exp (d 0)):ℂ)*grskComplexWhittakerIntegral α d

@[expose] noncomputable def grskWhittakerSouthProfile {n : ℕ} (β : Fin (n+1) → ℂ) (r : ℝ)
    (d : GRSKAnchorDiag (n+1)) : ℂ :=
  (exp (-r*exp (d (Fin.last n))):ℂ)*grskComplexWhittakerIntegral β d

theorem measurable_grskWhittakerNorthProfile {n : ℕ} (α : Fin (n+1) → ℂ) (r : ℝ) :
    Measurable (grskWhittakerNorthProfile α r) := by
  unfold grskWhittakerNorthProfile
  exact (Complex.continuous_ofReal.measurable.comp (by fun_prop)).mul (measurable_grskComplexWhittakerIntegral α)

theorem measurable_grskWhittakerSouthProfile {n : ℕ} (β : Fin (n+1) → ℂ) (r : ℝ) :
    Measurable (grskWhittakerSouthProfile β r) := by
  unfold grskWhittakerSouthProfile
  exact (Complex.continuous_ofReal.measurable.comp (by fun_prop)).mul (measurable_grskComplexWhittakerIntegral β)

private theorem memLp_two_of_square_integral_ne_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℂ} (mF : Measurable F) (h : (∫ x, F x*F x ∂μ) ≠ 0) : MemLp F 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm mF.aestronglyMeasurable).mpr
  have hI : Integrable (fun x ↦ F x*F x) μ := Integrable.of_integral_ne_zero h
  simpa only [norm_mul,pow_two] using hI.norm

/-- The northwest profile is square integrable when all spectral real
parts are positive. -/
theorem memLp_grskWhittakerNorthProfile {n : ℕ} (α : Fin (n+1) → ℂ) (hα : ∀ i, 0 < (α i).re)
    {r : ℝ} (hr : 0 < r) : MemLp (grskWhittakerNorthProfile α r) 2 (volume : Measure (GRSKAnchorDiag (n+1))) := by
  apply memLp_two_of_square_integral_ne_zero (measurable_grskWhittakerNorthProfile α r)
  have hP i j : 0 < (α i+α j).re := by rw [Complex.add_re]; exact add_pos (hα i) (hα j)
  have hEq (d : GRSKAnchorDiag (n+1)) : grskWhittakerNorthProfile α r d*grskWhittakerNorthProfile α r d =
      (exp (-(2*r)/exp (d 0)):ℂ)*grskComplexWhittakerIntegral α d*grskComplexWhittakerIntegral α d := by
    unfold grskWhittakerNorthProfile
    rw [show -(2*r)/exp (d 0) = (-r/exp (d 0))+(-r/exp (d 0)) by ring,exp_add,Complex.ofReal_mul]
    ring
  simp_rw [hEq]
  rw [integral_grskComplexWhittaker_mul_northwest_laplace α α hP (by positivity : 0 < 2*r)]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun p _ ↦ Complex.Gamma_ne_zero_of_re_pos (hP p.1 p.2))

/-- The southeast profile is square integrable when all spectral real
parts are negative. -/
theorem memLp_grskWhittakerSouthProfile {n : ℕ} (β : Fin (n+1) → ℂ) (hβ : ∀ i, (β i).re < 0)
    {r : ℝ} (hr : 0 < r) : MemLp (grskWhittakerSouthProfile β r) 2 (volume : Measure (GRSKAnchorDiag (n+1))) := by
  apply memLp_two_of_square_integral_ne_zero (measurable_grskWhittakerSouthProfile β r)
  let γ (i : Fin (n+1)) := -β i
  have hP i j : 0 < (γ i+γ j).re := by
    simp only [γ,Complex.add_re,Complex.neg_re]
    exact add_pos (neg_pos.mpr (hβ i)) (neg_pos.mpr (hβ j))
  have hEq (d : GRSKAnchorDiag (n+1)) : grskWhittakerSouthProfile β r d*grskWhittakerSouthProfile β r d =
      (exp (-(2*r)*exp (d (Fin.last n))):ℂ)*grskComplexWhittakerIntegral (fun j ↦ -γ j) d*
        grskComplexWhittakerIntegral (fun j ↦ -γ j) d := by
    unfold grskWhittakerSouthProfile
    rw [show -(2*r)*exp (d (Fin.last n)) = (-r*exp (d (Fin.last n)))+(-r*exp (d (Fin.last n))) by ring,
      exp_add,Complex.ofReal_mul]
    simp only [γ,neg_neg]
    ring
  simp_rw [hEq]
  rw [integral_grskComplexWhittaker_mul_southeast_laplace γ γ hP (by positivity : 0 < 2*r)]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun p _ ↦ Complex.Gamma_ne_zero_of_re_pos (hP p.1 p.2))

private theorem conj_grskWhittaker_imaginary {n : ℕ} (ξ : Fin (n+1) → ℝ) (d : GRSKAnchorDiag (n+1)) :
    conj (grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) d) =
      grskComplexWhittakerIntegral (fun j ↦ -((ξ j:ℂ)*Complex.I)) d := by
  rw [conj_grskComplexWhittakerIntegral]
  congr 1
  funext j
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

/-- The northwest profile's spectral transform from Bump–Stade. -/
theorem grskWhittakerTransform_northProfile {n : ℕ} (α : Fin (n+1) → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ξ : Fin (n+1) → ℝ) {r : ℝ} (hr : 0 < r) :
    grskWhittakerTransform (grskWhittakerNorthProfile α r) ξ =
      Complex.exp (-(log r:ℂ)*((∑ i, α i)-(∑ j, (ξ j:ℂ)*Complex.I)))*
        ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (α p.1-(ξ p.2:ℂ)*Complex.I) := by
  let β (j : Fin (n+1)) := -((ξ j:ℂ)*Complex.I)
  have hP i j : 0 < (α i+β j).re := by
    simpa [β,Complex.add_re,Complex.mul_re,Complex.I_re] using hα i
  unfold grskWhittakerTransform grskWhittakerNorthProfile
  simp_rw [conj_grskWhittaker_imaginary]
  have he (d : GRSKAnchorDiag (n+1)) :
      (exp (-r/exp (d 0)):ℂ)*grskComplexWhittakerIntegral α d*grskComplexWhittakerIntegral β d =
        (exp (-r/exp (d 0)):ℂ)*grskComplexWhittakerIntegral β d*grskComplexWhittakerIntegral α d := by ring
  change (∫ d, (exp (-r/exp (d 0)):ℂ)*grskComplexWhittakerIntegral α d*grskComplexWhittakerIntegral β d) = _
  simp_rw [he]
  rw [integral_grskComplexWhittaker_mul_northwest_laplace α β hP hr]
  simp only [β,sum_neg_distrib,sub_eq_add_neg]

/-- The southeast profile's spectral transform from the reflected
Bump–Stade identity. -/
theorem grskWhittakerTransform_southProfile {n : ℕ} (β : Fin (n+1) → ℂ) (hβ : ∀ j, (β j).re < 0)
    (ξ : Fin (n+1) → ℝ) {r : ℝ} (hr : 0 < r) :
    grskWhittakerTransform (grskWhittakerSouthProfile β r) ξ =
      Complex.exp (-(log r:ℂ)*(-(∑ j, β j)+(∑ i, (ξ i:ℂ)*Complex.I)))*
        ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (-β p.1+(ξ p.2:ℂ)*Complex.I) := by
  let α (i : Fin (n+1)) := -β i
  let γ (j : Fin (n+1)) := (ξ j:ℂ)*Complex.I
  have hP i j : 0 < (α i+γ j).re := by
    simpa [α,γ,Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.I_re] using neg_pos.mpr (hβ i)
  unfold grskWhittakerTransform grskWhittakerSouthProfile
  simp_rw [conj_grskWhittaker_imaginary]
  have he (d : GRSKAnchorDiag (n+1)) :
      (exp (-r*exp (d (Fin.last n))):ℂ)*grskComplexWhittakerIntegral β d*
          grskComplexWhittakerIntegral (fun j ↦ -γ j) d =
        (exp (-r*exp (d (Fin.last n))):ℂ)*grskComplexWhittakerIntegral (fun j ↦ -γ j) d*
          grskComplexWhittakerIntegral (fun i ↦ -α i) d := by simp only [α,neg_neg]; ring
  change (∫ d, (exp (-r*exp (d (Fin.last n))):ℂ)*grskComplexWhittakerIntegral β d*
      grskComplexWhittakerIntegral (fun j ↦ -γ j) d) = _
  simp_rw [he]
  rw [integral_grskComplexWhittaker_mul_southeast_laplace α γ hP hr]
  simp only [α,γ,sum_neg_distrib]

theorem integrable_grskWhittakerNorthProfile_imaginary {n : ℕ} (α : Fin (n+1) → ℂ)
    (hα : ∀ i, 0 < (α i).re) (ξ : Fin (n+1) → ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun d ↦ grskWhittakerNorthProfile α r d*conj (grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) d)) := by
  apply Integrable.of_integral_ne_zero
  change grskWhittakerTransform (grskWhittakerNorthProfile α r) ξ ≠ 0
  rw [grskWhittakerTransform_northProfile α hα ξ hr]
  apply mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun p _ ↦ Complex.Gamma_ne_zero_of_re_pos ?_)
  simpa [Complex.sub_re,Complex.mul_re,Complex.I_re] using hα p.1

theorem integrable_grskWhittakerSouthProfile_imaginary {n : ℕ} (β : Fin (n+1) → ℂ)
    (hβ : ∀ i, (β i).re < 0) (ξ : Fin (n+1) → ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun d ↦ grskWhittakerSouthProfile β r d*conj (grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) d)) := by
  apply Integrable.of_integral_ne_zero
  change grskWhittakerTransform (grskWhittakerSouthProfile β r) ξ ≠ 0
  rw [grskWhittakerTransform_southProfile β hβ ξ hr]
  apply mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun p _ ↦ Complex.Gamma_ne_zero_of_re_pos ?_)
  simpa [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.I_re] using neg_pos.mpr (hβ p.1)

/-- The Whittaker pairing for the two profiles used by the square transform. -/
@[expose] def GRSKWhittakerProfilePairing {n : ℕ} (a b : Fin (n+1) → ℝ) (r : ℝ) : Prop :=
  let F := grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r
  let G := grskWhittakerNorthProfile (fun i ↦ (a i:ℂ)) 1
  (∫ d, F d*conj (G d)) =
    ∫ ξ, grskWhittakerTransform F ξ*conj (grskWhittakerTransform G ξ) ∂whittakerSklyaninMeasure n

/-- The physical-space square transform becomes an explicit Gamma integral
from the pairing of its two profiles. -/
theorem grskSquareDiagonalLaplace_eq_sklyanin_of_profilePairing {n : ℕ}
    (α β : Fin (n+1) → ℝ) (s : ℝ) (hα : ∀ i, 0 < α i+s) (hβ : ∀ j, β j < s)
    {r : ℝ} (hr : 0 < r)
    (hP : GRSKWhittakerProfilePairing (fun i ↦ α i+s) (fun j ↦ s-β j) r) :
    (∫ d : GRSKAnchorDiag (n+1), (exp (-1/exp (d 0)-r*exp (d (Fin.last n))):ℂ)*
        grskComplexWhittakerIntegral (fun i ↦ (β i:ℂ)) d*grskComplexWhittakerIntegral (fun i ↦ (α i:ℂ)) d) =
      ∫ ξ, Complex.exp (-(log r:ℂ)*((∑ i, ((s-β i:ℝ):ℂ))+(∑ j, (ξ j:ℂ)*Complex.I)))*
        (∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (((s-β p.1:ℝ):ℂ)+(ξ p.2:ℂ)*Complex.I))*
        (∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (((α p.1+s:ℝ):ℂ)+(ξ p.2:ℂ)*Complex.I))
      ∂whittakerSklyaninMeasure n := by
  let a (i : Fin (n+1)) := ((α i+s:ℝ):ℂ)
  let b (j : Fin (n+1)) := ((β j-s:ℝ):ℂ)
  let F := grskWhittakerSouthProfile b r
  let G := grskWhittakerNorthProfile a 1
  have ha i : 0 < (a i).re := hα i
  have hb j : (b j).re < 0 := sub_neg.mpr (hβ j)
  have hPair : (∫ d, F d*conj (G d)) =
      ∫ ξ, grskWhittakerTransform F ξ*conj (grskWhittakerTransform G ξ) ∂whittakerSklyaninMeasure n := by
    simpa only [GRSKWhittakerProfilePairing,F,G,a,b,← Complex.ofReal_neg,neg_sub] using hP
  have hConj d : conj (G d) = G d := by
    unfold G grskWhittakerNorthProfile
    rw [map_mul,Complex.conj_ofReal,conj_grskComplexWhittakerIntegral]
    simp only [a,Complex.conj_ofReal]
  have hShiftA d : grskComplexWhittakerIntegral a d =
      Complex.exp (-(s:ℂ)*∑ i : Fin (n+1), (d i:ℂ))*grskComplexWhittakerIntegral (fun i ↦ (α i:ℂ)) d := by
    simpa only [a,Complex.ofReal_add] using grskComplexWhittakerIntegral_shift (fun i ↦ (α i:ℂ)) (s:ℂ) d
  have hShiftB d : grskComplexWhittakerIntegral b d =
      Complex.exp ((s:ℂ)*∑ i : Fin (n+1), (d i:ℂ))*grskComplexWhittakerIntegral (fun i ↦ (β i:ℂ)) d := by
    simpa only [b,Complex.ofReal_sub,sub_eq_add_neg,Complex.ofReal_add,Complex.ofReal_neg,neg_neg] using
      grskComplexWhittakerIntegral_shift (fun i ↦ (β i:ℂ)) (-(s:ℂ)) d
  have hPhysical (d : GRSKAnchorDiag (n+1)) : F d*conj (G d) =
      (exp (-1/exp (d 0)-r*exp (d (Fin.last n))):ℂ)*
        grskComplexWhittakerIntegral (fun i ↦ (β i:ℂ)) d*grskComplexWhittakerIntegral (fun i ↦ (α i:ℂ)) d := by
    rw [hConj]
    unfold F G grskWhittakerNorthProfile grskWhittakerSouthProfile
    rw [hShiftA,hShiftB]
    let z := (s:ℂ)*∑ i : Fin (n+1), (d i:ℂ)
    have hCancel : Complex.exp z*Complex.exp (-z) = 1 := by rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    let U := (exp (-1/exp (d 0)):ℂ)
    let V := (exp (-r*exp (d (Fin.last n))):ℂ)
    let X := grskComplexWhittakerIntegral (fun i ↦ (β i:ℂ)) d
    let Y := grskComplexWhittakerIntegral (fun i ↦ (α i:ℂ)) d
    have hUV : (exp (-1/exp (d 0)-r*exp (d (Fin.last n))):ℂ) = U*V := by
      unfold U V
      rw [sub_eq_add_neg,exp_add,Complex.ofReal_mul,neg_mul]
    rw [hUV,show -(s:ℂ)*(∑ i : Fin (n+1), (d i:ℂ)) = -z by unfold z; ring]
    change V*(Complex.exp z*X)*(U*(Complex.exp (-z)*Y)) = U*V*X*Y
    calc
      _ = (U*V*X*Y)*(Complex.exp z*Complex.exp (-z)) := by ring
      _ = _ := by rw [hCancel,mul_one]
  have hSpectral (ξ : Fin (n+1) → ℝ) : grskWhittakerTransform F ξ*conj (grskWhittakerTransform G ξ) =
        Complex.exp (-(log r:ℂ)*((∑ i, ((s-β i:ℝ):ℂ))+(∑ j, (ξ j:ℂ)*Complex.I)))*
        (∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (((s-β p.1:ℝ):ℂ)+(ξ p.2:ℂ)*Complex.I))*
        (∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (((α p.1+s:ℝ):ℂ)+(ξ p.2:ℂ)*Complex.I)) := by
    unfold F G
    rw [grskWhittakerTransform_southProfile b hb ξ hr,grskWhittakerTransform_northProfile a ha ξ one_pos,
      log_one,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul,map_prod]
    rw [← Finset.sum_neg_distrib]
    have hb' i : -b i = ((s-β i:ℝ):ℂ) := by simp [b]
    simp_rw [hb',← Complex.Gamma_conj,map_sub,map_mul,Complex.conj_I,a,Complex.conj_ofReal,mul_neg,sub_neg_eq_add]
  simpa only [hPhysical,hSpectral] using hPair

end HalfSpaceKPZ.Polymer
