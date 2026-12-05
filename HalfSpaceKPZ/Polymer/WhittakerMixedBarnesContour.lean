module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesShift
public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesGammaBounds
import HalfSpaceKPZ.Polymer.ACQGammaContourBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Vertical shifts for finite products with positive Gamma strips -/

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_verticalProduct_bound {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (ρ : ι → ℝ) {l r : ℝ}
    (h : ∀ i, ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖f i ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (ρ i*|y|)) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖∏ i, f i ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp ((∑ i, ρ i)*|y|) := by
  choose D hD K hK using h
  refine ⟨∏ i, D i,prod_pos fun i _ ↦ hD i,∑ i, K i,fun x hx y ↦ ?_⟩
  rw [norm_prod]
  calc
    _ ≤ ∏ i, D i*(1+|y|)^(K i)*exp (ρ i*|y|) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hK i x hx y
    _ = _ := by rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,← exp_sum,← sum_mul]

/-- A finite product of strip-holomorphic factors may be translated when its
individual exponential rates have strictly negative sum. The integrals on
both vertical sides converge absolutely. -/
theorem integral_verticalProduct_eq_of_rate_sum_neg {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (ρ : ι → ℝ) {l r : ℝ} (hlr : l ≤ r) (hρ : (∑ i, ρ i) < 0)
    (hDiff : ∀ i, DifferentiableOn ℂ (f i) {z | l ≤ z.re ∧ z.re ≤ r})
    (h : ∀ i, ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖f i ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (ρ i*|y|)) :
    (∀ x ∈ Icc l r, Integrable (fun y : ℝ ↦ ∏ i, f i ((x:ℂ)+(y:ℂ)*Complex.I))) ∧
    (∫ y : ℝ, ∏ i, f i ((r:ℂ)+(y:ℂ)*Complex.I)) =
      ∫ y : ℝ, ∏ i, f i ((l:ℂ)+(y:ℂ)*Complex.I) := by
  let F (z : ℂ) := ∏ i, f i z
  let p := -(∑ i, ρ i)
  have hp : 0 < p := neg_pos.mpr hρ
  obtain ⟨D,hD,K,hK⟩ := exists_verticalProduct_bound f ρ h
  have hB (x : ℝ) (hx : x ∈ Icc l r) (y : ℝ) :
      ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (-p*|y|) := by
    simpa only [F,p,neg_neg] using hK x hx y
  have hF : DifferentiableOn ℂ F {z | l ≤ z.re ∧ z.re ≤ r} := by
    have hP : DifferentiableOn ℂ (∏ i, f i) {z : ℂ | l ≤ z.re ∧ z.re ≤ r} :=
      DifferentiableOn.finsetProd fun i _ ↦ hDiff i
    convert hP using 1
    ext z
    simp only [F,Finset.prod_apply]
  have mF (x : ℝ) (hx : x ∈ Icc l r) : Continuous (fun y : ℝ ↦ F ((x:ℂ)+(y:ℂ)*Complex.I)) := by
    let g (y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    have hg : ∀ y, g y ∈ {z : ℂ | l ≤ z.re ∧ z.re ≤ r} := by
      intro y
      simpa [g,Complex.mul_re] using hx
    exact hF.continuousOn.comp_continuous (by fun_prop) hg
  have hI (x : ℝ) (hx : x ∈ Icc l r) : Integrable (fun y : ℝ ↦ F ((x:ℂ)+(y:ℂ)*Complex.I)) := by
    refine ((integrable_one_add_abs_pow_mul_exp_neg_abs K hp).const_mul D).mono'
      (mF x hx).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simpa only [← mul_assoc] using hB x hx y
  have hV (x : ℝ) (hx : x ∈ Icc l r) : Tendsto (fun N : ℕ ↦ symmetricVerticalIntegral F x N) atTop
      (𝓝 (∫ y : ℝ, F ((x:ℂ)+(y:ℂ)*Complex.I))) :=
    intervalIntegral_tendsto_integral (hI x hx) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hH (e : ℝ) (he : |e| = 1) := tendsto_barnes_horizontal_integral hlr hp he (fun x hx y _ ↦ hB x hx y)
  refine ⟨hI,?_⟩
  exact verticalIntegral_limits_eq_of_horizontal_decay hlr hF (hV l ⟨le_rfl,hlr⟩) (hV r ⟨hlr,le_rfl⟩)
    (by simpa only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_natCast] using hH (-1) (by norm_num))
    (by simpa only [one_mul,Complex.ofReal_natCast] using hH 1 (by norm_num))

private theorem exists_affineBarnesFactor_bound {g : ℂ → ℂ} {ρ : ℝ}
    (hg : ∀ {a b M : ℝ}, 0 < a → a ≤ b → 0 ≤ M →
      ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ M → ∀ y : ℝ,
        ‖g (z+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (ρ*|y|))
    (c : ℂ) (e : ℝ) (he : |e| = 1) {l r : ℝ}
    (hl : 0 < c.re+e*l) (hr : 0 < c.re+e*r) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖g (c+(e:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))‖ ≤ D*(1+|y|)^K*exp (ρ*|y|) := by
  let a := min (c.re+e*l) (c.re+e*r)
  let b := max (c.re+e*l) (c.re+e*r)
  have ha : 0 < a := lt_min hl hr
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨D,hD,K,hK⟩ := hg ha hab (abs_nonneg c.im)
  refine ⟨D,hD,K,fun x hx y ↦ ?_⟩
  have hRe : (c+((e*x:ℝ):ℂ)).re ∈ Icc a b := by
    simp only [Complex.add_re,Complex.ofReal_re]
    rcases le_total 0 e with he₁|he₁
    · exact ⟨(min_le_left _ _).trans (by gcongr; exact hx.1),
        (by gcongr; exact hx.2 : c.re+e*x ≤ c.re+e*r).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by linarith [mul_le_mul_of_nonpos_left hx.2 he₁]),
        (show c.re+e*x ≤ c.re+e*l by linarith [mul_le_mul_of_nonpos_left hx.1 he₁]).trans (le_max_left _ _)⟩
  have hI : |(c+((e*x:ℝ):ℂ)).im| ≤ |c.im| := by simp
  have h := hK _ hRe hI (e*y)
  have hE : |e*y| = |y| := by rw [abs_mul,he,one_mul]
  rw [hE] at h
  have hArg : c+(e:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I) = c+((e*x:ℝ):ℂ)+((e*y:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rwa [hArg]

private theorem exists_Gamma_affineFactor_bound (c : ℂ) (e : ℝ) (he : |e| = 1) {l r : ℝ}
    (hl : 0 < c.re+e*l) (hr : 0 < c.re+e*r) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖Complex.Gamma (c+(e:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I))‖ ≤ D*(1+|y|)^K*exp (-(π/2)*|y|) := by
  apply exists_affineBarnesFactor_bound (g := Complex.Gamma) _ c e he hl hr
  intro a b M ha hab hM
  simpa only [div_mul_eq_mul_div,neg_mul,neg_div] using exists_norm_Gamma_complex_shift_bound (b := b) ha hM

private theorem exists_Gamma_inv_affineFactor_bound (c : ℂ) (e : ℝ) (he : |e| = 1) {l r : ℝ}
    (hl : 0 < c.re+e*l) (hr : 0 < c.re+e*r) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖(Complex.Gamma (c+(e:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I)))⁻¹‖ ≤ D*(1+|y|)^K*exp ((π/2)*|y|) := by
  apply exists_affineBarnesFactor_bound (g := fun z ↦ (Complex.Gamma z)⁻¹) _ c e he hl hr
  intro a b M ha hab hM
  simpa only [div_mul_eq_mul_div] using exists_norm_Gamma_inv_complex_shift_bound ha hab hM

private theorem exists_sine_affineFactor_bound (c : ℂ) {l r : ℝ} :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖Complex.sin ((π:ℂ)*(c+((x:ℂ)+(y:ℂ)*Complex.I)))‖ ≤ D*(1+|y|)^K*exp (π*|y|) := by
  refine ⟨exp (π*|c.im|),exp_pos _,0,fun x _ y ↦ ?_⟩
  refine (norm_complex_sin_le_exp_abs_im _).trans ?_
  have h : ((π:ℂ)*(c+((x:ℂ)+(y:ℂ)*Complex.I))).im = π*(c.im+y) := by simp [Complex.mul_im]
  rw [h,pow_zero,mul_one,← exp_add,abs_mul,abs_of_pos pi_pos,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) pi_pos.le

/-- Product of the affine Gamma, reciprocal Gamma, and sine factors used
after canceling a row's apparent poles in the mixed Barnes contour shift. -/
@[expose] noncomputable def mixedBarnesGammaContourProduct {na nb nc nd ne : ℕ}
    (a : Fin na → ℂ) (b : Fin nb → ℂ) (c : Fin nc → ℂ) (d : Fin nd → ℂ) (e : Fin ne → ℂ) (z : ℂ) : ℂ :=
  ((∏ i, Complex.Gamma (a i-z))*(∏ i, Complex.Gamma (b i+z)))*
    ((∏ i, (Complex.Gamma (c i+z))⁻¹)*(∏ i, (Complex.Gamma (d i-z))⁻¹)) *
      ∏ i, Complex.sin ((π:ℂ)*(e i+z))

/-- After the poles are canceled, the affine Gamma and sine product may
be moved across a strip if its positive Gamma factors provide strict
net vertical decay. -/
theorem integral_mixedBarnesGammaContourProduct_eq {na nb nc nd ne : ℕ}
    (a : Fin na → ℂ) (b : Fin nb → ℂ) (c : Fin nc → ℂ) (d : Fin nd → ℂ) (e : Fin ne → ℂ)
    {l r : ℝ} (hlr : l ≤ r) (ha : ∀ i, r < (a i).re) (hb : ∀ i, -l < (b i).re)
    (hc : ∀ i, -l < (c i).re) (hd : ∀ i, r < (d i).re) (hcard : nc+nd+2*ne < na+nb) :
    (∀ x ∈ Icc l r, Integrable (fun y : ℝ ↦ mixedBarnesGammaContourProduct a b c d e ((x:ℂ)+(y:ℂ)*Complex.I))) ∧
    (∫ y : ℝ, mixedBarnesGammaContourProduct a b c d e ((r:ℂ)+(y:ℂ)*Complex.I)) =
      ∫ y : ℝ, mixedBarnesGammaContourProduct a b c d e ((l:ℂ)+(y:ℂ)*Complex.I) := by
  let T := ((Fin na ⊕ Fin nb) ⊕ (Fin nc ⊕ Fin nd)) ⊕ Fin ne
  let f : T → ℂ → ℂ := Sum.elim
    (Sum.elim (Sum.elim (fun i z ↦ Complex.Gamma (a i-z)) (fun i z ↦ Complex.Gamma (b i+z)))
      (Sum.elim (fun i z ↦ (Complex.Gamma (c i+z))⁻¹) (fun i z ↦ (Complex.Gamma (d i-z))⁻¹)))
    (fun i z ↦ Complex.sin ((π:ℂ)*(e i+z)))
  let ρ : T → ℝ := Sum.elim (Sum.elim (fun _ ↦ -(π/2)) (fun _ ↦ π/2)) (fun _ ↦ π)
  have hF (z : ℂ) : (∏ i, f i z) = mixedBarnesGammaContourProduct a b c d e z := by
    simp only [T,Fintype.prod_sum_type,f,Sum.elim_inl,Sum.elim_inr,mixedBarnesGammaContourProduct]
  have hρ : (∑ i, ρ i) < 0 := by
    simp only [T,Fintype.sum_sum_type,ρ,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_sum,
      Fintype.card_fin,nsmul_eq_mul]
    have hC : (nc:ℝ)+nd+2*ne < na+nb := by exact_mod_cast hcard
    push_cast
    nlinarith [mul_neg_of_pos_of_neg pi_pos (sub_neg.mpr hC)]
  have hg {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gamma z := by
    apply Complex.differentiableAt_Gamma
    intro k hk
    have h := congrArg Complex.re hk
    simp only [Complex.neg_re,Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hDiff (i : T) : DifferentiableOn ℂ (f i) {z | l ≤ z.re ∧ z.re ≤ r} := by
    intro z hz
    rcases i with (((i | i) | (i | i)) | i)
    · exact ((hg (by simp only [Complex.sub_re]; linarith [ha i,hz.2])).comp z (by fun_prop)).differentiableWithinAt
    · exact ((hg (by simp only [Complex.add_re]; linarith [hb i,hz.1])).comp z (by fun_prop)).differentiableWithinAt
    · have hP : 0 < (c i+z).re := by simp only [Complex.add_re]; linarith [hc i,hz.1]
      exact ((((hg hP).comp z (by fun_prop)).inv (Complex.Gamma_ne_zero_of_re_pos hP))).differentiableWithinAt
    · have hP : 0 < (d i-z).re := by simp only [Complex.sub_re]; linarith [hd i,hz.2]
      exact ((((hg hP).comp z (by fun_prop)).inv (Complex.Gamma_ne_zero_of_re_pos hP))).differentiableWithinAt
    · change DifferentiableWithinAt ℂ (fun w : ℂ ↦ Complex.sin ((π:ℂ)*(e i+w))) _ _
      fun_prop
  have hB (i : T) : ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ,
      ‖f i ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (ρ i*|y|) := by
    rcases i with (((i | i) | (i | i)) | i)
    · simpa only [f,ρ,Sum.elim_inl,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,← sub_eq_add_neg] using
        exists_Gamma_affineFactor_bound (a i) (-1) (by norm_num) (by linarith [ha i]) (by linarith [ha i])
    · simpa only [f,ρ,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_one,one_mul] using
        exists_Gamma_affineFactor_bound (b i) 1 (by norm_num) (by linarith [hb i]) (by linarith [hb i])
    · simpa only [f,ρ,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_one,one_mul] using
        exists_Gamma_inv_affineFactor_bound (c i) 1 (by norm_num) (by linarith [hc i]) (by linarith [hc i])
    · simpa only [f,ρ,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,← sub_eq_add_neg] using
        exists_Gamma_inv_affineFactor_bound (d i) (-1) (by norm_num) (by linarith [hd i]) (by linarith [hd i])
    · exact exists_sine_affineFactor_bound (e i)
  simpa only [hF] using integral_verticalProduct_eq_of_rate_sum_neg f ρ hlr hρ hDiff hB

end HalfSpaceKPZ.Polymer
