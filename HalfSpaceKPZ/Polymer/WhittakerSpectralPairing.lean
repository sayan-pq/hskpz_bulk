module

public import HalfSpaceKPZ.Polymer.WhittakerSpectralAmplitude
public import HalfSpaceKPZ.Polymer.WhittakerWavePackets
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Permutations and spectral coordinate changes for Whittaker packets -/

public section

open Equiv Filter Finset MeasureTheory Real
open scoped ComplexConjugate ContDiff Topology

namespace HalfSpaceKPZ.Polymer

/-- Permute the coordinates of the real spectrum. -/
@[expose] def whittakerSpectrumPerm {n : ℕ} (σ : Perm (Fin (n+1))) (x : WhittakerSpectrum n) :
    WhittakerSpectrum n := WithLp.toLp 2 (fun i ↦ x (σ i))

/-- Relabeling spectral coordinates preserves Lebesgue measure. -/
theorem measurePreserving_whittakerSpectrumPerm {n : ℕ} (σ : Perm (Fin (n+1))) :
    MeasurePreserving (whittakerSpectrumPerm σ) volume volume := by
  let e := MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)
  let p := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) ↦ ℝ) σ.symm
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) ↦ ℝ) σ.symm
  have h₁ : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  have h₂ : MeasurePreserving e.symm volume volume := PiLp.volume_preserving_ofLp _
  convert h₁.comp (hp.comp h₂) using 1
  funext x
  apply WithLp.ofLp_injective
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ ↦ ℝ) x.ofLp (σ i)
  simpa [e,p,whittakerSpectrumPerm,Function.comp_apply] using h.symm

/-- The scale change from the real spectral difference to Fourier
frequency introduces exactly `(2π)^(n+1)`. -/
theorem integral_whittakerSpectrum_eq_rescaled {n : ℕ} (x : WhittakerSpectrum n)
    (F : WhittakerSpectrum n → ℂ) :
    (∫ y, F y) = ((2*π)^(n+1):ℝ) • ∫ t : WhittakerSpectrum n, F (x+(2*π) • t) := by
  let H (y : WhittakerSpectrum n) := F (x+y)
  have h : (∫ y, H y) = ∫ y, F y :=
    (measurePreserving_add_left volume x).integral_comp (MeasurableEquiv.addLeft x).measurableEmbedding F
  have hS := Measure.integral_comp_smul_of_nonneg (volume : Measure (WhittakerSpectrum n)) H (2*π)
    (hR := mul_nonneg two_pos.le pi_pos.le)
  have hd : Module.finrank ℝ (WhittakerSpectrum n) = n+1 := by simp [WhittakerSpectrum]
  rw [hd,h] at hS
  change (∫ y, F y) = _ • (∫ t : WhittakerSpectrum n, H ((2*π) • t))
  rw [hS,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero pi_ne_zero)),one_smul]

/-- One permutation term in the regulated Gram pairing after the two
linear Vandermondes have been canceled. -/
@[expose] noncomputable def whittakerGramPermTerm {n : ℕ} (f g : WhittakerSpectrum n → ℂ)
    (ε : ℝ) (σ : Perm (Fin (n+1))) (x y : WhittakerSpectrum n) : ℂ :=
  ((Equiv.Perm.sign σ:ℤ):ℂ)*(∏ j, whittakerGammaRegulator ε ((y (σ j)-x j)/(2*π)))*
    (∏ j, ∏ i ∈ univ.erase (σ j), Complex.Gamma (whittakerGramDifference ε (x j) (y i)+1))*
    f y*conj (g x)*(whittakerSklyaninSinhFactor (⇑y):ℂ)*(whittakerSklyaninSinhFactor (⇑x):ℂ)

/-- For a symmetric spectral test, every permutation term has the same
matched-coordinate form after relabeling the second spectrum. -/
theorem whittakerGramPermTerm_eq_matched {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f g : WhittakerSpectrum n → ℂ)
    (hf : ∀ (σ : Perm (Fin (n+1))) x, f (whittakerSpectrumPerm σ x) = f x)
    (σ : Perm (Fin (n+1))) (x t : WhittakerSpectrum n) :
    whittakerGramPermTerm f g ε σ x (whittakerSpectrumPerm σ.symm (x+(2*π) • t)) =
      (∏ i, whittakerGammaRegulator ε (t i))*whittakerMatchedAmplitude f g (sqrt ε) x t := by
  let y : WhittakerSpectrum n := x+(2*π) • t
  let z := whittakerSpectrumPerm σ.symm y
  have hy (i : Fin (n+1)) : z i = y (σ.symm i) := rfl
  have hR (i : Fin (n+1)) : (z (σ i)-x i)/(2*π) = t i := by
    rw [hy,Equiv.symm_apply_apply]
    simp only [y,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero pi_ne_zero)
  have hs : (whittakerSklyaninSinhFactor (⇑z):ℂ) =
      ((Equiv.Perm.sign σ:ℤ):ℂ)*(whittakerSklyaninSinhFactor (⇑y):ℂ) := by
    have hh := whittakerSklyaninSinhFactor_comp_perm (⇑y) σ.symm
    rw [Equiv.Perm.sign_symm] at hh
    exact_mod_cast hh
  have hsign₂ : (((Equiv.Perm.sign σ:ℤ):ℂ))^2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hΓ (j : Fin (n+1)) : (∏ i ∈ univ.erase (σ j),
      Complex.Gamma (whittakerGramDifference ε (x j) (z i)+1)) =
      ∏ i ∈ univ.erase j, Complex.Gamma (whittakerGramDifference ε (x j) (y i)+1) := by
    apply prod_nbij' σ.symm σ
    · intro i hi
      have h := (mem_erase.mp hi).1
      exact mem_erase.mpr ⟨fun he ↦ h (σ.injective (by simpa using congrArg σ he)),mem_univ _⟩
    · intro i hi
      exact mem_erase.mpr ⟨σ.injective.ne (mem_erase.mp hi).1,mem_univ _⟩
    · intro i _; exact σ.apply_symm_apply i
    · intro i _; exact σ.symm_apply_apply i
    · intro i _; rw [hy]
  have hProd : (∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
      Complex.Gamma (whittakerGramDifference ε (x p.2) (y p.1)+1)) =
      ∏ j, ∏ i ∈ univ.erase j, Complex.Gamma (whittakerGramDifference ε (x j) (y i)+1) := by
    rw [Fintype.prod_prod_type,Finset.prod_comm]
    apply prod_congr rfl
    intro j _
    rw [← prod_erase_mul _ _ (mem_univ j)]
    simp only [ite_true,mul_one]
    exact prod_congr rfl fun i hi ↦ ite_eq_right (mem_erase.mp hi).1
  change whittakerGramPermTerm f g ε σ x z = _
  simp only [whittakerGramPermTerm,hR,hΓ,hs,z,hf,whittakerMatchedAmplitude,Real.sq_sqrt hε.le,hProd,y]
  linear_combination ((∏ i, whittakerGammaRegulator ε (t i))*
    (∏ j, ∏ i ∈ univ.erase j, Complex.Gamma (whittakerGramDifference ε (x j) (y i)+1))*
    f y*conj (g x)*(whittakerSklyaninSinhFactor (⇑y):ℂ)*(whittakerSklyaninSinhFactor (⇑x):ℂ))*hsign₂

/-- The matched form integrates each permutation contribution with the
same Jacobian in real spectral coordinates. -/
theorem integral_whittakerGramPermTerm_eq_matched {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f g : WhittakerSpectrum n → ℂ)
    (hf : ∀ (σ : Perm (Fin (n+1))) x, f (whittakerSpectrumPerm σ x) = f x)
    (σ : Perm (Fin (n+1))) (x : WhittakerSpectrum n) :
    (∫ y, whittakerGramPermTerm f g ε σ x y) = ((2*π)^(n+1):ℝ) •
      ∫ t : WhittakerSpectrum n, (∏ i, whittakerGammaRegulator ε (t i))*whittakerMatchedAmplitude f g (sqrt ε) x t := by
  let e : WhittakerSpectrum n ≃ᵐ WhittakerSpectrum n :=
    { toFun := whittakerSpectrumPerm σ.symm
      invFun := whittakerSpectrumPerm σ
      left_inv := fun y ↦ by apply WithLp.ofLp_injective; funext i; simp [whittakerSpectrumPerm]
      right_inv := fun y ↦ by apply WithLp.ofLp_injective; funext i; simp [whittakerSpectrumPerm]
      measurable_toFun := (measurePreserving_whittakerSpectrumPerm σ.symm).measurable
      measurable_invFun := (measurePreserving_whittakerSpectrumPerm σ).measurable }
  have hp : MeasurePreserving e volume volume := measurePreserving_whittakerSpectrumPerm σ.symm
  rw [← hp.integral_comp' (whittakerGramPermTerm f g ε σ x)]
  rw [integral_whittakerSpectrum_eq_rescaled x]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ whittakerGramPermTerm_eq_matched hε f g hf σ x t

private theorem integrable_whittakerGramPermTerm {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f g : WhittakerSpectrum n → ℂ} (hf : Continuous f) (hfK : HasCompactSupport f)
    (σ : Perm (Fin (n+1))) (x : WhittakerSpectrum n) :
    Integrable (whittakerGramPermTerm f g ε σ x) := by
  let X := WhittakerSpectrum n
  have hcoord (i : Fin (n+1)) : Continuous (fun y : X ↦ y i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) ↦ ℝ) i).continuous
  have hΓ (j i : Fin (n+1)) : Continuous (fun y : X ↦ Complex.Gamma (whittakerGramDifference ε (x j) (y i)+1)) := by
    have hArg : ContDiff ℝ ∞ (fun y : X ↦ whittakerGramDifference ε (x j) (y i)+1) := by
      have hc : ContDiff ℝ ∞ (fun y : X ↦ y i) := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) ↦ ℝ) i).contDiff
      unfold whittakerGramDifference
      exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (hc.sub contDiff_const)).mul contDiff_const)).add
        contDiff_const
    exact (contDiff_Gamma_of_pos_re hArg fun y ↦ by
      simp only [whittakerGramDifference,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero,Complex.one_re]
      positivity).continuous
  have hR (i : Fin (n+1)) : Continuous (fun y : X ↦ whittakerGammaRegulator ε ((y (σ i)-x i)/(2*π))) := by
    have hh (y : X) : whittakerGammaRegulator ε ((y (σ i)-x i)/(2*π)) =
        Complex.exp (-(whittakerGramDifference ε (x i) (y (σ i)))*(log ε:ℂ))*
          Complex.Gamma (whittakerGramDifference ε (x i) (y (σ i))) := by
      unfold whittakerGammaRegulator whittakerGramDifference
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero pi_ne_zero)]
    simp_rw [hh]
    have hArg : ContDiff ℝ ∞ (fun y : X ↦ whittakerGramDifference ε (x i) (y (σ i))) := by
      have hc : ContDiff ℝ ∞ (fun y : X ↦ y (σ i)) := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) ↦ ℝ) (σ i)).contDiff
      unfold whittakerGramDifference
      exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (hc.sub contDiff_const)).mul contDiff_const)
    exact (Complex.continuous_exp.comp (hArg.continuous.neg.mul continuous_const)).mul
      ((contDiff_Gamma_of_pos_re hArg fun y ↦ by
        simpa [whittakerGramDifference,Complex.add_re,Complex.mul_re] using hε).continuous)
  have hs : Continuous (fun y : X ↦ (whittakerSklyaninSinhFactor (⇑y):ℂ)) := by
    exact Complex.continuous_ofReal.comp ((continuous_whittakerSklyaninSinhFactor _).comp (PiLp.continuous_ofLp _ _))
  have hc : Continuous (whittakerGramPermTerm f g ε σ x) := by
    unfold whittakerGramPermTerm
    exact (((((continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hR i)).mul
      (continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun i _ ↦ hΓ j i)).mul hf).mul
      continuous_const).mul hs).mul continuous_const
  have hSup : HasCompactSupport (whittakerGramPermTerm f g ε σ x) :=
    hfK.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy ↦ by
      apply subset_tsupport f
      intro h
      exact hy (by simp [whittakerGramPermTerm,h])) isClosed_closure)
  exact hc.integrable_of_hasCompactSupport hSup

/-- The Sklyanin density before dividing by the Weyl group order and
the Fourier normalization. -/
@[expose] noncomputable def whittakerSpectralWeight {n : ℕ} (x : WhittakerSpectrum n) : ℝ :=
  ∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
    ‖Complex.Gamma (((x p.1-x p.2:ℝ):ℂ)*Complex.I)‖⁻¹

theorem continuous_whittakerSpectralWeight {n : ℕ} : Continuous (whittakerSpectralWeight (n := n)) := by
  have h (x : WhittakerSpectrum n) : whittakerSpectralWeight x =
      (Matrix.vandermonde (⇑x)).det*whittakerSklyaninSinhFactor (⇑x) :=
    whittakerSklyanin_ordered_gamma_product_eq_mul_sinh (⇑x)
  rw [show whittakerSpectralWeight (n := n) = fun x : WhittakerSpectrum n ↦
    (Matrix.vandermonde (⇑x)).det*whittakerSklyaninSinhFactor (⇑x) from funext h]
  have hd : Continuous (fun x : WhittakerSpectrum n ↦ (Matrix.vandermonde (⇑x)).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) ↦ ℝ) i).continuous).pow j.val
  exact hd.mul ((continuous_whittakerSklyaninSinhFactor _).comp (PiLp.continuous_ofLp _ _))

/-- The explicit complex Gamma product in the regulated Gram pairing. -/
@[expose] noncomputable def whittakerGramProduct {n : ℕ} (ε : ℝ) (x y : WhittakerSpectrum n) : ℂ :=
  let z := (((n+1:ℕ):ℂ)*(ε:ℂ)) + (∑ i : Fin (n+1), ((y i:ℂ)-(x i:ℂ)))*Complex.I
  Complex.exp (-z*(log ε:ℂ))*∏ i, ∏ j, Complex.Gamma (whittakerGramDifference ε (x j) (y i))

private theorem whittakerGramProduct_mul_spectralWeights {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f g : WhittakerSpectrum n → ℂ) (x y : WhittakerSpectrum n) :
    whittakerGramProduct ε x y*(f y*conj (g x))*
        (whittakerSpectralWeight x:ℂ)*(whittakerSpectralWeight y:ℂ) =
      ∑ σ : Perm (Fin (n+1)), whittakerGramPermTerm f g ε σ x y := by
  let z := (((n+1:ℕ):ℂ)*(ε:ℂ)) + (∑ i : Fin (n+1), ((y i:ℂ)-(x i:ℂ)))*Complex.I
  have hW (p : WhittakerSpectrum n) : (whittakerSpectralWeight p:ℂ) =
      ((Matrix.vandermonde (⇑p)).det:ℂ)*(whittakerSklyaninSinhFactor (⇑p):ℂ) := by
    unfold whittakerSpectralWeight
    rw [whittakerSklyanin_ordered_gamma_product_eq_mul_sinh,Complex.ofReal_mul]
  rw [hW x,hW y]
  calc
    _ = (Complex.exp (-z*(log ε:ℂ))*
          (((Matrix.vandermonde (⇑x)).det:ℂ)*((Matrix.vandermonde (⇑y)).det:ℂ)*
            (∏ i, ∏ j, Complex.Gamma (whittakerGramDifference ε (x j) (y i))))) *
        f y*conj (g x)*(whittakerSklyaninSinhFactor (⇑y):ℂ)*(whittakerSklyaninSinhFactor (⇑x):ℂ) := by
      unfold whittakerGramProduct z
      ring
    _ = _ := by
      have h := whittakerGammaGram_eq_sum_matched hε (⇑x) (⇑y)
      dsimp only at h
      rw [h]
      simp only [Finset.sum_mul,whittakerGramPermTerm]

/-- The full regulated spectral pairing converges for symmetric compact
smooth packets, with the exact Weyl group and Fourier constants. -/
theorem tendsto_integral_whittakerGramProduct_mul_spectralWeights {n : ℕ}
    {f g : WhittakerSpectrum n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g)
    (hfSym : ∀ (σ : Perm (Fin (n+1))) x, f (whittakerSpectrumPerm σ x) = f x) :
    let c := ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)
    Tendsto (fun ε : ℝ ↦ ∫ x : WhittakerSpectrum n, ∫ y : WhittakerSpectrum n,
      whittakerGramProduct ε x y*(f y*conj (g x))*
        (whittakerSpectralWeight x:ℂ)*(whittakerSpectralWeight y:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (c • ∫ x, f x*conj (g x)*(whittakerSpectralWeight x:ℂ))) := by
  intro c
  have h := (tendsto_integral_whittakerMatchedAmplitude hf hg hfK hgK).const_smul c
  simp_rw [whittakerMatchedAmplitude_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have ht (x : WhittakerSpectrum n) :
      (∫ y : WhittakerSpectrum n, whittakerGramProduct ε x y*(f y*conj (g x))*
        (whittakerSpectralWeight x:ℂ)*(whittakerSpectralWeight y:ℂ)) =
      c • ∫ t : WhittakerSpectrum n,
        (∏ i, whittakerGammaRegulator ε (t i))*whittakerMatchedAmplitude f g (sqrt ε) x t := by
    simp_rw [whittakerGramProduct_mul_spectralWeights hε f g x]
    rw [integral_finsetSum _ (fun σ _ ↦ integrable_whittakerGramPermTerm hε hf.continuous hfK σ x)]
    simp_rw [integral_whittakerGramPermTerm_eq_matched hε f g hfSym _ x]
    simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,c]
    rw [mul_comm]
  simp_rw [ht,integral_smul]

/-- The spectral test with the unnormalized Sklyanin density included. -/
@[expose] noncomputable def whittakerWeightedTest {n : ℕ} (f : WhittakerSpectrum n → ℂ)
    (x : Fin (n+1) → ℝ) : ℂ :=
  let y : WhittakerSpectrum n := WithLp.toLp 2 x
  f y*(whittakerSpectralWeight y:ℂ)

theorem continuous_integrable_whittakerWeightedTest {n : ℕ} {f : WhittakerSpectrum n → ℂ}
    (hf : Continuous f) (hfK : HasCompactSupport f) :
    Continuous (whittakerWeightedTest f) ∧ Integrable (whittakerWeightedTest f) := by
  let X := Fin (n+1) → ℝ
  let e := MeasurableEquiv.toLp 2 X
  have hW : Continuous (fun x : X ↦ ((whittakerSpectralWeight (e x)):ℂ)) := by
    exact Complex.continuous_ofReal.comp (continuous_whittakerSpectralWeight.comp (PiLp.continuous_toLp _ _))
  have hc : Continuous (whittakerWeightedTest f) :=
    (hf.comp (PiLp.continuous_toLp _ _)).mul hW
  have hK : HasCompactSupport (fun x : X ↦ f (e x)) :=
    hfK.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin (n+1) ↦ ℝ)).symm
  have hK' : HasCompactSupport (whittakerWeightedTest f) := by
    change HasCompactSupport ((fun x : X ↦ f (e x)) * fun x ↦ (whittakerSpectralWeight (e x):ℂ))
    exact hK.mul_right
  exact ⟨hc,hc.integrable_of_hasCompactSupport hK'⟩

private theorem integral_whittakerWeightedTest_gram_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f g : WhittakerSpectrum n → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) :
    (∫ d, (grskWhittakerGramWeight ε d:ℂ)*grskWhittakerWavePacket (whittakerWeightedTest f) d*
      conj (grskWhittakerWavePacket (whittakerWeightedTest g) d)) =
      ∫ x : WhittakerSpectrum n, ∫ y : WhittakerSpectrum n, whittakerGramProduct ε x y*
        (f y*conj (g x))*(whittakerSpectralWeight x:ℂ)*(whittakerSpectralWeight y:ℂ) := by
  let X := Fin (n+1) → ℝ
  let e := MeasurableEquiv.toLp 2 X
  let D (p : WhittakerSpectrum n × WhittakerSpectrum n) := whittakerGramProduct ε p.2 p.1*
    (f p.1*conj (g p.2))*(whittakerSpectralWeight p.2:ℂ)*(whittakerSpectralWeight p.1:ℂ)
  obtain ⟨mf,hf'⟩ := continuous_integrable_whittakerWeightedTest hf hfK
  obtain ⟨mg,hg'⟩ := continuous_integrable_whittakerWeightedTest hg hgK
  obtain ⟨_,hI,h⟩ := grskWhittakerWavePacket_gram_integrable_and_eq hε mf.measurable mg.measurable hf' hg'
  have hP : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  let P := e.prodCongr e
  have hPP : MeasurePreserving P (volume.prod volume) (volume.prod volume) := hP.prod hP
  have hEq : D ∘ P = grskWhittakerSpectralGramTerm ε (whittakerWeightedTest f) (whittakerWeightedTest g) := by
    funext p
    change D (WithLp.toLp 2 p.1,WithLp.toLp 2 p.2) = _
    unfold D grskWhittakerSpectralGramTerm whittakerWeightedTest whittakerGramProduct
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_sub]
    ring
  have hDI : Integrable D (volume.prod volume) :=
    (hPP.integrable_comp_emb P.measurableEmbedding).mp (hEq ▸ hI)
  rw [h,← hEq]
  change (∫ p : X × X, D (P p) ∂volume.prod volume) = _
  rw [hPP.integral_comp' D,integral_prod_symm D hDI]

/-- The inverse Whittaker wave packet of a symmetric compact smooth test
has its exact `L²` norm. The factor is the reciprocal of the normalization
used for the unnormalized spectral weight in the packet. -/
theorem integral_norm_sq_grskWhittakerWeightedPacket {n : ℕ} {f : WhittakerSpectrum n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (hfSym : ∀ (σ : Perm (Fin (n+1))) x, f (whittakerSpectrumPerm σ x) = f x) :
    let c := ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)
    Integrable (fun d ↦ ‖grskWhittakerWavePacket (whittakerWeightedTest f) d‖^2) ∧
      (∫ d, ‖grskWhittakerWavePacket (whittakerWeightedTest f) d‖^2) =
        c*∫ x, ‖f x‖^2*whittakerSpectralWeight x := by
  intro c
  let F := whittakerWeightedTest f
  let P := grskWhittakerWavePacket F
  obtain ⟨mF,hF⟩ := continuous_integrable_whittakerWeightedTest hf.continuous hfK
  have mP : Measurable P := measurable_grskWhittakerWavePacket mF.measurable
  have hC (z : ℂ) : z*conj z = (‖z‖^2:ℝ) := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hI (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun d ↦ grskWhittakerGramWeight ε d*‖P d‖^2) := by
    have hi := (grskWhittakerWavePacket_gram_integrable_and_eq hε mF.measurable mF.measurable hF hF).1.norm
    simpa only [P,F,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ grskWhittakerGramWeight ε _ from exp_nonneg _),pow_two,mul_assoc] using hi
  apply integral_eq_of_tendsto_grskWhittakerGramWeight (mP.norm.pow_const _) (fun _ ↦ by positivity) hI
  have hLim := tendsto_integral_whittakerGramProduct_mul_spectralWeights hf hf hfK hfK hfSym
  have hPhys := hLim.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦
    (integral_whittakerWeightedTest_gram_eq hε hf.continuous hf.continuous hfK hfK).symm)
  have he (ε : ℝ) (d : GRSKAnchorDiag (n+1)) :
      (grskWhittakerGramWeight ε d:ℂ)*P d*conj (P d) =
        ((grskWhittakerGramWeight ε d*‖P d‖^2:ℝ):ℂ) := by
    rw [mul_assoc,hC,Complex.ofReal_mul]
  change Tendsto (fun ε : ℝ ↦ ∫ d, (grskWhittakerGramWeight ε d:ℂ)*P d*conj (P d))
    (𝓝[>] (0:ℝ)) _ at hPhys
  simp_rw [he,hC,← Complex.ofReal_mul,integral_complex_ofReal,Complex.real_smul] at hPhys
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hPhys
  have hEq : (Complex.re ∘ fun ε : ℝ ↦ Complex.ofReal (∫ d, grskWhittakerGramWeight ε d*‖P d‖^2)) =
      fun ε ↦ ∫ d, grskWhittakerGramWeight ε d*‖P d‖^2 := by
    funext ε
    exact Complex.ofReal_re _
  rw [hEq] at hRe
  simpa only [← Complex.ofReal_mul,Complex.ofReal_re,c] using hRe

/-- The inverse pairing on permutation-invariant compact smooth spectral
tests has the exact Whittaker Plancherel normalization. -/
theorem integral_grskWhittakerWeightedPacket_pairing {n : ℕ} {f g : WhittakerSpectrum n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfK : HasCompactSupport f) (hgK : HasCompactSupport g)
    (hfSym : ∀ (σ : Perm (Fin (n+1))) x, f (whittakerSpectrumPerm σ x) = f x)
    (hgSym : ∀ (σ : Perm (Fin (n+1))) x, g (whittakerSpectrumPerm σ x) = g x) :
    let c := ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)
    (∫ d, grskWhittakerWavePacket (whittakerWeightedTest f) d*
        conj (grskWhittakerWavePacket (whittakerWeightedTest g) d)) =
      c • ∫ x, f x*conj (g x)*(whittakerSpectralWeight x:ℂ) := by
  intro c
  let A := grskWhittakerWavePacket (whittakerWeightedTest f)
  let B := grskWhittakerWavePacket (whittakerWeightedTest g)
  let P (d : GRSKAnchorDiag (n+1)) := A d*conj (B d)
  obtain ⟨mF,hF⟩ := continuous_integrable_whittakerWeightedTest hf.continuous hfK
  obtain ⟨mG,hG⟩ := continuous_integrable_whittakerWeightedTest hg.continuous hgK
  have mP : Measurable P := (measurable_grskWhittakerWavePacket mF.measurable).mul
    (Complex.continuous_conj.measurable.comp (measurable_grskWhittakerWavePacket mG.measurable))
  have hI : Integrable P := by
    refine (((integral_norm_sq_grskWhittakerWeightedPacket hf hfK hfSym).1.add
      (integral_norm_sq_grskWhittakerWeightedPacket hg hgK hgSym).1).div_const 2).mono'
        mP.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
    unfold P
    rw [norm_mul,Complex.norm_conj]
    change ‖A d‖*‖B d‖ ≤ (‖A d‖^2+‖B d‖^2)/2
    nlinarith [sq_nonneg (‖A d‖-‖B d‖)]
  have hW : Integrable (fun d ↦ (grskWhittakerGramWeight 1 d:ℂ)*P d) := by
    simpa only [P,A,B,mul_assoc] using
      (grskWhittakerWavePacket_gram_integrable_and_eq one_pos mF.measurable mG.measurable hF hG).1
  have hPhys : Tendsto (fun ε : ℝ ↦ ∫ d, (grskWhittakerGramWeight ε d:ℂ)*P d)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ d, P d)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun d ↦ ‖P d‖+‖(grskWhittakerGramWeight 1 d:ℂ)*P d‖)
      (Eventually.of_forall fun ε ↦ (((Complex.continuous_ofReal.comp
        (continuous_grskWhittakerGramWeight ε)).measurable).mul mP).aestronglyMeasurable)
      ?_ (hI.norm.add hW.norm) ?_
    · have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
      filter_upwards [self_mem_nhdsWithin,hlt] with ε hε hε'
      apply ae_of_all
      intro d
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ grskWhittakerGramWeight ε d from
        exp_nonneg _),Real.norm_of_nonneg (show 0 ≤ grskWhittakerGramWeight 1 d from exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (grskWhittakerGramWeight_le_one_add hε.le hε'.le d)
        (norm_nonneg _)).trans_eq (by ring)
    · apply ae_of_all
      intro d
      simpa only [Function.comp_apply,Complex.ofReal_one,one_mul] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_grskWhittakerGramWeight d)).mul_const (P d)
  have hSpectral := (tendsto_integral_whittakerGramProduct_mul_spectralWeights hf hg hfK hgK hfSym).congr'
    (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ by
      simpa only [P,A,B,mul_assoc] using
        (integral_whittakerWeightedTest_gram_eq hε hf.continuous hg.continuous hfK hgK).symm)
  exact tendsto_nhds_unique hPhys hSpectral

end HalfSpaceKPZ.Polymer
