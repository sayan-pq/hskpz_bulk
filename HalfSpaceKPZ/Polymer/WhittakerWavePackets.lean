module

public import HalfSpaceKPZ.Polymer.WhittakerGramRegularization

/-! # Absolutely convergent regularized pairings of Whittaker packets -/

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 500000 in
/-- The Whittaker integral is jointly measurable in its spectral
parameters and the logarithmic diagonal. -/
theorem measurable_uncurry_grskComplexWhittakerIntegral {n : ℕ} :
    Measurable (Function.uncurry (grskComplexWhittakerIntegral (n := n))) := by
  let P := (Fin (n+1) → ℂ) × GRSKAnchorPattern (n+1)
  let A (p : P) (i : Fin (n+1) × Fin (n+1)) :=
    (grskSymmetricAnchorCoordinates (n+1)).symm p.2 (grskLowerRepresentative i)
  have mA : Measurable A := by
    apply Measurable.of_eval
    intro i
    change Measurable (Function.eval (grskLowerRepresentative i) ∘
      ((grskSymmetricAnchorCoordinates (n+1)).symm ∘ (Prod.snd : P → GRSKAnchorPattern (n+1))))
    exact (measurable_pi_apply (grskLowerRepresentative i)).comp
      ((grskSymmetricAnchorCoordinates (n+1)).symm.measurable.comp measurable_snd)
  have mC : Measurable (fun x : ℝ ↦ (x:ℂ)) := Complex.continuous_ofReal.measurable
  have mW : Measurable (fun p : P ↦ grskComplexSpectralAnchorWeight p.1 p.2) := by
    have mE : Measurable (fun p : P ↦ (grskLowerEnergy (expArray (A p)):ℂ)) := by
      change Measurable (Complex.ofReal ∘ (fun x ↦ grskLowerEnergy (expArray x)) ∘ A)
      exact mC.comp ((measurable_grskLowerEnergy_expArray _).comp mA)
    have mT (j : Fin (n+1)) : Measurable (fun p : P ↦ (log (grskColumnType (expArray (A p)) j):ℂ)) := by
      change Measurable (Complex.ofReal ∘ (fun x ↦ log (grskColumnType (expArray x) j)) ∘ A)
      exact mC.comp ((measurable_grskColumnType_expArray n j).log.comp mA)
    change Measurable (fun p : P ↦ Complex.exp
      (-(grskLowerEnergy (expArray (A p)):ℂ)-∑ j, p.1 j*(Real.log (grskColumnType (expArray (A p)) j):ℂ)))
    apply Complex.continuous_exp.measurable.comp
    exact mE.neg.sub (Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).mul (mT j))
  let e (p : ((Fin (n+1) → ℂ) × GRSKAnchorDiag (n+1)) × GRSKAnchorOff (n+1)) : P :=
    (p.1.1,(p.1.2,p.2))
  have me : Measurable e := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have h : Measurable ((fun p : P ↦ grskComplexSpectralAnchorWeight p.1 p.2) ∘ e) := mW.comp me
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Moving the spectrum along imaginary directions preserves the modulus
of the triangular integrand. -/
theorem norm_grskComplexSpectralAnchorWeight_imaginary {n : ℕ} (ξ : Fin (n+1) → ℝ)
    (p : GRSKAnchorPattern (n+1)) :
    ‖grskComplexSpectralAnchorWeight (fun j ↦ (ξ j:ℂ)*Complex.I) p‖ =
      exp (-grskLowerEnergy (grskExpandAnchorPattern p)) := by
  rw [grskComplexSpectralAnchorWeight,Complex.norm_exp]
  congr 1
  simp [grskComplexSpectralPatternExponent,Complex.sub_re,Complex.mul_re,Complex.re_sum]

/-- The zero-spectrum Whittaker function is real and nonnegative, and
dominates the modulus of all imaginary-spectrum Whittaker functions. -/
theorem norm_grskComplexWhittakerIntegral_imaginary_le {n : ℕ} (ξ : Fin (n+1) → ℝ)
    (d : GRSKAnchorDiag (n+1)) :
    ‖grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) d‖ ≤
      (grskComplexWhittakerIntegral (fun _ ↦ 0) d).re := by
  unfold grskComplexWhittakerIntegral
  have h : (fun q : GRSKAnchorOff (n+1) ↦ grskComplexSpectralAnchorWeight (fun _ ↦ 0) (d,q)) =
      fun q ↦ (exp (-grskLowerEnergy (grskExpandAnchorPattern (d,q))):ℂ) := by
    ext q
    simp only [grskComplexSpectralAnchorWeight,grskComplexSpectralPatternExponent,
      zero_mul,sum_const_zero,sub_zero,← Complex.ofReal_neg,← Complex.ofReal_exp]
  rw [h,integral_complex_ofReal,Complex.ofReal_re]
  simpa only [norm_grskComplexSpectralAnchorWeight_imaginary] using
    (norm_integral_le_integral_norm (fun q : GRSKAnchorOff (n+1) ↦
      grskComplexSpectralAnchorWeight (fun j ↦ (ξ j:ℂ)*Complex.I) (d,q)))

/-- Whittaker functions with real coordinates on the imaginary spectrum. -/
@[expose] noncomputable def grskImaginaryWhittaker {n : ℕ} (x : Fin (n+1) → ℝ)
    (d : GRSKAnchorDiag (n+1)) : ℂ :=
  grskComplexWhittakerIntegral (fun j ↦ (x j:ℂ)*Complex.I) d

theorem measurable_uncurry_grskImaginaryWhittaker {n : ℕ} :
    Measurable (Function.uncurry (grskImaginaryWhittaker (n := n))) := by
  have m : Measurable (fun x : Fin (n+1) → ℝ ↦ fun j ↦ (x j:ℂ)*Complex.I) :=
    Measurable.of_eval fun j ↦ ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)).mul_const _)
  let e (p : (Fin (n+1) → ℝ) × GRSKAnchorDiag (n+1)) : (Fin (n+1) → ℂ) × GRSKAnchorDiag (n+1) :=
    ((fun j ↦ (p.1 j:ℂ)*Complex.I),p.2)
  have me : Measurable e := (m.comp measurable_fst).prodMk measurable_snd
  change Measurable (Function.uncurry (grskComplexWhittakerIntegral (n := n)) ∘ e)
  exact measurable_uncurry_grskComplexWhittakerIntegral.comp me

theorem norm_grskImaginaryWhittaker_le_zero {n : ℕ} (x : Fin (n+1) → ℝ)
    (d : GRSKAnchorDiag (n+1)) :
    ‖grskImaginaryWhittaker x d‖ ≤ ‖grskImaginaryWhittaker (fun _ ↦ 0) d‖ := by
  have h₀ : grskImaginaryWhittaker (fun _ ↦ 0) d = grskComplexWhittakerIntegral (fun _ ↦ 0) d := by
    simp [grskImaginaryWhittaker]
  rw [h₀]
  exact (norm_grskComplexWhittakerIntegral_imaginary_le x d).trans (Complex.re_le_norm _)

/-- The common pointwise envelope for imaginary-spectrum Whittaker
functions is square integrable against each positive Gram regularizer. -/
theorem integrable_grskWhittakerGramWeight_mul_zero_sq (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun d : GRSKAnchorDiag (n+1) ↦
      grskWhittakerGramWeight ε d*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖^2) := by
  have he := integral_grskWhittakerGramWeight_mul hε (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 0)
  have hΓ : Complex.Gamma (whittakerGramDifference ε 0 0) ≠ 0 := by
    simpa [whittakerGramDifference,Complex.Gamma_ofReal] using
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hε).ne'
  have hProd : (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma (whittakerGramDifference ε 0 0)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ prod_ne_zero_iff.mpr fun _ _ ↦ hΓ
  have hi := Integrable.of_integral_ne_zero (he.trans_ne (mul_ne_zero (Complex.exp_ne_zero _) hProd))
  simpa only [norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ grskWhittakerGramWeight ε _ from exp_nonneg _),
    Complex.norm_conj,pow_two,mul_assoc,grskImaginaryWhittaker] using hi.norm

/-- A spectral packet in logarithmic physical coordinates. The density of
the chosen spectral measure is included in the test function `f`. -/
@[expose] noncomputable def grskWhittakerWavePacket {n : ℕ} (f : (Fin (n+1) → ℝ) → ℂ)
    (d : GRSKAnchorDiag (n+1)) : ℂ :=
  ∫ x : Fin (n+1) → ℝ, f x*grskImaginaryWhittaker x d

theorem measurable_grskWhittakerWavePacket {n : ℕ} {f : (Fin (n+1) → ℝ) → ℂ} (hf : Measurable f) :
    Measurable (grskWhittakerWavePacket f) := by
  have hm : Measurable (fun p : (Fin (n+1) → ℝ) × GRSKAnchorDiag (n+1) ↦ f p.1*grskImaginaryWhittaker p.1 p.2) :=
    (hf.comp measurable_fst).mul measurable_uncurry_grskImaginaryWhittaker
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

/-- The spectral integrand for the regularized inner product of packets. -/
@[expose] noncomputable def grskWhittakerSpectralGramTerm {n : ℕ} (ε : ℝ)
    (f g : (Fin (n+1) → ℝ) → ℂ) (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) : ℂ :=
  f p.1*conj (g p.2)*
    (Complex.exp (-((((n+1:ℕ):ℂ)*(ε:ℂ))+
      (∑ i : Fin (n+1), (p.1 i-p.2 i:ℝ):ℂ)*Complex.I)*(log ε:ℂ))*
      ∏ i, ∏ j, Complex.Gamma (whittakerGramDifference ε (p.2 j) (p.1 i)))

/-- The spectral pairing of integrable packets is absolutely integrable
and represents their regularized physical inner product. -/
theorem grskWhittakerWavePacket_gram_integrable_and_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f g : (Fin (n+1) → ℝ) → ℂ} (mf : Measurable f) (mg : Measurable g) (hf : Integrable f) (hg : Integrable g) :
    let μ : Measure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := volume.prod volume
    Integrable (fun d ↦ (grskWhittakerGramWeight ε d:ℂ)*
      grskWhittakerWavePacket f d*conj (grskWhittakerWavePacket g d)) ∧
      Integrable (grskWhittakerSpectralGramTerm ε f g) μ ∧
      (∫ d, (grskWhittakerGramWeight ε d:ℂ)*grskWhittakerWavePacket f d*conj (grskWhittakerWavePacket g d)) =
        ∫ p, grskWhittakerSpectralGramTerm ε f g p ∂μ := by
  intro μ
  let X := Fin (n+1) → ℝ
  let ρ := (volume : Measure X).prod (volume : Measure X)
  let F (d : GRSKAnchorDiag (n+1)) (p : X × X) :=
    (grskWhittakerGramWeight ε d:ℂ)*grskImaginaryWhittaker p.1 d*conj (grskImaginaryWhittaker p.2 d)*
      (f p.1*conj (g p.2))
  have mW : Measurable (Function.uncurry F) := by
    have mConj : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
    have mK := measurable_uncurry_grskImaginaryWhittaker (n := n)
    have m₁ : Measurable (fun q : GRSKAnchorDiag (n+1) × (X × X) ↦ grskImaginaryWhittaker q.2.1 q.1) := by
      change Measurable (Function.uncurry grskImaginaryWhittaker ∘ fun q : GRSKAnchorDiag (n+1) × (X × X) ↦ (q.2.1,q.1))
      exact mK.comp (measurable_snd.fst.prodMk measurable_fst)
    have m₂ : Measurable (fun q : GRSKAnchorDiag (n+1) × (X × X) ↦ grskImaginaryWhittaker q.2.2 q.1) := by
      change Measurable (Function.uncurry grskImaginaryWhittaker ∘ fun q : GRSKAnchorDiag (n+1) × (X × X) ↦ (q.2.2,q.1))
      exact mK.comp (measurable_snd.snd.prodMk measurable_fst)
    exact (((Complex.continuous_ofReal.comp (continuous_grskWhittakerGramWeight ε)).measurable.comp
      measurable_fst).mul m₁ |>.mul (mConj.comp m₂)).mul
      ((mf.comp measurable_snd.fst).mul (mConj.comp (mg.comp measurable_snd.snd)))
  have hF : Integrable (Function.uncurry F) ((volume : Measure (GRSKAnchorDiag (n+1))).prod ρ) := by
    refine ((integrable_grskWhittakerGramWeight_mul_zero_sq n hε).mul_prod
      (hf.norm.mul_prod hg.norm)).mono' mW.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    unfold F Function.uncurry
    simp only [norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ grskWhittakerGramWeight ε q.1 from exp_nonneg _),pow_two]
    rw [mul_assoc (grskWhittakerGramWeight ε q.1)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)) (by positivity)
    exact mul_le_mul (norm_grskImaginaryWhittaker_le_zero _ _) (norm_grskImaginaryWhittaker_le_zero _ _)
      (norm_nonneg _) (norm_nonneg _)
  have hL (d : GRSKAnchorDiag (n+1)) :
      (grskWhittakerGramWeight ε d:ℂ)*grskWhittakerWavePacket f d*conj (grskWhittakerWavePacket g d) =
        ∫ p, F d p ∂ρ := by
    have h (p : X × X) : F d p = (grskWhittakerGramWeight ε d:ℂ)*
        ((f p.1*grskImaginaryWhittaker p.1 d)*conj (g p.2*grskImaginaryWhittaker p.2 d)) := by
      unfold F
      rw [map_mul]
      ring
    unfold grskWhittakerWavePacket ρ
    rw [← integral_conj]
    have hpair := integral_prod_mul (μ := (volume : Measure X)) (ν := (volume : Measure X))
      (fun x ↦ f x*grskImaginaryWhittaker x d) (fun y ↦ conj (g y*grskImaginaryWhittaker y d))
    simp_rw [h,integral_const_mul]
    rw [hpair,mul_assoc]
  have hEq (p : X × X) : (∫ d, F d p) = grskWhittakerSpectralGramTerm ε f g p := by
    dsimp only [F,grskImaginaryWhittaker,grskWhittakerSpectralGramTerm]
    rw [integral_mul_const,integral_grskWhittakerGramWeight_mul (x := p.2) (y := p.1) hε]
    ring
  refine ⟨hF.integral_prod_left.congr (ae_of_all _ fun d ↦ (hL d).symm),
    hF.integral_prod_right.congr (ae_of_all _ hEq),?_⟩
  simp_rw [hL]
  rw [integral_integral_swap hF]
  exact integral_congr_ae (ae_of_all _ hEq)

/-- The inverse packet is adjoint to the forward Whittaker transform
when the physical test is integrable against the zero-spectrum envelope. -/
theorem integral_grskWhittakerWavePacket_mul_conj_eq {n : ℕ}
    {f : (Fin (n+1) → ℝ) → ℂ} (mf : Measurable f) (hf : Integrable f)
    {H : GRSKAnchorDiag (n+1) → ℂ} (mH : Measurable H)
    (hH : Integrable (fun d ↦ ‖H d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖)) :
    (∫ d, grskWhittakerWavePacket f d*conj (H d)) =
      ∫ x, f x*conj (grskWhittakerTransform H x) := by
  let X := Fin (n+1) → ℝ
  let Y := GRSKAnchorDiag (n+1)
  let T (x : X) (d : Y) := f x*grskImaginaryWhittaker x d*conj (H d)
  have mC : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  have mT : Measurable (Function.uncurry T) :=
    ((mf.comp measurable_fst).mul measurable_uncurry_grskImaginaryWhittaker).mul (mC.comp (mH.comp measurable_snd))
  have hT : Integrable (Function.uncurry T) ((volume : Measure X).prod (volume : Measure Y)) := by
    refine (hf.norm.mul_prod hH).mono' mT.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simp only [Function.uncurry,T,norm_mul,Complex.norm_conj]
    rw [mul_assoc,mul_comm ‖H q.2‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (norm_grskImaginaryWhittaker_le_zero _ _) (norm_nonneg _)) (norm_nonneg _)
  have hF (d : Y) : grskWhittakerWavePacket f d*conj (H d) = ∫ x, T x d := by
    unfold grskWhittakerWavePacket T
    rw [integral_mul_const]
  have hG (x : X) : (∫ d, T x d) = f x*conj (grskWhittakerTransform H x) := by
    unfold T grskWhittakerTransform grskImaginaryWhittaker
    rw [← integral_conj]
    simp_rw [map_mul,Complex.conj_conj,mul_assoc,integral_const_mul]
    apply congrArg (f x * ·)
    apply integral_congr_ae
    exact ae_of_all _ fun _ ↦ mul_comm _ _
  simp_rw [hF]
  rw [← integral_integral_swap hT]
  simp_rw [hG]
  rfl

end HalfSpaceKPZ.Polymer
