module

public import HalfSpaceKPZ.Polymer.WhittakerHalfSquareComplex
public import HalfSpaceKPZ.Polymer.WhittakerOddBoundaryAbsolute
public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundaryNorm
public import HalfSpaceKPZ.Polymer.WhittakerPlancherel

/-! # The shifted boundary profiles for the finite Barraquand–Wang comparison -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

@[expose] def bwTrapezoidLeftProfile {n : ℕ} (θ α ρ : ℝ) : GRSKAnchorDiag (n+1) → ℂ :=
  grskWhittakerTrapezoidLeftProfile (ρ+θ) α

@[expose] def bwTrapezoidRightProfile {n : ℕ} (θ ρ u : ℝ) (d : GRSKAnchorDiag (n+1)) : ℂ :=
  Complex.exp (((ρ+2*θ)*(∑ i, d i):ℝ):ℂ) *
    whittakerRightTrapezoidProfile n ((2*θ:ℝ):ℂ) (2*u) (fun i ↦ -d i)

@[expose] def bwRectangleNorthShape {n : ℕ} (θ α ρ : ℝ) (i : Fin (n+1)) : ℂ :=
  if i = 0 then ((ρ+θ+α:ℝ):ℂ) else ((ρ+2*θ:ℝ):ℂ)

@[expose] def bwRectangleLeftProfile {n : ℕ} (θ α ρ : ℝ) : GRSKAnchorDiag (n+1) → ℂ :=
  grskWhittakerNorthProfile (bwRectangleNorthShape θ α ρ) 1

@[expose] def bwRectangleRightProfile {n : ℕ} (ρ u : ℝ) : GRSKAnchorDiag (n+1) → ℂ :=
  grskWhittakerSouthProfile (fun _ ↦ -(ρ:ℂ)) u

/-- Diagonal input constants and the alternating-type correction
on the trapezoid side relative to the rectangle. -/
@[expose] def bwTrapezoidProfileNormalization (n : ℕ) (θ α : ℝ) : ℂ :=
  Complex.exp (((2*α*(((n+1)/2:ℕ):ℝ)-(n+1:ℝ)*(θ+α))*log 2:ℝ):ℂ)

@[expose] def bwSpectralShift {n : ℕ} (ρ : ℝ) (ξ : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℂ :=
  (ρ:ℂ)+(ξ i:ℂ)*Complex.I

private theorem bwSpectralShift_re {n : ℕ} (ρ : ℝ) (ξ : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (bwSpectralShift ρ ξ i).re = ρ := by simp [bwSpectralShift,Complex.mul_re,Complex.I_re]

theorem measurable_bwTrapezoidRightProfile {n : ℕ} (θ ρ u : ℝ) :
    Measurable (bwTrapezoidRightProfile (n := n) θ ρ u) := by
  have mR : Measurable (whittakerRightTrapezoidProfile n ((2*θ:ℝ):ℂ) (2*u)) := by
    have mC : Continuous (whittakerLogCharacter (n := n+1) ((2*θ:ℝ):ℂ)) := by
      unfold whittakerLogCharacter
      fun_prop
    rw [funext (whittakerRightTrapezoidProfile_eq_character n ((2*θ:ℝ):ℂ) (2*u))]
    exact mC.measurable.mul (measurable_whittakerNormalizedRightBoundary n _ _)
  have mS : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ ∑ i, d i) :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have mK : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ Complex.exp (((ρ+2*θ)*(∑ i, d i):ℝ):ℂ)) :=
    Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp (mS.const_mul _))
  exact mK.mul (mR.comp measurable_neg)

theorem grskWhittakerTransform_bwTrapezoidRightProfile {n : ℕ} (θ ρ u : ℝ) (ξ : Fin (n+1) → ℝ) :
    grskWhittakerTransform (bwTrapezoidRightProfile θ ρ u) ξ =
      whittakerRightTrapezoidTransform (bwSpectralShift ρ ξ) (θ:ℂ) (2*u) := by
  let E := MeasurableEquiv.neg (GRSKAnchorDiag (n+1))
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg volume
  unfold grskWhittakerTransform whittakerRightTrapezoidTransform
  rw [← hE.integral_comp' (fun d : GRSKAnchorDiag (n+1) ↦
    bwTrapezoidRightProfile θ ρ u d * conj (grskComplexWhittakerIntegral (fun i ↦ (ξ i:ℂ)*Complex.I) d))]
  refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
  change bwTrapezoidRightProfile θ ρ u (fun i ↦ -d i) *
    conj (grskComplexWhittakerIntegral (fun i ↦ (ξ i:ℂ)*Complex.I) (fun i ↦ -d i)) = _
  rw [bwTrapezoidRightProfile,conj_grskComplexWhittakerIntegral]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_neg,Finset.sum_neg_distrib]
  rw [mul_right_comm]
  have h := grskComplexWhittakerIntegral_shift (fun i ↦ -((ξ i:ℂ)*Complex.I))
    (-((ρ+2*θ:ℝ):ℂ)) (fun i ↦ -d i)
  have hA : (fun i ↦ -((ξ i:ℂ)*Complex.I) + (-((ρ+2*θ:ℝ):ℂ))) =
      fun i ↦ -bwSpectralShift ρ ξ i-2*(θ:ℂ) := by
    funext i
    unfold bwSpectralShift
    push_cast
    ring
  rw [← hA,h]
  have he : ((-((ρ+2*θ)*(∑ i, d i)):ℝ):ℂ) =
      -(-((ρ+2*θ:ℝ):ℂ)) * ∑ i, ((-d i:ℝ):ℂ) := by
    push_cast [Complex.ofReal_sum]
    rw [Finset.sum_neg_distrib]
    ring
  rw [he]
  push_cast
  rfl

/-- The absolute right profile is dominated by a constant times the
South Whittaker profile at the same positive spectral shift. -/
theorem exists_norm_bwTrapezoidRightProfile_le {n : ℕ} {θ ρ u : ℝ} (hθ : 0 < θ) (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : GRSKAnchorDiag (n+1),
      ‖bwTrapezoidRightProfile θ ρ u d‖ ≤
        C * ‖bwRectangleRightProfile ρ (2*u) d‖ := by
  obtain ⟨C,hC,hB⟩ := exists_norm_whittakerNormalizedRightBoundary_le n
    (by positivity : 0 < 2*θ) (by positivity : 0 ≤ 2*u)
  refine ⟨C,hC,fun d ↦ ?_⟩
  rw [bwTrapezoidRightProfile,whittakerRightTrapezoidProfile_eq_character,norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
  have hW : grskComplexWhittakerIntegral (fun _ ↦ -(ρ:ℂ)) d =
      Complex.exp ((ρ:ℂ) * ∑ i, (d i:ℂ)) * grskComplexWhittakerIntegral (fun _ ↦ 0) d := by
    simpa only [zero_add,neg_neg] using grskComplexWhittakerIntegral_shift
      (fun _ ↦ (0:ℂ)) (-(ρ:ℂ)) d
  rw [bwRectangleRightProfile,grskWhittakerSouthProfile,hW]
  simp only [whittakerLogCharacter,whittakerTerminalLaplace,whittakerLogCoordinates,
      neg_neg,sum_neg_distrib,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Complex.norm_real,
      Real.norm_of_nonneg (exp_nonneg _),norm_mul,Complex.re_sum]
  have hExp : exp ((ρ+2*θ)*∑ i, d i) * exp ((2*θ)*-(∑ i,d i)) =
      exp (ρ*∑ i,d i) := by rw [← exp_add]; congr 1; ring
  have hTerminal : -(2*u)/exp (-d (Fin.last n)) = -(2*u)*exp (d (Fin.last n)) := by
    rw [exp_neg,div_inv_eq_mul]
  rw [hTerminal]
  calc
    _ = (exp ((ρ+2*θ)*∑ i, d i) * exp ((2*θ)*-(∑ i,d i))) *
        (C*exp (-(2*u)*exp (d (Fin.last n))) * ‖grskComplexWhittakerIntegral (fun _ ↦ 0) d‖) := by ring
    _ = _ := by rw [hExp]; ring

theorem memLp_bwTrapezoidRightProfile {n : ℕ} {θ ρ u : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hu : 0 < u) :
    MemLp (bwTrapezoidRightProfile (n := n) θ ρ u) 2 volume := by
  obtain ⟨C,hC,hB⟩ := exists_norm_bwTrapezoidRightProfile_le (n := n) (ρ := ρ) hθ hu.le
  have hR : MemLp (bwRectangleRightProfile (n := n) ρ (2*u)) 2 volume :=
    memLp_grskWhittakerSouthProfile _ (fun _ ↦ by simpa using neg_lt_zero.mpr hρ) (by positivity)
  exact (hR.norm.const_mul C).mono' (measurable_bwTrapezoidRightProfile θ ρ u).aestronglyMeasurable
    (ae_of_all _ hB)

theorem integrable_bwTrapezoidRightProfile_imaginary {n : ℕ} {θ ρ u : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hu : 0 < u) (ξ : Fin (n+1) → ℝ) :
    Integrable (fun d ↦ bwTrapezoidRightProfile θ ρ u d *
      conj (grskComplexWhittakerIntegral (fun i ↦ (ξ i:ℂ)*Complex.I) d)) := by
  obtain ⟨C,hC,hB⟩ := exists_norm_bwTrapezoidRightProfile_le (n := n) (ρ := ρ) hθ hu.le
  have hR := integrable_grskWhittakerSouthProfile_imaginary (fun _ ↦ -(ρ:ℂ))
    (fun _ ↦ by simpa using neg_lt_zero.mpr hρ) ξ (show 0 < 2*u by positivity)
  have mR := measurable_bwTrapezoidRightProfile (n := n) θ ρ u
  have mW := measurable_grskComplexWhittakerIntegral (fun i ↦ (ξ i:ℂ)*Complex.I)
  refine (hR.norm.const_mul C).mono' (mR.mul (Complex.continuous_conj.measurable.comp mW)).aestronglyMeasurable
    (ae_of_all _ fun d ↦ ?_)
  rw [norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB d) (norm_nonneg _)


/-- Powers of two from the diagonal input rescaling and its alternating
terminal product. -/
@[expose] def bwTrapezoidNormalization (θ α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((α*(2*(((n+1)/2:ℕ):ℝ)*log 2) - ((n+1:ℕ):ℝ)*(θ+α)*log 2:ℝ):ℂ)

private theorem prod_grskLowerIndex_diag_off {n : ℕ} (dg : Fin n → ℂ) (f : Fin n → Fin n → ℂ)
    (hf : ∀ i j, f i j = f j i) :
    (∏ p : GRSKLowerIndex n, if p.val.1 = p.val.2 then dg p.val.1 else f p.val.1 p.val.2) =
      (∏ i, dg i) * ∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p.1 p.2 := by
  classical
  let U := {p : Fin n × Fin n // p.1 < p.2}
  let e : GRSKLowerIndex n ≃ Fin n ⊕ U :=
    { toFun := fun p ↦ if h : p.val.1 = p.val.2 then Sum.inl p.val.1 else
        Sum.inr ⟨p.val.swap,lt_of_le_of_ne p.property (Ne.symm h)⟩
      invFun := fun
        | Sum.inl i => ⟨(i,i),le_rfl⟩
        | Sum.inr p => ⟨p.val.swap,p.property.le⟩
      left_inv := by
        intro ⟨⟨i,j⟩,hij⟩
        by_cases h : i = j
        · subst j; simp
        · simp [h]
      right_inv := by
        rintro (i|⟨⟨i,j⟩,hij⟩)
        · simp
        · simp [hij.ne'] }
  have hP := Fintype.prod_equiv e
    (fun p ↦ if p.val.1 = p.val.2 then dg p.val.1 else f p.val.1 p.val.2)
    (Sum.elim dg (fun p : U ↦ f p.val.1 p.val.2)) (by
      intro p
      by_cases hp : p.val.1 = p.val.2
      · simp [e,hp]
      · simp [e,hp,hf p.val.1 p.val.2])
  rw [hP,Fintype.prod_sum_type]
  congr 1
  simp only [Sum.elim_inr,U]
  simpa only [Finset.subtype_univ] using Finset.prod_subtype_eq_prod_filter (s := univ) (p := fun p : Fin n × Fin n ↦ p.1 < p.2)
    (fun p ↦ f p.1 p.2)

private theorem bwTrapezoidLeftTransform_formula {n : ℕ} {θ α ρ : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (hρ : 0 < ρ) (ξ : Fin (n+1) → ℝ) :
    let z (i : Fin (n+1)) := (ρ:ℂ)-(ξ i:ℂ)*Complex.I
    let A := ∏ i, Complex.Gamma (z i+((θ+α:ℝ):ℂ))
    let D := ∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2),
      Complex.Gamma (z p.1+z p.2+2*(θ:ℂ))
    bwTrapezoidNormalization θ α n *
      grskWhittakerTransform (bwTrapezoidLeftProfile θ α ρ) ξ =
        Complex.exp ((∑ i, z i)*(log 2:ℂ)) * A * D := by
  intro z A D
  have hC : 0 < ρ+θ := by linarith
  have hB : 0 < ρ+θ+α := by linarith
  rw [bwTrapezoidLeftProfile,(grskWhittakerTransform_trapezoidLeftProfile hC hB ξ).2]
  let η (i : Fin (n+1)) := ((ρ+θ:ℝ):ℂ)-(ξ i:ℂ)*Complex.I
  let K := 2*(((n+1)/2:ℕ):ℝ)*log 2
  let dg (i : Fin (n+1)) := Complex.exp ((η i+(α:ℂ))*(log 2:ℂ)) * Complex.Gamma (η i+(α:ℂ))
  let f (i j : Fin (n+1)) := Complex.Gamma (η i+η j)
  have hShape (p : GRSKLowerIndex (n+1)) :
      Complex.exp (-(grskComplexHalfSquareShape η (α:ℂ) p)*(log (grskSymmetricScale p):ℂ)) *
        Complex.Gamma (grskComplexHalfSquareShape η (α:ℂ) p) =
      if p.val.1 = p.val.2 then dg p.val.1 else f p.val.1 p.val.2 := by
    by_cases hp : p.val.1 = p.val.2
    · simp only [grskComplexHalfSquareShape,grskSymmetricScale,dg,hp,ite_true]
      rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,log_inv,Complex.ofReal_neg,neg_mul_neg]
    · simp [grskComplexHalfSquareShape,grskSymmetricScale,f,hp]
  change bwTrapezoidNormalization θ α n *
      (Complex.exp (-(α:ℂ)*(K:ℂ)) * ∏ p : GRSKLowerIndex (n+1),
        Complex.exp (-(grskComplexHalfSquareShape η (α:ℂ) p)*(log (grskSymmetricScale p):ℂ)) *
          Complex.Gamma (grskComplexHalfSquareShape η (α:ℂ) p)) = _
  simp_rw [hShape]
  rw [prod_grskLowerIndex_diag_off dg f (fun i j ↦ by simp [f,add_comm])]
  have hD : (∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2), f p.1 p.2) = D := by
    apply prod_congr rfl
    intro p _
    unfold f
    congr 1
    unfold η z
    push_cast
    ring
  have hη (i : Fin (n+1)) : η i+(α:ℂ) = z i+((θ+α:ℝ):ℂ) := by
    unfold η z
    push_cast
    ring
  unfold dg
  simp_rw [hη]
  rw [prod_mul_distrib,← Complex.exp_sum,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,hD]
  let s := ∑ i, z i
  let j : ℂ := ((n+1:ℕ):ℂ)*((θ+α:ℝ):ℂ)
  let L : ℂ := (log 2:ℂ)
  change bwTrapezoidNormalization θ α n *
    (Complex.exp (-(α:ℂ)*(K:ℂ)) * ((Complex.exp ((s+j)*L)*A) * D)) =
      Complex.exp (s*L)*A*D
  have he : bwTrapezoidNormalization θ α n * Complex.exp (-(α:ℂ)*(K:ℂ)) *
      Complex.exp ((s+j)*L) = Complex.exp (s*L) := by
    unfold bwTrapezoidNormalization
    rw [show 2*(((n+1)/2:ℕ):ℝ)*log 2 = K from rfl,← Complex.exp_add,← Complex.exp_add]
    congr 1
    unfold j L
    push_cast
    ring
  calc
    _ = (bwTrapezoidNormalization θ α n * Complex.exp (-(α:ℂ)*(K:ℂ)) *
      Complex.exp ((s+j)*L))*A*D := by ring
    _ = _ := by rw [he]

private theorem bwRectangleLeftTransform_formula {n : ℕ} {θ α ρ : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (hρ : 0 < ρ) (ξ : Fin (n+1) → ℝ) :
    let z (i : Fin (n+1)) := (ρ:ℂ)-(ξ i:ℂ)*Complex.I
    grskWhittakerTransform (grskWhittakerNorthProfile (bwRectangleNorthShape θ α ρ) 1) ξ =
      (∏ i, Complex.Gamma (z i+((θ+α:ℝ):ℂ))) *
        ∏ i, Complex.Gamma (z i+2*(θ:ℂ))^n := by
  intro z
  have hPos (i : Fin (n+1)) : 0 < (bwRectangleNorthShape θ α ρ i).re := by
    unfold bwRectangleNorthShape
    split_ifs <;> simp only [Complex.ofReal_re] <;> linarith
  rw [grskWhittakerTransform_northProfile _ hPos ξ one_pos]
  simp only [log_one,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul,
    Fintype.prod_prod_type_right]
  have he (i : Fin (n+1)) : (∏ j : Fin (n+1), Complex.Gamma
      (bwRectangleNorthShape θ α ρ j-(ξ i:ℂ)*Complex.I)) =
      Complex.Gamma (z i+((θ+α:ℝ):ℂ)) * Complex.Gamma (z i+2*(θ:ℂ))^n := by
    rw [Fin.prod_univ_succ]
    simp only [bwRectangleNorthShape,Fin.succ_ne_zero,ite_false,ite_true,prod_const,
      card_univ,Fintype.card_fin]
    have h (c : ℝ) : ((ρ+c:ℝ):ℂ)-(ξ i:ℂ)*Complex.I = z i+(c:ℂ) := by
      unfold z
      push_cast
      ring
    have h₁ : ((ρ+θ+α:ℝ):ℂ)-(ξ i:ℂ)*Complex.I = z i+((θ+α:ℝ):ℂ) := by
      rw [add_assoc,h]
    have h₂ : ((ρ+2*θ:ℝ):ℂ)-(ξ i:ℂ)*Complex.I = z i+2*(θ:ℂ) := by rw [h]; push_cast; rfl
    rw [h₁,h₂]
  simp_rw [he,prod_mul_distrib]

private theorem bwRectangleRightTransform_formula {n : ℕ} {ρ u : ℝ}
    (hρ : 0 < ρ) (hu : 0 < u) (ξ : Fin (n+1) → ℝ) :
    grskWhittakerTransform (bwRectangleRightProfile ρ u) ξ =
      Complex.exp (-(∑ i, bwSpectralShift ρ ξ i)*(log u:ℂ)) *
        ∏ i, Complex.Gamma (bwSpectralShift ρ ξ i)^(n+1) := by
  have hNeg (i : Fin (n+1)) : (-(ρ:ℂ)).re < 0 := by simpa using neg_lt_zero.mpr hρ
  rw [bwRectangleRightProfile,grskWhittakerTransform_southProfile _ hNeg ξ hu]
  simp only [neg_neg,Fintype.prod_prod_type_right,prod_const,card_univ,Fintype.card_fin]
  congr 2
  unfold bwSpectralShift
  rw [sum_add_distrib,sum_neg_distrib]
  ring

/-- The two spectral boundary products agree, with the powers of two from
the reflected trapezoid included explicitly. -/
theorem bw_spectral_profile_product_eq_of_rightTransform {n : ℕ}
    {θ α ρ u : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (hρ : 0 < ρ) (hu : 0 < u) (ξ : Fin (n+1) → ℝ)
    (hR : let ell := bwSpectralShift ρ ξ
      whittakerRightTrapezoidTransform ell (θ:ℂ) (2*u) =
        Complex.exp (-(∑ i, ell i)*(log (2*u):ℂ)) *
          (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*(θ:ℂ))^n) /
          (∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2),
            Complex.Gamma (ell p.1+ell p.2+2*(θ:ℂ)))) :
    bwTrapezoidNormalization θ α n *
      (grskWhittakerTransform (bwTrapezoidLeftProfile θ α ρ) ξ *
        conj (grskWhittakerTransform (bwTrapezoidRightProfile θ ρ u) ξ)) =
    grskWhittakerTransform (grskWhittakerNorthProfile (bwRectangleNorthShape θ α ρ) 1) ξ *
      conj (grskWhittakerTransform (bwRectangleRightProfile ρ u) ξ) := by
  let z (i : Fin (n+1)) := (ρ:ℂ)-(ξ i:ℂ)*Complex.I
  have hz (i : Fin (n+1)) : (z i).re = ρ := by simp [z,Complex.mul_re,Complex.I_re]
  have hx (i : Fin (n+1)) : conj (bwSpectralShift ρ ξ i) = z i := by
    unfold bwSpectralShift z
    simp [sub_eq_add_neg]
  dsimp only at hR
  rw [← mul_assoc,bwTrapezoidLeftTransform_formula hθ hα hρ,
    grskWhittakerTransform_bwTrapezoidRightProfile,
    hR,
    bwRectangleLeftTransform_formula hθ hα hρ,bwRectangleRightTransform_formula hρ hu]
  simp only [map_mul,map_div₀,← Complex.exp_conj,map_neg,map_sum,map_prod,map_pow,← Complex.Gamma_conj,
    map_add,Complex.conj_ofReal,map_ofNat,hx]
  let D := ∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2),
    Complex.Gamma (z p.1+z p.2+2*(θ:ℂ))
  have hD : D ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p _
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.add_re,Complex.add_re,hz,hz,show 2*(θ:ℂ) = ((2*θ:ℝ):ℂ) by push_cast; ring,
      Complex.ofReal_re]
    positivity
  rw [prod_mul_distrib,log_mul (by norm_num : (2:ℝ) ≠ 0) hu.ne',Complex.ofReal_add]
  have hr : ((∑ i, z i)*(log 2:ℂ)) + (-(∑ i, z i)*((log 2:ℂ)+(log u:ℂ))) =
      -(∑ i, z i)*(log u:ℂ) := by ring
  have hExp : Complex.exp ((∑ i, z i)*(log 2:ℂ)) *
      Complex.exp (-(∑ i, z i)*((log 2:ℂ)+(log u:ℂ))) =
        Complex.exp (-(∑ i, z i)*(log u:ℂ)) := by rw [← Complex.exp_add,hr]
  have he : (Complex.exp ((∑ i, z i)*(log 2:ℂ)) *
      (∏ i, Complex.Gamma (z i+((θ+α:ℝ):ℂ))) * D) *
      (Complex.exp (-(∑ i, z i)*((log 2:ℂ)+(log u:ℂ))) *
        ((∏ i, Complex.Gamma (z i)^(n+1))*(∏ i, Complex.Gamma (z i+2*(θ:ℂ))^n)) / D) =
      ((∏ i, Complex.Gamma (z i+((θ+α:ℝ):ℂ))) * (∏ i, Complex.Gamma (z i+2*(θ:ℂ))^n)) *
        (Complex.exp (-(∑ i, z i)*(log u:ℂ)) * (∏ i, Complex.Gamma (z i)^(n+1))) := by
    rw [← hExp]
    field_simp [hD]
  simpa only [Complex.ofReal_add] using he


/-- Ishii–Stade supplies the right-transform evaluation required for the
finite spectral comparison. -/
theorem bw_spectral_profile_product_eq_of_ishiiStade {n : ℕ}
    (hIS : WhittakerOddBoundaryIshiiStade) {θ α ρ u : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (hρ : 0 < ρ) (hu : 0 < u) (ξ : Fin (n+1) → ℝ) :
    bwTrapezoidNormalization θ α n *
      (grskWhittakerTransform (bwTrapezoidLeftProfile θ α ρ) ξ *
        conj (grskWhittakerTransform (bwTrapezoidRightProfile θ ρ u) ξ)) =
    grskWhittakerTransform (grskWhittakerNorthProfile (bwRectangleNorthShape θ α ρ) 1) ξ *
      conj (grskWhittakerTransform (bwRectangleRightProfile ρ u) ξ) :=
  bw_spectral_profile_product_eq_of_rightTransform hθ hα hρ hu ξ
    (whittakerRightTrapezoidTransform_eq_gamma_of_ishiiStade hIS _
      (fun i ↦ by rw [bwSpectralShift_re]; exact hρ) hθ (by positivity))

/-- Plancherel identifies physical pairings from the exact spectral
boundary products, including a common multiplier from strip links or
a smoothing kernel. -/
theorem bw_whittaker_pairings_eq_of_spectralRepresentations {n : ℕ}
    (hIS : WhittakerOddBoundaryIshiiStade) {θ α ρ u : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (hρ : 0 < ρ) (hu : 0 < u)
    (M : (Fin (n+1) → ℝ) → ℂ)
    {F G P Q : GRSKAnchorDiag (n+1) → ℂ}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hP : MemLp P 2 volume) (hQ : MemLp Q 2 volume)
    (hFG : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      Integrable (fun d ↦ F d * conj (grskImaginaryWhittaker ξ d)) ∧
        Integrable (fun d ↦ G d * conj (grskImaginaryWhittaker ξ d)))
    (hPQ : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      Integrable (fun d ↦ P d * conj (grskImaginaryWhittaker ξ d)) ∧
        Integrable (fun d ↦ Q d * conj (grskImaginaryWhittaker ξ d)))
    (hT : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      grskWhittakerTransform F ξ * conj (grskWhittakerTransform G ξ) =
        M ξ * (grskWhittakerTransform (bwTrapezoidLeftProfile θ α ρ) ξ *
          conj (grskWhittakerTransform (bwTrapezoidRightProfile θ ρ u) ξ)))
    (hR : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      grskWhittakerTransform P ξ * conj (grskWhittakerTransform Q ξ) =
        M ξ * (grskWhittakerTransform (grskWhittakerNorthProfile (bwRectangleNorthShape θ α ρ) 1) ξ *
          conj (grskWhittakerTransform (bwRectangleRightProfile ρ u) ξ))) :
    bwTrapezoidNormalization θ α n * (∫ d, F d * conj (G d)) =
      ∫ d, P d * conj (Q d) := by
  rw [grskWhittakerPlancherel n F G hF hG hFG,grskWhittakerPlancherel n P Q hP hQ hPQ,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hT,hR] with ξ ht hr
  rw [ht,hr,mul_left_comm,bw_spectral_profile_product_eq_of_ishiiStade hIS hθ hα hρ hu]

end HalfSpaceKPZ.Polymer
