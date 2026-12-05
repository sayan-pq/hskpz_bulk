module

public import HalfSpaceKPZ.Polymer.WhittakerHalfSquare
public import HalfSpaceKPZ.Polymer.WhittakerSpectralTransform
import Mathlib.MeasureTheory.Integral.Pi

/-! # The complex Littlewood transform of a half-square Whittaker profile -/

noncomputable section

public section

open MeasureTheory
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

/-- The unnormalized log-inverse-gamma weight with positive reciprocal scale `c`. -/
@[expose] def complexScaledLogInverseGammaWeight (z : ℂ) (c x : ℝ) : ℂ :=
  Complex.exp (-((c*Real.exp (-x):ℝ):ℂ)-z*(x:ℂ))

private theorem complexScaledLogInverseGammaWeight_translate (z : ℂ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    complexScaledLogInverseGammaWeight z c (x+Real.log c) =
      Complex.exp (-z*(Real.log c:ℂ))*complexLogInverseGammaWeight z x := by
  have hExp : c*Real.exp (-(x+Real.log c)) = Real.exp (-x) := by
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log c),Real.exp_log hc]
    field_simp [hc.ne']
  rw [complexScaledLogInverseGammaWeight,hExp,complexLogInverseGammaWeight,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A positive scale changes only the Mellin normalization of the complex inverse-gamma integral. -/
theorem integral_complexScaledLogInverseGammaWeight {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, complexScaledLogInverseGammaWeight z c x) =
      Complex.exp (-z*(Real.log c:ℂ))*Complex.Gamma z := by
  let e := (Homeomorph.addRight (Real.log c)).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume _
  rw [← he.integral_comp' (complexScaledLogInverseGammaWeight z c)]
  change (∫ x : ℝ, complexScaledLogInverseGammaWeight z c (x+Real.log c)) = _
  simp_rw [complexScaledLogInverseGammaWeight_translate z hc]
  rw [integral_const_mul, integral_complexLogInverseGammaWeight hz]

theorem integrable_complexScaledLogInverseGammaWeight {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c) :
    Integrable (complexScaledLogInverseGammaWeight z c) := by
  let e := (Homeomorph.addRight (Real.log c)).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume _
  apply (he.integrable_comp_emb e.measurableEmbedding).mp
  change Integrable (fun x : ℝ => complexScaledLogInverseGammaWeight z c (x+Real.log c))
  simp_rw [complexScaledLogInverseGammaWeight_translate z hc]
  exact (integrable_complexLogInverseGammaWeight hz).const_mul _

/-- Shape assigned to an independent vertex of an inhomogeneous half-square. -/
@[expose] def grskComplexHalfSquareShape {n : ℕ} (η : Fin n → ℂ) (b : ℂ) (p : GRSKLowerIndex n) : ℂ :=
  if p.val.1 = p.val.2 then η p.val.1+b else η p.val.1+η p.val.2

private theorem sum_complex_symmetric_lower {n : ℕ} (f : Fin n × Fin n → ℂ) (hf : ∀ p, f p.swap = f p) :
    (∑ p : GRSKLowerIndex n, if p.val.1 = p.val.2 then f p.val else 2*f p.val) = ∑ p, f p := by
  apply Complex.ext
  · simp only [Complex.re_sum]
    have hr (p : GRSKLowerIndex n) : (if p.val.1 = p.val.2 then f p.val else 2*f p.val).re =
        if p.val.1 = p.val.2 then (f p.val).re else 2*(f p.val).re := by split_ifs <;> simp
    simp_rw [hr]
    exact sum_symmetric_lower (fun p => (f p).re) (fun p => congrArg Complex.re (hf p))
  · simp only [Complex.im_sum]
    have hi (p : GRSKLowerIndex n) : (if p.val.1 = p.val.2 then f p.val else 2*f p.val).im =
        if p.val.1 = p.val.2 then (f p.val).im else 2*(f p.val).im := by split_ifs <;> simp
    simp_rw [hi]
    exact sum_symmetric_lower (fun p => (f p).im) (fun p => congrArg Complex.im (hf p))

private theorem sum_complex_lower_diagonal {n : ℕ} (f : Fin n × Fin n → ℂ) :
    (∑ p : GRSKLowerIndex n, if p.val.1 = p.val.2 then f p.val else 0) = ∑ i, f (i,i) := by
  apply Complex.ext
  · simp only [Complex.re_sum]
    have hr (p : GRSKLowerIndex n) : (if p.val.1 = p.val.2 then f p.val else 0).re =
        if p.val.1 = p.val.2 then (f p.val).re else 0 := by split_ifs <;> simp
    simp_rw [hr]
    exact sum_lower_diagonal (fun p => (f p).re)
  · simp only [Complex.im_sum]
    have hi (p : GRSKLowerIndex n) : (if p.val.1 = p.val.2 then f p.val else 0).im =
        if p.val.1 = p.val.2 then (f p.val).im else 0 := by split_ifs <;> simp
    simp_rw [hi]
    exact sum_lower_diagonal (fun p => (f p).im)

private theorem sum_grskComplexHalfSquareShape_mul {n : ℕ} (η : Fin n → ℂ) (b : ℂ)
    (f : Fin n × Fin n → ℂ) (hf : ∀ p, f p.swap = f p) :
    (∑ p : GRSKLowerIndex n, grskComplexHalfSquareShape η b p * f p.val) =
      (∑ p : Fin n × Fin n, η p.2*f p) + b*∑ i, f (i,i) := by
  let g (p : Fin n × Fin n) := (η p.1+η p.2)/2*f p
  have hg (p : Fin n × Fin n) : g p.swap = g p := by
    unfold g
    rw [hf]
    simp only [Prod.fst_swap,Prod.snd_swap]
    ring
  have hp (p : GRSKLowerIndex n) : grskComplexHalfSquareShape η b p * f p.val =
      (if p.val.1 = p.val.2 then g p.val else 2*g p.val)+b*(if p.val.1 = p.val.2 then f p.val else 0) := by
    unfold grskComplexHalfSquareShape g
    split_ifs with h
    · rw [h]; ring
    · ring
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_complex_symmetric_lower g hg,
    sum_complex_lower_diagonal]
  congr 1
  have hSwap : (∑ p : Fin n × Fin n, η p.1*f p) = ∑ p : Fin n × Fin n, η p.2*f p := by
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro p
    change η p.1*f p = η p.1*f p.swap
    rw [hf]
  have hSplit (p : Fin n × Fin n) : g p = (η p.1*f p+η p.2*f p)/2 := by unfold g; ring
  simp_rw [hSplit]
  rw [← Finset.sum_div,Finset.sum_add_distrib,hSwap]
  ring

/-- The complex half-square weight in independent gRSK coordinates. -/
@[expose] def grskComplexHalfSquareOutputWeight {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ)
    (X : GRSKRectangle (n+1) (n+1)) : ℂ :=
  Complex.exp (((-1/(2*(X (0,0)).val):ℝ):ℂ) + grskComplexSpectralPatternExponent η X -
    b * (((grskAlternatingLog X (Fin.last n) - 2*(((n+1)/2:ℕ):ℝ)*Real.log 2):ℝ):ℂ))

private theorem grskComplexHalfSquareOutputWeight_pullback {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ)
    (w : {w : GRSKRectangle (n+1) (n+1) // grskTranspose w = w}) :
    grskComplexHalfSquareOutputWeight η b (geometricRSKSymmetric (n+1) w).val =
      ∏ p : GRSKLowerIndex (n+1), complexScaledLogInverseGammaWeight (grskComplexHalfSquareShape η b p)
        (grskSymmetricScale p) (logArray (grskRestrictLower w.val) p) := by
  let X := (geometricRSKSymmetric (n+1) w).val
  let L (p : Fin (n+1) × Fin (n+1)) : ℂ := (Real.log (w.val p).val:ℂ)
  let V (p : Fin (n+1) × Fin (n+1)) : ℝ := (w.val p).val⁻¹
  have hco p : w.val p.swap = w.val p := congrFun w.property p
  have hL p : L p.swap = L p := congrArg (fun a : PositiveWeight => (Real.log a.val:ℂ)) (hco p)
  have hV p : V p.swap = V p := congrArg (fun a : PositiveWeight => a.val⁻¹) (hco p)
  have hlog (p : GRSKLowerIndex (n+1)) : (logArray (grskRestrictLower w.val) p:ℂ) = L p.val := rfl
  have hinv (p : GRSKLowerIndex (n+1)) : Real.exp (-logArray (grskRestrictLower w.val) p) = V p.val := by
    simp only [V,logArray,grskRestrictLower,Real.exp_neg,Real.exp_log (w.val _).property]
  have hType : (∑ j, η j * (Real.log (grskColumnType X j):ℂ)) =
      ∑ p : Fin (n+1) × Fin (n+1), η p.2*L p := by
    have ht (j : Fin (n+1)) : grskColumnType X j = ∏ i, (w.val (i,j)).val :=
      geometricRSKRectangle_col_type w.val j
    simp_rw [ht, Real.log_prod (fun i _ => (w.val _).property.ne'),Complex.ofReal_sum,Finset.mul_sum]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  have hDiag := geometricRSKSymmetric_alternating_log w
  have hDiag' : ((grskAlternatingLog X (Fin.last n) - 2*(((n+1)/2:ℕ):ℝ)*Real.log 2:ℝ):ℂ) =
      ∑ i, L (i,i) := by
    rw [hDiag,add_sub_cancel_right,Complex.ofReal_sum]
  have hE := grskReciprocalEnergy_split X
  rw [(geometricRSKSymmetric (n+1) w).property] at hE
  have hInput : grskReciprocalEnergy X = ∑ p, V p := by
    change grskReciprocalEnergy (geometricRSKRectangle (n+1) (n+1) w.val) = _
    rw [grskReciprocalEnergy_geometricRSKRectangle]
    simp only [V,one_div]
  have hEr : -(∑ p, V p)/2 = -1/(2*(X (0,0)).val) - grskLowerEnergy X := by
    rw [← hInput,hE]
    change -(1/(X (0,0)).val+grskLowerEnergy X+grskLowerEnergy X)/2 = _
    field_simp [(X (0,0)).property.ne']; ring
  have hE' := congrArg Complex.ofReal hEr
  simp only [neg_div,Complex.ofReal_sub,Complex.ofReal_neg] at hE'
  simp only [grskComplexHalfSquareOutputWeight,grskComplexSpectralPatternExponent,
    complexScaledLogInverseGammaWeight,← Complex.exp_sum]
  congr 1
  simp_rw [hlog,hinv,Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Complex.ofReal_sum]
  rw [sum_grskSymmetricScale_mul V hV, sum_grskComplexHalfSquareShape_mul η b L hL, hType, hDiag']
  simp only [neg_div, Complex.ofReal_neg]
  linear_combination -hE'

private theorem grskComplexHalfSquareLogOutputWeight_pullback {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ)
    (x : GRSKLowerIndex (n+1) → ℝ) :
    grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray (grskSymmetricLogged (n+1) x))) =
      ∏ p : GRSKLowerIndex (n+1), complexScaledLogInverseGammaWeight
        (grskComplexHalfSquareShape η b p) (grskSymmetricScale p) (x p) := by
  let w : {w : GRSKRectangle (n+1) (n+1) // grskTranspose w = w} :=
    ⟨grskReflectLower (expArray x),grskTranspose_reflectLower _⟩
  let X := geometricRSKSymmetric (n+1) w
  change grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray (logArray (grskRestrictLower X.val)))) = _
  rw [expArray_logArray,grskReflectLower_restrict_of_symmetric X.property,
    grskComplexHalfSquareOutputWeight_pullback η b w]
  change (∏ p : GRSKLowerIndex (n+1), complexScaledLogInverseGammaWeight
    (grskComplexHalfSquareShape η b p) (grskSymmetricScale p)
    (logArray (grskRestrictLower (grskReflectLower (expArray x))) p)) = _
  rw [grskRestrictLower_reflect]
  simp only [logArray,expArray,Real.log_exp]

private theorem measurable_grskComplexHalfSquareOutputWeight_expArray {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ => grskComplexHalfSquareOutputWeight η b (expArray x)) := by
  have m : Measurable (fun x : ℝ => (x:ℂ)) := Complex.continuous_ofReal.measurable
  have hBase : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ => -1 / (2*Real.exp (x (0,0)))) := by
    fun_prop
  have hA := (measurable_grskAlternatingLog_expArray (n+1) (Fin.last n)).sub_const
    (2*(((n+1)/2:ℕ):ℝ)*Real.log 2)
  unfold grskComplexHalfSquareOutputWeight
  exact Complex.continuous_exp.measurable.comp (((m.comp hBase).add
    (measurable_grskComplexSpectralPatternExponent_expArray η)).sub ((m.comp hA).const_mul b))

private theorem measurable_grskComplexHalfSquareOutputWeight_lower {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ) :
    Measurable (fun x : GRSKLowerIndex (n+1) → ℝ =>
      grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray x))) := by
  let R (x : GRSKLowerIndex (n+1) → ℝ) (p : Fin (n+1) × Fin (n+1)) := x (grskLowerRepresentative p)
  have hR : Measurable R := Measurable.of_eval fun p => measurable_pi_apply (grskLowerRepresentative p)
  exact (measurable_grskComplexHalfSquareOutputWeight_expArray η b).comp hR

/-- Absolute integrability of the complex half-square output weight in its independent log coordinates. -/
theorem integrable_grskComplexHalfSquareOutputWeight {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ)
    (h : ∀ p, 0 < (grskComplexHalfSquareShape η b p).re) :
    Integrable (fun x : GRSKLowerIndex (n+1) → ℝ =>
      grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray x))) := by
  let g := grskSymmetricLogged (n+1)
  let f (x : GRSKLowerIndex (n+1) → ℝ) := grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray x))
  have hg : MeasurePreserving g volume volume := measurePreserving_log_geometricRSKSymmetric (n+1)
  change Integrable f volume
  rw [← hg.map_eq,integrable_map_measure (measurable_grskComplexHalfSquareOutputWeight_lower η b).aestronglyMeasurable
    hg.measurable.aemeasurable]
  change Integrable (fun x : GRSKLowerIndex (n+1) → ℝ =>
    grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray (grskSymmetricLogged (n+1) x))))
  simp_rw [grskComplexHalfSquareLogOutputWeight_pullback η b]
  exact Integrable.fintype_prod (fun p => integrable_complexScaledLogInverseGammaWeight (h p) (grskSymmetricScale_pos p))

/-- The complex half-square partition integral factors into its scalar Gamma integrals. -/
theorem integral_grskComplexHalfSquareOutputWeight {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ)
    (h : ∀ p, 0 < (grskComplexHalfSquareShape η b p).re) :
    (∫ x : GRSKLowerIndex (n+1) → ℝ, grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray x))) =
      ∏ p : GRSKLowerIndex (n+1),
        Complex.exp (-(grskComplexHalfSquareShape η b p)*(Real.log (grskSymmetricScale p):ℂ)) *
          Complex.Gamma (grskComplexHalfSquareShape η b p) := by
  let g := grskSymmetricLogged (n+1)
  let f (x : GRSKLowerIndex (n+1) → ℝ) := grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray x))
  have hg : MeasurePreserving g volume volume := measurePreserving_log_geometricRSKSymmetric (n+1)
  change (∫ x, f x) = _
  rw [← hg.map_eq, integral_map hg.measurable.aemeasurable
    (measurable_grskComplexHalfSquareOutputWeight_lower η b).aestronglyMeasurable]
  change (∫ x : GRSKLowerIndex (n+1) → ℝ,
    grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray (grskSymmetricLogged (n+1) x)))) = _
  simp_rw [grskComplexHalfSquareLogOutputWeight_pullback η b]
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun p _ => integral_complexScaledLogInverseGammaWeight (h p) (grskSymmetricScale_pos p)

/-- The alternating weight on the log diagonal, with the symmetric gRSK correction. -/
@[expose] def grskComplexHalfSquareDiagonalFactor {n : ℕ} (b : ℂ) (d : GRSKAnchorDiag (n+1)) : ℂ :=
  Complex.exp (((-1/(2*Real.exp (d 0)):ℝ):ℂ) -
    b*((grskAlternatingLog (grskAnchorDiagArray d) (Fin.last n)-2*(((n+1)/2:ℕ):ℝ)*Real.log 2:ℝ):ℂ))

private theorem grskComplexHalfSquare_coordinates {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ)
    (x : GRSKLowerIndex (n+1) → ℝ) :
    let z := grskSymmetricAnchorCoordinates (n+1) x
    grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray x)) =
      grskComplexHalfSquareDiagonalFactor b z.1 * grskComplexSpectralAnchorWeight η z := by
  intro z
  let X := grskExpandAnchorPattern z
  have hX : X = grskReflectLower (expArray x) := grskExpandAnchorPattern_of_symmetric x
  have hA : grskAlternatingLog X (Fin.last n) = grskAlternatingLog (grskAnchorDiagArray z.1) (Fin.last n) := by
    apply grskAlternatingLog_congr
    intro i
    apply Subtype.ext
    exact grskExpandAnchorPattern_diag z i
  have h0 : (X (0,0)).val = Real.exp (z.1 0) := grskExpandAnchorPattern_diag z 0
  rw [← hX]
  unfold grskComplexHalfSquareOutputWeight grskComplexHalfSquareDiagonalFactor grskComplexSpectralAnchorWeight
  rw [← Complex.exp_add,hA,h0]
  congr 1
  change _ = _ + grskComplexSpectralPatternExponent η X
  ring

/-- Complex Littlewood for the checked Whittaker integral, with absolute integrability. -/
theorem grskComplexHalfSquareLittlewood {n : ℕ} (η : Fin (n+1) → ℂ) (b : ℂ)
    (h : ∀ p, 0 < (grskComplexHalfSquareShape η b p).re) :
    Integrable (fun d => grskComplexHalfSquareDiagonalFactor b d * grskComplexWhittakerIntegral η d) ∧
    (∫ d, grskComplexHalfSquareDiagonalFactor b d * grskComplexWhittakerIntegral η d) =
      ∏ p : GRSKLowerIndex (n+1),
        Complex.exp (-(grskComplexHalfSquareShape η b p)*(Real.log (grskSymmetricScale p):ℂ)) *
          Complex.Gamma (grskComplexHalfSquareShape η b p) := by
  let X := GRSKAnchorDiag (n+1)
  let Y := GRSKAnchorOff (n+1)
  let e := grskSymmetricAnchorCoordinates (n+1)
  let G (z : X × Y) := grskComplexHalfSquareDiagonalFactor b z.1 * grskComplexSpectralAnchorWeight η z
  let f (x : GRSKLowerIndex (n+1) → ℝ) := grskComplexHalfSquareOutputWeight η b (grskReflectLower (expArray x))
  have he : MeasurePreserving e volume (volume.prod volume) := measurePreserving_grskSymmetricAnchorCoordinates _
  have hGe : G ∘ e = f := funext fun x => (grskComplexHalfSquare_coordinates η b x).symm
  have hG : G = f ∘ e.symm := by
    funext z
    have hz := congrFun hGe (e.symm z)
    simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hz
  have hMeas : Measurable G := by rw [hG]; exact (measurable_grskComplexHalfSquareOutputWeight_lower η b).comp e.symm.measurable
  have hInt : Integrable G (volume.prod volume) := by
    rw [← he.map_eq,integrable_map_measure hMeas.aestronglyMeasurable he.measurable.aemeasurable,hGe]
    exact integrable_grskComplexHalfSquareOutputWeight η b h
  have hFiber (d : X) : (∫ q : Y, G (d,q)) =
      grskComplexHalfSquareDiagonalFactor b d*grskComplexWhittakerIntegral η d := by
    change (∫ q : Y, grskComplexHalfSquareDiagonalFactor b d*grskComplexSpectralAnchorWeight η (d,q)) = _
    exact integral_const_mul _ _
  refine ⟨?_,?_⟩
  · simpa only [hFiber] using hInt.integral_prod_left
  · calc
      _ = ∫ z, G z ∂volume.prod volume := by
        rw [integral_prod G hInt]
        change (∫ d : X, grskComplexHalfSquareDiagonalFactor b d*grskComplexWhittakerIntegral η d) = _
        simp_rw [hFiber]
      _ = ∫ x, f x := by
        rw [← he.integral_comp' G]
        change (∫ x, (G ∘ e) x) = _
        rw [hGe]
      _ = _ := integral_grskComplexHalfSquareOutputWeight η b h

/-- The left trapezoid profile on log coordinates after the common strip's spectral shift.
The parameter `c` is the strip shift minus the homogeneous half-shape. -/
@[expose] def grskWhittakerTrapezoidLeftProfile {n : ℕ} (c b : ℝ) (d : GRSKAnchorDiag (n+1)) : ℂ :=
  Complex.exp (((-1/(2*Real.exp (d 0)) - c*∑ i, d i -
    b*grskAlternatingLog (grskAnchorDiagArray d) (Fin.last n):ℝ):ℂ))

/-- The transform integrand of the left trapezoid profile is absolutely integrable,
and the transform is the complex diagonal and off-diagonal Gamma product. -/
theorem grskWhittakerTransform_trapezoidLeftProfile {n : ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 < c+b)
    (ξ : Fin (n+1) → ℝ) :
    let η (i : Fin (n+1)) := (c:ℂ)-(ξ i:ℂ)*Complex.I
    Integrable (fun d => grskWhittakerTrapezoidLeftProfile c b d *
      conj (grskComplexWhittakerIntegral (fun i => (ξ i:ℂ)*Complex.I) d)) ∧
    grskWhittakerTransform (grskWhittakerTrapezoidLeftProfile c b) ξ =
      Complex.exp (-(b:ℂ)*(2*(((n+1)/2:ℕ):ℝ)*Real.log 2:ℝ)) *
        ∏ p : GRSKLowerIndex (n+1),
          Complex.exp (-(grskComplexHalfSquareShape η b p)*(Real.log (grskSymmetricScale p):ℂ)) *
            Complex.Gamma (grskComplexHalfSquareShape η b p) := by
  intro η
  let K : ℝ := 2*(((n+1)/2:ℕ):ℝ)*Real.log 2
  have hp (p : GRSKLowerIndex (n+1)) : 0 < (grskComplexHalfSquareShape η b p).re := by
    unfold grskComplexHalfSquareShape η
    split_ifs <;> simp [Complex.mul_re] <;> linarith
  have hL := grskComplexHalfSquareLittlewood η (b:ℂ) hp
  have he (d : GRSKAnchorDiag (n+1)) : grskWhittakerTrapezoidLeftProfile c b d *
      conj (grskComplexWhittakerIntegral (fun i => (ξ i:ℂ)*Complex.I) d) =
      Complex.exp (-(b:ℂ)*(K:ℂ)) *
        (grskComplexHalfSquareDiagonalFactor (b:ℂ) d*grskComplexWhittakerIntegral η d) := by
    rw [conj_grskComplexWhittakerIntegral]
    have hconj : (fun i => conj ((ξ i:ℂ)*Complex.I)) = fun i => -((ξ i:ℂ)*Complex.I) := by
      funext i
      simp
    rw [hconj]
    have hshift := grskComplexWhittakerIntegral_shift (fun i => -((ξ i:ℂ)*Complex.I)) (c:ℂ) d
    have hη : (fun i => -((ξ i:ℂ)*Complex.I)+(c:ℂ)) = η := by
      funext i
      unfold η
      ring
    rw [hη] at hshift
    rw [hshift]
    unfold grskWhittakerTrapezoidLeftProfile grskComplexHalfSquareDiagonalFactor
    rw [← mul_assoc,← mul_assoc,← Complex.exp_add,← Complex.exp_add]
    congr 1
    unfold K
    push_cast [Complex.ofReal_sum]
    ring_nf
  constructor
  · simp_rw [he]
    exact hL.1.const_mul _
  · unfold grskWhittakerTransform
    simp_rw [he,integral_const_mul,hL.2]
    rfl

end HalfSpaceKPZ.Polymer
