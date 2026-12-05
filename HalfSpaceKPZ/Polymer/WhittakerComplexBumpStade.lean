module

public import HalfSpaceKPZ.Polymer.GeometricRSKColumnLogType
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The square gRSK Bump–Stade transform with complex parameters -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The unnormalized log-coordinate inverse-gamma integrand. -/
@[expose] noncomputable def complexLogInverseGammaWeight (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-((Real.exp (-x):ℝ):ℂ)-z*(x:ℂ))

private theorem exp_smul_gammaIntegrand_eq_logWeight (z : ℂ) (x : ℝ) :
    Real.exp x • ((↑(Real.exp (-Real.exp x)):ℂ)*((Real.exp x:ℝ):ℂ)^(z-1)) =
      complexLogInverseGammaWeight z (-x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp]
  simp only [complexLogInverseGammaWeight,neg_neg,Complex.real_smul,Complex.ofReal_exp,Complex.ofReal_neg]
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem integrable_complexLogInverseGammaWeight {z : ℂ} (hz : 0 < z.re) :
    Integrable (complexLogInverseGammaWeight z) := by
  let g (y : ℝ) := (↑(Real.exp (-y)):ℂ)*(y:ℂ)^(z-1)
  have hg : IntegrableOn g (Ioi (0:ℝ)) := Complex.GammaIntegral_convergent hz
  have h := (integrable_comp_exp g).mpr hg
  simp only [g,exp_smul_gammaIntegrand_eq_logWeight] at h
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).mp h

/-- Euler's gamma integral after substituting the logarithm of the inverse of
the integration variable. -/
theorem integral_complexLogInverseGammaWeight {z : ℂ} (hz : 0 < z.re) :
    (∫ x : ℝ, complexLogInverseGammaWeight z x) = Complex.Gamma z := by
  let g (y : ℝ) := (↑(Real.exp (-y)):ℂ)*(y:ℂ)^(z-1)
  calc
    _ = ∫ x : ℝ, complexLogInverseGammaWeight z (-x) :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding _).symm
    _ = ∫ x : ℝ, Real.exp x • g (Real.exp x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (exp_smul_gammaIntegrand_eq_logWeight z x).symm)
    _ = Complex.Gamma z := (integral_comp_exp g).trans (Complex.Gamma_eq_integral hz).symm

/-- The logarithmic triangular Whittaker weight with arbitrary complex
column parameters. -/
@[expose] noncomputable def grskComplexSpectralPatternExponent {n : ℕ} (β : Fin (n+1) → ℂ)
    (T : GRSKRectangle (n+1) (n+1)) : ℂ :=
  -(grskLowerEnergy T:ℂ) - ∑ j, β j * (Real.log (grskColumnType T j):ℂ)

/-- Product of the two triangular weights and the northwest factor in
logarithmic square coordinates. -/
@[expose] noncomputable def grskComplexSpectralFullOutputWeight {n : ℕ} (α β : Fin (n+1) → ℂ)
    (T : GRSKRectangle (n+1) (n+1)) : ℂ :=
  Complex.exp (↑(-1/(T (0,0)).val:ℝ) + grskComplexSpectralPatternExponent β T +
    grskComplexSpectralPatternExponent α (grskTranspose T))

theorem measurable_grskComplexSpectralPatternExponent_expArray {n : ℕ} (β : Fin (n+1) → ℂ) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskComplexSpectralPatternExponent β (expArray x)) := by
  unfold grskComplexSpectralPatternExponent
  have m : Measurable (fun x : ℝ ↦ (x:ℂ)) := Complex.continuous_ofReal.measurable
  exact (m.comp (measurable_grskLowerEnergy_expArray (n+1))).neg.sub
    (Finset.measurable_sum _ (fun j _ ↦ (m.comp (measurable_grskColumnType_expArray n j).log).const_mul (β j)))

theorem measurable_grskComplexSpectralFullOutputWeight_expArray {n : ℕ} (α β : Fin (n+1) → ℂ) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskComplexSpectralFullOutputWeight α β (expArray x)) := by
  unfold grskComplexSpectralFullOutputWeight
  have hperm : Measurable (fun (x : (Fin (n+1) × Fin (n+1)) → ℝ) p ↦ x (Prod.swap p)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hU : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦
      grskComplexSpectralPatternExponent α (grskTranspose (expArray x))) :=
    (measurable_grskComplexSpectralPatternExponent_expArray α).comp hperm
  have hbase : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ -1 / (expArray x (0,0)).val) := by
    simp only [expArray]
    fun_prop
  exact Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp hbase).add (measurable_grskComplexSpectralPatternExponent_expArray β)).add hU)

private theorem grskComplexSpectralColumnExponent_eq {n : ℕ} (β : Fin (n+1) → ℂ)
    (w : GRSKRectangle (n+1) (n+1)) :
    (∑ j, β j * (Real.log (grskColumnType (geometricRSKRectangle (n+1) (n+1) w) j):ℂ)) =
      ∑ p : Fin (n+1) × Fin (n+1), β p.2 * (Real.log (w p).val:ℂ) := by
  have ht (j : Fin (n+1)) : grskColumnType (geometricRSKRectangle (n+1) (n+1) w) j =
      ∏ i, (w (i,j)).val := geometricRSKRectangle_col_type w j
  simp_rw [ht,Real.log_prod (fun i _ ↦ (w _).property.ne'),Complex.ofReal_sum,Finset.mul_sum]
  rw [Fintype.sum_prod_type,Finset.sum_comm]

/-- The square weight pulls back under gRSK to the product of log-coordinate
inverse-gamma factors, including the imaginary parts of the parameters. -/
theorem grskComplexSpectralFullOutputWeight_geometricRSK {n : ℕ} (α β : Fin (n+1) → ℂ)
    (x : (Fin (n+1) × Fin (n+1)) → ℝ) :
    grskComplexSpectralFullOutputWeight α β (geometricRSKRectangle (n+1) (n+1) (expArray x)) =
      ∏ p : Fin (n+1) × Fin (n+1), complexLogInverseGammaWeight (α p.1+β p.2) (x p) := by
  let w := expArray x
  let T := geometricRSKRectangle (n+1) (n+1) w
  have hE := grskReciprocalEnergy_split T
  change grskReciprocalEnergy (geometricRSKRectangle (n+1) (n+1) w) = _ at hE
  rw [grskReciprocalEnergy_geometricRSKRectangle] at hE
  have hE' : (-1/(T (0,0)).val:ℝ) - grskLowerEnergy T - grskLowerEnergy (grskTranspose T) =
      -(∑ p, Real.exp (-(x p))) := by
    simp only [w,expArray,one_div,← Real.exp_neg] at hE
    rw [neg_div,one_div]
    linarith [hE]
  have hU : (∑ p : Fin (n+1) × Fin (n+1), α p.2 * (Real.log (grskTranspose w p).val:ℂ)) =
      ∑ p : Fin (n+1) × Fin (n+1), α p.1 * (Real.log (w p).val:ℂ) :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ ↦ rfl)
  change grskComplexSpectralFullOutputWeight α β T = _
  simp only [grskComplexSpectralFullOutputWeight,grskComplexSpectralPatternExponent,complexLogInverseGammaWeight,← Complex.exp_sum]
  congr 1
  have hp := congrArg Complex.ofReal hE'
  simp only [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_sum] at hp
  have hβ : (∑ j, β j * (Real.log (grskColumnType T j):ℂ)) = _ := grskComplexSpectralColumnExponent_eq β w
  have hα := grskComplexSpectralColumnExponent_eq α (grskTranspose w)
  rw [← geometricRSKRectangle_transpose] at hα
  change (∑ j, α j * (Real.log (grskColumnType (grskTranspose T) j):ℂ)) = _ at hα
  rw [hβ,hα,hU]
  simp only [w,expArray,Real.log_exp,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  linear_combination hp

/-- Complex square Bump–Stade before integrating out either triangular
pattern. The real parts of all inverse-gamma shapes must be positive. -/
theorem integral_grskComplexSpectralFullOutputWeight {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) :
    (∫ x : (Fin (n+1) × Fin (n+1)) → ℝ, grskComplexSpectralFullOutputWeight α β (expArray x)) =
      ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (α p.1+β p.2) := by
  let X := (Fin (n+1) × Fin (n+1)) → ℝ
  let G := grskLogged (geometricRSKRectangle (n+1) (n+1))
  let f (x : X) := grskComplexSpectralFullOutputWeight α β (expArray x)
  have hG : MeasurePreserving G volume volume := measurePreserving_log_geometricRSKRectangle (n+1) (n+1)
  have mf : Measurable f := measurable_grskComplexSpectralFullOutputWeight_expArray α β
  change (∫ x : X, f x) = _
  rw [← hG.map_eq, integral_map hG.measurable.aemeasurable mf.aestronglyMeasurable]
  have hPoint (x : X) : f (G x) = ∏ p, complexLogInverseGammaWeight (α p.1+β p.2) (x p) := by
    change grskComplexSpectralFullOutputWeight α β (expArray (logArray (geometricRSKRectangle (n+1) (n+1) (expArray x)))) = _
    rw [expArray_logArray,grskComplexSpectralFullOutputWeight_geometricRSK]
  simp only [hPoint]
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun p _ ↦ integral_complexLogInverseGammaWeight (h p.1 p.2)

theorem integrable_grskComplexSpectralFullOutputWeight {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) :
    Integrable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskComplexSpectralFullOutputWeight α β (expArray x)) := by
  have hRe i j : 0 < (α i).re+(β j).re := by simpa only [Complex.add_re] using h i j
  refine ⟨(measurable_grskComplexSpectralFullOutputWeight_expArray α β).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hNorm (T : GRSKRectangle (n+1) (n+1)) :
      ENNReal.ofReal ‖grskComplexSpectralFullOutputWeight α β T‖ =
        grskSpectralFullOutputWeight (fun i ↦ (α i).re) (fun j ↦ (β j).re) T := by
    simp only [grskComplexSpectralFullOutputWeight,grskComplexSpectralPatternExponent,
      grskSpectralFullOutputWeight,grskSpectralPatternLogDensity,Complex.norm_exp,Complex.add_re,
      Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,
      mul_zero,sub_zero]
  simp_rw [hNorm]
  rw [lintegral_grskSpectralFullOutputWeight _ _ hRe]
  exact ENNReal.ofReal_lt_top

theorem grskComplexSpectralPatternExponent_congr {n : ℕ} (β : Fin (n+1) → ℂ)
    {T U : GRSKRectangle (n+1) (n+1)}
    (h : ∀ p : Fin (n+1) × Fin (n+1), p.2 ≤ p.1 → T p = U p) :
    grskComplexSpectralPatternExponent β T = grskComplexSpectralPatternExponent β U := by
  simp only [grskComplexSpectralPatternExponent,grskLowerEnergy_congr h,grskColumnType_congr h]

@[expose] noncomputable def grskComplexSpectralAnchorWeight {n : ℕ} (β : Fin (n+1) → ℂ)
    (z : GRSKAnchorPattern (n+1)) : ℂ :=
  Complex.exp (grskComplexSpectralPatternExponent β (grskExpandAnchorPattern z))

theorem measurable_grskComplexSpectralAnchorWeight {n : ℕ} (β : Fin (n+1) → ℂ) :
    Measurable (grskComplexSpectralAnchorWeight β) := by
  let f (z : GRSKAnchorPattern (n+1)) (p : Fin (n+1) × Fin (n+1)) :=
    (grskSymmetricAnchorCoordinates (n+1)).symm z (grskLowerRepresentative p)
  have mf : Measurable f := Measurable.of_eval fun p ↦
    (measurable_pi_apply _).comp (grskSymmetricAnchorCoordinates (n+1)).symm.measurable
  exact Complex.continuous_exp.measurable.comp ((measurable_grskComplexSpectralPatternExponent_expArray β).comp mf)

/-- The complex Whittaker integral in the same triangular coordinates as
the real gRSK Whittaker function. -/
@[expose] noncomputable def grskComplexWhittakerIntegral {n : ℕ} (β : Fin (n+1) → ℂ)
    (d : GRSKAnchorDiag (n+1)) : ℂ :=
  ∫ q : GRSKAnchorOff (n+1), grskComplexSpectralAnchorWeight β (d,q)

theorem measurable_grskComplexWhittakerIntegral {n : ℕ} (β : Fin (n+1) → ℂ) :
    Measurable (grskComplexWhittakerIntegral β) :=
  (measurable_grskComplexSpectralAnchorWeight β).stronglyMeasurable.integral_prod_right'.measurable

/-- A common complex shift of the parameters multiplies the Whittaker
integral by a character of the shared log diagonal. -/
theorem grskComplexWhittakerIntegral_shift {n : ℕ} (β : Fin (n+1) → ℂ)
    (z : ℂ) (d : GRSKAnchorDiag (n+1)) :
    grskComplexWhittakerIntegral (fun i ↦ β i+z) d =
      Complex.exp (-z * ∑ i : Fin (n+1), (d i:ℂ))*grskComplexWhittakerIntegral β d := by
  unfold grskComplexWhittakerIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  let T := grskExpandAnchorPattern (d,q)
  have hD : ∑ j, (Real.log (grskColumnType T j):ℂ) = ∑ i : Fin (n+1), (d i:ℂ) := by
    rw [← Complex.ofReal_sum,show (∑ j, Real.log (grskColumnType T j)) = grskColumnLogType T from rfl,
      grskColumnLogType_eq_sum_diag,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold T
    rw [grskExpandAnchorPattern_diag,Real.log_exp]
  change Complex.exp (grskComplexSpectralPatternExponent (fun i ↦ β i+z) T) =
    Complex.exp (-z * ∑ i : Fin (n+1), (d i:ℂ))*Complex.exp (grskComplexSpectralPatternExponent β T)
  rw [← Complex.exp_add]
  congr 1
  simp only [grskComplexSpectralPatternExponent,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hD]
  ring

/-- A bounded measurable test on the shared diagonal passes unchanged
through integration over the two strict triangles. -/
theorem integral_grskComplexSpectralFullOutputWeight_mul_diagonal {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) (H : GRSKAnchorDiag (n+1) → ℂ) (mH : Measurable H)
    {C : ℝ} (hH : ∀ d, ‖H d‖ ≤ C) :
    (∫ x : (Fin (n+1) × Fin (n+1)) → ℝ,
        H (fun i ↦ x (i,i))*grskComplexSpectralFullOutputWeight α β (expArray x)) =
      ∫ d : GRSKAnchorDiag (n+1), (H d*(Real.exp (-1 / Real.exp (d 0)):ℂ))*
        grskComplexWhittakerIntegral β d*grskComplexWhittakerIntegral α d := by
  let X := GRSKAnchorDiag (n+1)
  let Y := GRSKAnchorOff (n+1)
  let A (d : X) := H d*(Real.exp (-1 / Real.exp (d 0)):ℂ)
  let φ := grskComplexSpectralAnchorWeight β
  let ψ := grskComplexSpectralAnchorWeight α
  let G (z : (X × Y) × Y) := A z.1.1*φ z.1*ψ (z.1.1,z.2)
  let e := grskFullAnchorCoordinates (n+1)
  have mA : Measurable A := mH.mul (Complex.continuous_ofReal.measurable.comp (by fun_prop))
  have mG : Measurable G := ((mA.comp measurable_fst.fst).mul
      ((measurable_grskComplexSpectralAnchorWeight β).comp measurable_fst)).mul
    ((measurable_grskComplexSpectralAnchorWeight α).comp (measurable_fst.fst.prodMk measurable_snd))
  have hG (x : (Fin (n+1) × Fin (n+1)) → ℝ) :
      G (e x) = H (fun i ↦ x (i,i))*grskComplexSpectralFullOutputWeight α β (expArray x) := by
    have hL := grskComplexSpectralPatternExponent_congr β (grskExpandAnchorPattern_full_lower x)
    have hU := grskComplexSpectralPatternExponent_congr α (grskExpandAnchorPattern_full_upper x)
    have hd : (e x).1.1 = fun i ↦ x (i,i) := funext (grskFullAnchorCoordinates_diagonal x)
    unfold G A φ ψ grskComplexSpectralAnchorWeight grskComplexSpectralFullOutputWeight
    rw [hL,hU,hd,Complex.ofReal_exp,Complex.exp_add,Complex.exp_add]
    simp only [expArray,mul_assoc]
  have hme := measurePreserving_grskFullAnchorCoordinates (n+1)
  have hFun : G ∘ e = fun x ↦ H (fun i ↦ x (i,i))*grskComplexSpectralFullOutputWeight α β (expArray x) := funext hG
  have hIG : Integrable G ((volume.prod volume).prod volume) := by
    rw [← hme.map_eq,integrable_map_measure mG.aestronglyMeasurable e.measurable.aemeasurable,hFun]
    exact (integrable_grskComplexSpectralFullOutputWeight α β h).bdd_mul
      (mH.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (i,i))).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hH _)
  have hI : (∫ z, G z ∂((volume.prod volume).prod volume)) =
      ∫ x : (Fin (n+1) × Fin (n+1)) → ℝ, H (fun i ↦ x (i,i))*grskComplexSpectralFullOutputWeight α β (expArray x) := by
    rw [← hme.integral_comp' G]
    change (∫ x, (G ∘ e) x) = _
    rw [hFun]
  have hFiber (z : X × Y) : (∫ p : Y, G (z,p)) = A z.1*φ z*grskComplexWhittakerIntegral α z.1 := by
    change (∫ p : Y, (A z.1*φ z)*ψ (z.1,p)) = (A z.1*φ z)*(∫ p : Y, ψ (z.1,p))
    exact integral_const_mul (A z.1*φ z) (fun p : Y ↦ ψ (z.1,p))
  rw [integral_prod G hIG,integral_prod _ hIG.integral_prod_left] at hI
  simp_rw [hFiber] at hI
  have hFiber' (d : X) : (∫ q : Y, A d*φ (d,q)*grskComplexWhittakerIntegral α d) =
      A d*grskComplexWhittakerIntegral β d*grskComplexWhittakerIntegral α d := by
    rw [integral_mul_const,integral_const_mul]
    rfl
  simpa only [Prod.fst,hFiber'] using hI.symm

/-- Complex square Bump–Stade after integrating out the two strict triangles.
Absolute integrability follows from Bump–Stade at the real parts. -/
theorem integral_grskComplexWhittaker_mul_grskComplexWhittaker {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) :
    (∫ d : GRSKAnchorDiag (n+1), (Real.exp (-1 / Real.exp (d 0)):ℂ)*
      grskComplexWhittakerIntegral β d*grskComplexWhittakerIntegral α d) =
      ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (α p.1+β p.2) := by
  have he := integral_grskComplexSpectralFullOutputWeight_mul_diagonal α β h (fun _ ↦ 1)
    measurable_const (fun _ ↦ norm_one.le)
  simp only [one_mul] at he
  exact he.symm.trans (integral_grskComplexSpectralFullOutputWeight α β h)

end HalfSpaceKPZ.Polymer
