module

public import HalfSpaceKPZ.Polymer.BarraquandWangOutputPolynomial

/-! # Integrable joint envelopes for the physical trapezoid -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ENNReal

set_option maxHeartbeats 550000

namespace HalfSpaceKPZ.Polymer

@[expose] def bwTrapezoidJointCoordinates (T m : ℕ) (hm : m ≤ T) :
    (GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) ≃ᵐ BWStrip (T-m) (2*m) × BWTail (T-m) :=
  (bwTrapezoidStripCoordinates T m hm).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg (BWTail (T-m))))

theorem measurePreserving_bwTrapezoidJointCoordinates (T m : ℕ) (hm : m ≤ T) :
    MeasurePreserving (bwTrapezoidJointCoordinates T m hm) volume (volume.prod volume) :=
  ((MeasurePreserving.id _).prod (Measure.measurePreserving_neg volume)).comp
    (measurePreserving_bwTrapezoidStripCoordinates T m hm)

@[expose] def bwStripNorthwestReciprocal {n h : ℕ} (z : BWStrip n h) : ℝ :=
  1/(2*exp (bwStripDiagonal z 0 0))

private theorem measurable_bwStripNorthwestReciprocal {n h : ℕ} :
    Measurable (bwStripNorthwestReciprocal (n := n) (h := h)) := by
  unfold bwStripNorthwestReciprocal bwStripDiagonal
  fun_prop

private theorem ae_bwTrapezoidJointWeight_norm_eq_density {T m : ℕ}
    (hm : m ≤ T) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) (ρ u : ℝ) :
    let hM := Int.natCast_nonneg m
    let hTM : (m:ℤ) ≤ T := by exact_mod_cast hm
    let D := grskTrapezoidLogOutputDensity hM hTM θ α
    ∃ C : ℝ, 0 < C ∧
      ∀ᵐ y ∂(volume : Measure (GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ)),
        ‖bwTrapezoidJointWeight θ α ρ u (bwTrapezoidJointCoordinates T m hm y)‖ =
          (D y).toReal*exp (-(u*grskTrapezoidCornerSum (T := (T:ℤ)) hM y))/C := by
  intro hM hTM D
  let R := ∏ p : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ),
    grskSymmetricScale p.val ^ grskSymmetricShape θ α p.val / Real.Gamma (grskSymmetricShape θ α p.val)
  let A := 2*α*(((T-m+1)/2:ℕ):ℝ)*log 2
  let C := R*exp A
  have hR : 0 < R := prod_pos fun p _ ↦ div_pos
    (Real.rpow_pos_of_pos (grskSymmetricScale_pos p.val) _)
    (Real.Gamma_pos_of_pos (grskSymmetricShape_pos hθ hα p.val))
  have hC : 0 < C := mul_pos hR (exp_pos _)
  refine ⟨C,hC,?_⟩
  filter_upwards [ae_bwTrapezoidJointWeight_eq_outputExponent hm θ α ρ u] with y hy
  change bwTrapezoidJointWeight θ α ρ u (bwTrapezoidJointCoordinates T m hm y) = _ at hy
  rw [hy,Complex.norm_exp,Complex.ofReal_re]
  have hScaled : (D y).toReal*exp (-(u*grskTrapezoidCornerSum (T := (T:ℤ)) hM y)) =
      C*exp (bwTrapezoidOutputExponent hm θ α u y) := by
    unfold D grskTrapezoidLogOutputDensity grskTrapezoidOutputDensity C
    simp only
    rw [ENNReal.toReal_ofReal (mul_nonneg hR.le (exp_nonneg _))]
    have hi : (grskReflectedTrapezoidLastDiagonal hM hTM).val = T-m := by
      change ((T:ℤ)-(m:ℤ)).toNat = T-m
      omega
    conv_lhs => rw [mul_assoc,← exp_add]
    conv_rhs => rw [mul_assoc,← exp_add]
    unfold A
    simp only [bwTrapezoidOutputExponent,bwTrapezoidPaddedOutput]
    congr 2
    rw [hi]
    ring
  rw [hScaled,mul_div_cancel_left₀ _ hC.ne']

/-- The actual joint strip-and-tail integrand is integrable, and remains
integrable when its northwest exponential cutoff is replaced with a
sufficiently high polynomial cutoff. -/
theorem integrable_bwTrapezoidJointWeight_and_correction {T m : ℕ}
    (hm : m ≤ T) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) (ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    let μ : Measure (BWStrip (T-m) (2*m) × BWTail (T-m)) := volume.prod volume
    Integrable (bwTrapezoidJointWeight θ α ρ u) μ ∧
      ∃ r : ℕ, Integrable (fun z ↦ ‖bwTrapezoidJointWeight θ α ρ u z‖ *
        bwPolynomialCorrection r (bwStripNorthwestReciprocal z.1)) μ := by
  intro μ
  let hM := Int.natCast_nonneg m
  let hTM : (m:ℤ) ≤ T := by exact_mod_cast hm
  let Y := GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ
  let Z := BWStrip (T-m) (2*m) × BWTail (T-m)
  let E := bwTrapezoidJointCoordinates T m hm
  let D := grskTrapezoidLogOutputDensity hM hTM θ α
  let N (z : Z) := bwStripNorthwestReciprocal z.1
  let F : Z → ℂ := bwTrapezoidJointWeight θ α ρ u
  let H (y : Y) := exp (-(u*grskTrapezoidCornerSum (T := (T:ℤ)) hM y))
  let _ := bwTrapezoidDensity_isProbabilityMeasure hM hTM hθ hα
  have hE : MeasurePreserving E volume μ := measurePreserving_bwTrapezoidJointCoordinates T m hm
  obtain ⟨C,hC,hNorm⟩ := ae_bwTrapezoidJointWeight_norm_eq_density hm hθ hα ρ u
  change ∀ᵐ y ∂volume, ‖F (E y)‖ = (D y).toReal*H y/C at hNorm
  have hH (y : Y) : H y ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hu (by unfold grskTrapezoidCornerSum; positivity)))
  have mF : Measurable F := measurable_bwTrapezoidJointWeight θ α ρ u
  have mD : Measurable D := measurable_grskTrapezoidLogOutputDensity hM hTM θ α
  have mN : Measurable N := measurable_bwStripNorthwestReciprocal.comp measurable_fst
  have hDtop : ∀ᵐ y ∂(volume : Measure Y), D y < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hDint : Integrable (fun y : Y ↦ (D y).toReal) := by
    have hi := (integrable_withDensity_iff_integrable_smul' mD hDtop).mp (integrable_const (1:ℝ))
    simpa only [smul_eq_mul,mul_one] using hi
  constructor
  · rw [← hE.map_eq,integrable_map_measure mF.aestronglyMeasurable E.measurable.aemeasurable]
    apply (hDint.div_const C).mono' (mF.comp E.measurable).aestronglyMeasurable
    filter_upwards [hNorm] with y hy
    change ‖F (E y)‖ ≤ (D y).toReal/C
    rw [hy]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ENNReal.toReal_nonneg (hH y)) hC.le
  · obtain ⟨r,hr⟩ := exists_integrable_bwTrapezoidHalfEnergy_correction hm hθ hα
    refine ⟨r,?_⟩
    let B (z : Z) := ‖F z‖ * bwPolynomialCorrection r (N z)
    have mQ : Measurable (fun z : Z ↦ bwPolynomialCorrection r (N z)) := by unfold bwPolynomialCorrection; fun_prop
    have mB : Measurable B := mF.norm.mul mQ
    let U (y : Y) := bwPolynomialCorrection r (bwTrapezoidHalfEnergy y)
    let R := (r.factorial:ℝ)*exp 1
    have hR : 0 ≤ R := by unfold R; positivity
    have hI : Integrable (fun y : Y ↦ (D y).toReal*U y) := by
      have hi := (integrable_withDensity_iff_integrable_smul' mD hDtop).mp (show Integrable U _ from hr)
      simpa only [smul_eq_mul] using hi
    change Integrable B μ
    rw [← hE.map_eq,integrable_map_measure mB.aestronglyMeasurable E.measurable.aemeasurable]
    apply ((hI.const_mul R).div_const C).mono' (mB.comp E.measurable).aestronglyMeasurable
    filter_upwards [hNorm] with y hy
    have hn : 0 ≤ N (E y) := by unfold N bwStripNorthwestReciprocal; positivity
    have hle : N (E y) ≤ bwTrapezoidHalfEnergy y := bwTrapezoid_nw_le_halfEnergy hm y
    change ‖‖F (E y)‖*bwPolynomialCorrection r (N (E y))‖ ≤ R*((D y).toReal*U y)/C
    rw [norm_of_nonneg (mul_nonneg (norm_nonneg _) (bwPolynomialCorrection_nonneg r hn)),hy]
    have hQ : bwPolynomialCorrection r (N (E y)) ≤ R*U y := bwPolynomialCorrection_le_of_le r hn hle
    calc
      _ ≤ ((D y).toReal/C)*(R*U y) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ENNReal.toReal_nonneg (hH y)) hC.le
        · exact hQ
        · exact bwPolynomialCorrection_nonneg r hn
        · positivity
      _ = _ := by ring

end HalfSpaceKPZ.Polymer
