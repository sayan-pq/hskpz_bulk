module

public import HalfSpaceKPZ.Polymer.BarraquandWangBaxterTransform
public import HalfSpaceKPZ.Polymer.BarraquandWangSpectralProfiles
public import HalfSpaceKPZ.Polymer.WhittakerPinnedBumpStade
public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundarySharedInput

/-! # The two Plancherel profiles for a right-boundary rank step -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 650000

@[expose] def whittakerBoundaryBarnesLeft {n : ℕ} (ell : Fin (n+2) → ℂ) (c : ℝ)
    (d : Fin (n+1) → ℝ) : ℂ :=
  whittakerPinnedUpper (fun i ↦ ell i-(c:ℂ)) (-d)

@[expose] def whittakerBoundaryBarnesRight {n : ℕ} (b c : ℝ) : (Fin (n+1) → ℝ) → ℂ :=
  bwStripRightStep (2*b+c) (bwTrapezoidRightProfile b c (1/2))

theorem memLp_whittakerBoundaryBarnesLeft {n : ℕ} (ell : Fin (n+2) → ℂ) (c : ℝ)
    (hc : ∀ i, c < (ell i).re) : MemLp (whittakerBoundaryBarnesLeft ell c) 2 volume := by
  let X := Fin (n+1) → ℝ
  let α (i : Fin (n+2)) := ell i-(c:ℂ)
  let ap := α (Fin.last (n+1))
  let ν (i : Fin (n+1)) := -α i.castSucc
  let P := grskWhittakerSouthProfile ν 1
  let A : X → ℂ := whittakerBoundaryBarnesLeft ell c
  have mP : Measurable P := measurable_grskWhittakerSouthProfile ν 1
  have hP : MemLp P 2 volume := memLp_grskWhittakerSouthProfile ν
    (fun i ↦ by simp only [ν,α,Complex.neg_re,Complex.sub_re,Complex.ofReal_re]; linarith [hc i.castSucc]) zero_lt_one
  have hap : 0 < ap.re := by simpa only [ap,α,Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr (hc _)
  let Pnorm (d : X) : ℂ := (‖P d‖:ℂ)
  have mPn : Measurable Pnorm := Complex.continuous_ofReal.measurable.comp mP.norm
  have hPn : MemLp Pnorm 2 volume := (hP.norm.ofReal)
  obtain ⟨hFib,hSchur⟩ := memLp_bwStripRightStep hap mPn hPn
  have mA : Measurable A := (measurable_whittakerPinnedUpper α).comp measurable_neg
  apply hSchur.mono mA.aestronglyMeasurable
  filter_upwards [hFib] with d hd
  let E := MeasurableEquiv.neg X
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg volume
  have hA : A d = ∫ y : X,
      whittakerBaxterKernel ap (whittakerLogCoordinates (-d)) (whittakerLogCoordinates (-y))*P y := by
    unfold A whittakerBoundaryBarnesLeft
    rw [whittakerPinnedUpper_eq_integral]
    change (∫ z : X, whittakerTerminalLaplace 1 (whittakerLogCoordinates z)*
      whittakerBaxterKernel ap (whittakerLogCoordinates (-d)) (whittakerLogCoordinates z)*
        grskComplexWhittakerIntegral ν (-z)) = _
    rw [← hE.integral_comp' (fun z : X ↦ whittakerTerminalLaplace 1 (whittakerLogCoordinates z)*
      whittakerBaxterKernel ap (whittakerLogCoordinates (-d)) (whittakerLogCoordinates z)*
        grskComplexWhittakerIntegral ν (-z))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change whittakerTerminalLaplace 1 (whittakerLogCoordinates (-y))*
      whittakerBaxterKernel ap (whittakerLogCoordinates (-d)) (whittakerLogCoordinates (-y))*
        grskComplexWhittakerIntegral ν (-(-y)) = _
    rw [neg_neg]
    have hPot : whittakerTerminalLaplace 1 (whittakerLogCoordinates (-y)) =
        ((exp (-1*exp (y (Fin.last n)))):ℝ) := by
      change Complex.exp ((-1/exp (-y (Fin.last n)):ℝ):ℂ) = _
      rw [exp_neg,div_inv_eq_mul,Complex.ofReal_exp]
    rw [hPot]
    unfold P grskWhittakerSouthProfile
    ring
  rw [hA]
  have hRev (y : X) : ‖whittakerBaxterKernel ap (whittakerLogCoordinates (-d))
      (whittakerLogCoordinates (-y))*P y‖ = ‖bwStripLink ap.re d y*Pnorm y‖ := by
    rw [norm_mul,norm_mul]
    congr 1
    · apply Complex.ofReal_injective
      rw [ofReal_norm_whittakerBaxterKernel,ofReal_norm_bwStripLink]
      rfl
    · rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have hI : (∫ y : X, ‖bwStripLink ap.re d y*Pnorm y‖) =
      ‖bwStripRightStep ap.re Pnorm d‖ := by
    have hQ (y : X) : (‖bwStripLink ap.re d y*Pnorm y‖:ℂ) = bwStripLink ap.re d y*Pnorm y := by
      rw [norm_mul,Complex.ofReal_mul,ofReal_norm_bwStripLink]
      congr 1
      rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact integral_norm_eq_norm_integral_of_real_nonneg
      (fun y : X ↦ bwStripLink ap.re d y*Pnorm y) hQ
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [hRev,hI])

theorem whittakerBoundaryBarnesLeft_transform {n : ℕ} (ell : Fin (n+2) → ℂ)
    {c : ℝ} (hc : ∀ i, c < (ell i).re) (ξ : Fin (n+1) → ℝ) :
    Integrable (fun d ↦ whittakerBoundaryBarnesLeft ell c d * conj (grskImaginaryWhittaker ξ d)) ∧
      grskWhittakerTransform (whittakerBoundaryBarnesLeft ell c) ξ =
        ∏ i, ∏ j, Complex.Gamma (ell i-bwSpectralShift c (fun j ↦ -ξ j) j) := by
  let α (i : Fin (n+2)) := ell i-(c:ℂ)
  let β (j : Fin (n+1)) : ℂ := (ξ j:ℂ)*Complex.I
  have hStrip (i j) : 0 < (α i+β j).re := by
    simpa [α,β,Complex.mul_re] using sub_pos.mpr (hc i)
  have hPair := whittakerPinnedUpper_pairing α β hStrip
  let E := MeasurableEquiv.neg (Fin (n+1) → ℝ)
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg volume
  have hConj (d : Fin (n+1) → ℝ) :
      conj (grskComplexWhittakerIntegral β d) =
        grskComplexWhittakerIntegral (fun i ↦ -β i) d := by
    rw [conj_grskComplexWhittakerIntegral]
    congr 1
    funext i
    simp [β]
  change Integrable (fun d ↦ whittakerBoundaryBarnesLeft ell c d * conj (grskComplexWhittakerIntegral β d)) ∧ _
  simp_rw [hConj]
  have he (d : Fin (n+1) → ℝ) :
      whittakerBoundaryBarnesLeft ell c d * grskComplexWhittakerIntegral (fun i ↦ -β i) d =
        whittakerPinnedUpper α (E d)*grskComplexWhittakerIntegral (fun i ↦ -β i) (-E d) := by
    change _ = _*grskComplexWhittakerIntegral (fun i ↦ -β i) (-(-d))
    rw [neg_neg]
    rfl
  simp_rw [he]
  constructor
  · exact hE.integrable_comp_of_integrable hPair.1
  · change (∫ d, whittakerBoundaryBarnesLeft ell c d*conj (grskComplexWhittakerIntegral β d)) = _
    simp_rw [hConj,he]
    rw [hE.integral_comp' (fun d ↦ whittakerPinnedUpper α d*
      grskComplexWhittakerIntegral (fun i ↦ -β i) (-d))]
    refine hPair.2.trans ?_
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    unfold α β bwSpectralShift
    push_cast
    ring

theorem whittakerBoundaryBarnesRight_transform {n : ℕ} {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) :
    let R := whittakerBoundaryBarnesRight (n := n) b c
    MemLp R 2 volume ∧ ∀ ξ : Fin (n+1) → ℝ,
      Integrable (fun d ↦ R d*conj (grskImaginaryWhittaker ξ d)) ∧
      grskWhittakerTransform R ξ =
        (∏ i, Complex.Gamma (bwSpectralShift c ξ i+2*(b:ℂ)))*
          whittakerRightTrapezoidTransform (bwSpectralShift c ξ) (b:ℂ) 1 := by
  intro R
  let S := bwTrapezoidRightProfile (n := n) b c (1/2)
  let p := 2*b+c
  have hp : 0 < p := by unfold p; positivity
  have hu : (0:ℝ) < 1/2 := by norm_num
  have mS : Measurable S := measurable_bwTrapezoidRightProfile b c (1/2)
  have mR : Measurable R := measurable_bwStripRightStep p mS
  have hSE : Integrable (fun d ↦ ‖S d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) := by
    simpa only [S,grskImaginaryWhittaker,norm_mul,Complex.norm_conj] using
      (integrable_bwTrapezoidRightProfile_imaginary (n := n) hb hc hu (fun _ ↦ 0)).norm
  obtain ⟨hRE,hTr⟩ := bwStripRightStep_envelope_transform hp mS hSE
  refine ⟨(memLp_bwStripRightStep hp mS (memLp_bwTrapezoidRightProfile hb hc hu)).2,fun ξ ↦ ⟨?_,?_⟩⟩
  · have mW : Measurable (grskImaginaryWhittaker ξ) := measurable_grskComplexWhittakerIntegral _
    refine hRE.mono' (mR.mul (Complex.continuous_conj.measurable.comp mW)).aestronglyMeasurable
      (ae_of_all _ fun d ↦ ?_)
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_grskImaginaryWhittaker_le_zero ξ d) (norm_nonneg _)
  · change grskWhittakerTransform (bwStripRightStep p S) ξ = _
    rw [hTr,grskWhittakerTransform_bwTrapezoidRightProfile]
    rw [show (2:ℝ)*(1/2) = 1 by norm_num]
    apply congrArg (· * whittakerRightTrapezoidTransform (bwSpectralShift c ξ) (b:ℂ) 1)
    apply prod_congr rfl
    intro i _
    congr 1
    unfold p bwSpectralShift
    push_cast
    ring

end HalfSpaceKPZ.Polymer
