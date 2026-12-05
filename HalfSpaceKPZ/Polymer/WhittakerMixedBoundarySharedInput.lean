module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundaryReduction
public import HalfSpaceKPZ.Polymer.WhittakerBaxterSharedInput

/-! # Contraction of the shared input in the mixed boundary integral -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

private theorem ofReal_norm_integral_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) (h : ∀ x, (‖f x‖:ℂ) = f x) : (‖∫ x, f x ∂μ‖:ℂ) = ∫ x, f x ∂μ := by
  rw [← integral_norm_eq_norm_integral_of_real_nonneg f h, ← integral_complex_ofReal]
  simp_rw [h]

private theorem ofReal_norm_terminalLaplace {n : ℕ} (r : ℝ) (x : Fin (n+1) → ℝ) :
    (‖whittakerTerminalLaplace r (whittakerLogCoordinates x)‖:ℂ) =
      whittakerTerminalLaplace r (whittakerLogCoordinates x) := by
  simp only [whittakerTerminalLaplace,← Complex.ofReal_exp,Complex.norm_of_nonneg (exp_pos _).le]

private theorem ofReal_norm_logCharacter {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    (‖whittakerLogCharacter (a:ℂ) x‖:ℂ) = whittakerLogCharacter (a:ℂ) x := by
  simp only [whittakerLogCharacter,← Complex.ofReal_mul,← Complex.ofReal_exp,
    Complex.norm_of_nonneg (exp_pos _).le]

theorem ofReal_norm_whittakerRightTrapezoidProfile (n : ℕ) (a r : ℝ) (x : Fin (n+1) → ℝ) :
    (‖whittakerRightTrapezoidProfile n (a:ℂ) r x‖:ℂ) = whittakerRightTrapezoidProfile n (a:ℂ) r x := by
  induction n with
  | zero =>
    rw [whittakerRightTrapezoidProfile,norm_mul,Complex.ofReal_mul,
      ofReal_norm_terminalLaplace,ofReal_norm_logCharacter]
  | succ n ih =>
    simp only [whittakerRightTrapezoidProfile,norm_mul,Complex.ofReal_mul,ofReal_norm_terminalLaplace]
    congr 1
    apply ofReal_norm_integral_eq
    intro v
    rw [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerGiventalLink,Complex.ofReal_re]
    congr 1
    apply ofReal_norm_integral_eq
    intro w
    rw [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerBaxterKernel,Complex.zero_re,Complex.ofReal_zero,ih]

theorem integrable_whittakerRightBoundaryInner_integrand (n : ℕ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (w : Fin (n+1) → ℝ) :
    Integrable (fun y : Fin (n+1) → ℝ ↦ whittakerBaxterKernel 0 (whittakerLogCoordinates w)
        (whittakerLogCoordinates y)*whittakerRightTrapezoidProfile n (a:ℂ) r y) := by
  let Y := Fin (n+1) → ℝ
  let Cw := whittakerLogCharacter (a:ℂ) w
  let Q (s : ℂ) (y : Y) := whittakerBaxterKernel s (whittakerLogCoordinates w) (whittakerLogCoordinates y)
  let S := whittakerNormalizedRightBoundary n (a:ℂ) r
  let R := whittakerRightTrapezoidProfile n (a:ℂ) r
  obtain ⟨C,hC,hBound⟩ := exists_norm_whittakerNormalizedRightBoundary_le n ha hr
  have hEq (y : Y) : Q 0 y*R y = Cw*(Q a y*S y) := by
    unfold R
    rw [whittakerRightTrapezoidProfile_eq_character,← mul_assoc]
    change (whittakerBaxterKernel 0 (whittakerLogCoordinates w) (whittakerLogCoordinates y)*
      whittakerLogCharacter (a:ℂ) y)*S y = _
    rw [whittakerBaxterKernel_move_character,mul_assoc]
  change Integrable (fun y : Y ↦ Q 0 y*R y)
  simp_rw [hEq]
  have mQ : Continuous (Q a) := (continuous_whittakerBaxterKernel_logs a).comp
    (continuous_const.prodMk continuous_id)
  have mS : Measurable S := measurable_whittakerNormalizedRightBoundary n (a:ℂ) r
  have hI := (norm_grskWhittaker_regularLink_eq a w ha).1
  refine ((hI.norm.const_mul C).mono' (mQ.measurable.mul mS).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)).const_mul Cw
  have hTerm := mul_le_mul_of_nonneg_left (norm_whittakerTerminalLaplace_le_one y hr) hC
  have hB : ‖S y‖ ≤ C*‖grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -y i)‖ := by
    refine (hBound y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa only [mul_one] using hTerm
  change ‖Q a y*S y‖ ≤ C*‖Q a y*grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -y i)‖
  simp only [norm_mul]
  simpa only [mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left hB (norm_nonneg (Q a y))

/-- The mixed three-row integrand is absolutely integrable, and its shared
input can be integrated first. -/
theorem whittakerMixedBoundaryRemainder_sharedInput {n : ℕ} (ell : Fin (n+2) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let a := 2*(b:ℂ)
    let p := ell (Fin.last (n+1))+a
    let Y := Fin (n+1) → ℝ
    let B (z : Y) := whittakerTerminalLaplace r (whittakerLogCoordinates z)
    let W (z : Y) := grskComplexWhittakerIntegral (fun i ↦ -ell i.castSucc-a) (fun i ↦ -z i)
    let P := whittakerRightTrapezoidProfile n a r
    let Q (s : ℂ) (w z : Y) := whittakerBaxterKernel s (whittakerLogCoordinates w) (whittakerLogCoordinates z)
    Integrable (fun q : (Y × Y) × Y ↦
      B q.1.1*W q.1.1*Q p q.1.2 q.1.1*(Q 0 q.1.2 q.2*P q.2))
      (((volume : Measure Y).prod volume).prod volume) ∧
    whittakerMixedBoundaryRemainder ell b r = ∫ y : Y, ∫ z : Y, B z*W z*P y*
      (∫ w : Y, Q p w z*Q 0 w y) := by
  intro a p Y B W P Q
  let J (w y : Y) := Q 0 w y * P y
  let A (z w : Y) := B z*W z*Q p w z
  let K (q : (Y × Y) × Y) := A q.1.1 q.1.2 * J q.1.2 q.2
  let H := whittakerRightBoundaryInner n a r
  have ha : ((2*b:ℝ):ℂ) = a := by unfold a; push_cast; ring
  have hJI (w : Y) : Integrable (J w) := by
    have h := integrable_whittakerRightBoundaryInner_integrand n (show 0 < 2*b by positivity) hr.le w
    rw [ha] at h
    exact h
  have hJpos (w y : Y) : (‖J w y‖:ℂ) = J w y := by
    change (‖Q 0 w y*whittakerRightTrapezoidProfile n a r y‖:ℂ) =
      Q 0 w y*whittakerRightTrapezoidProfile n a r y
    rw [← ha, norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerRightTrapezoidProfile]
    have hq := ofReal_norm_whittakerBaxterKernel 0 w y
    simp only [Complex.zero_re,Complex.ofReal_zero] at hq
    rw [show (‖Q 0 w y‖:ℂ) = Q 0 w y from hq]
  have hI := (whittakerRightTrapezoidTransform_mixedBoundaryReduction (n := n) ell hb hr hell).1
  have hH : Integrable (fun q : Y × Y ↦ A q.1 q.2 * H q.2) ((volume : Measure Y).prod volume) := by
    have hA (q : Y × Y) : A q.1 q.2 * H q.2 = B q.1*W q.1*(Q p q.2 q.1*H q.2) := by
      unfold A
      ring
    simp_rw [hA]
    exact hI
  have mB : Measurable B := (continuous_whittakerTerminalLaplace_logs r).measurable
  have mW : Measurable W := (measurable_grskComplexWhittakerIntegral _).comp (by fun_prop)
  have mQ (s : ℂ) : Measurable (fun q : Y × Y ↦ Q s q.1 q.2) :=
    (continuous_whittakerBaxterKernel_logs s).measurable
  have mP : Measurable P := by
    have hC : Continuous (whittakerLogCharacter (n := n+1) a) := by unfold whittakerLogCharacter; fun_prop
    change Measurable (whittakerRightTrapezoidProfile n a r)
    rw [funext (whittakerRightTrapezoidProfile_eq_character n a r)]
    exact hC.measurable.mul (measurable_whittakerNormalizedRightBoundary n a r)
  have m₁ : Measurable (Prod.fst : Y × Y → Y) := measurable_fst
  have m₂ : Measurable (Prod.snd : Y × Y → Y) := measurable_snd
  have mSwap : Measurable (Prod.swap : Y × Y → Y × Y) := measurable_swap
  have mB₁ := mB.comp m₁
  have mW₁ := mW.comp m₁
  have mQ₁ := (mQ p).comp mSwap
  have mP₂ := mP.comp m₂
  have mA : Measurable (fun q : Y × Y ↦ A q.1 q.2) := (mB₁.mul mW₁).mul mQ₁
  have mJ : Measurable (fun q : Y × Y ↦ J q.1 q.2) := (mQ 0).mul mP₂
  have mFst : Measurable (fun q : (Y × Y) × Y ↦ q.1) := measurable_fst
  have mSnd : Measurable (fun q : (Y × Y) × Y ↦ (q.1.2,q.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have mAFst := mA.comp mFst
  have mJSnd := mJ.comp mSnd
  have mK : Measurable K := mAFst.mul mJSnd
  have hK : Integrable K (((volume : Measure Y).prod volume).prod volume) := by
    refine (integrable_prod_iff mK.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun q ↦ ?_
      change Integrable (fun y : Y ↦ A q.1 q.2*J q.2 y)
      exact (hJI q.2).const_mul (A q.1 q.2)
    · have hNorm (q : Y × Y) : (∫ y : Y, ‖K (q,y)‖) = ‖A q.1 q.2*H q.2‖ := by
        simp only [K,norm_mul,integral_const_mul]
        rw [integral_norm_eq_norm_integral_of_real_nonneg (J q.2) (hJpos q.2)]
        rfl
      simpa only [hNorm] using hH.norm
  have hA (z w : Y) : (∫ y : Y, K ((z,w),y)) = B z*W z*(Q p w z*H w) := by
    change (∫ y : Y, A z w*J w y) = _
    rw [integral_const_mul]
    change B z*W z*Q p w z*H w = _
    ring
  have hZY : ∀ᵐ y : Y,
      (∫ q : Y × Y, K (q,y) ∂(volume : Measure Y).prod volume) =
        ∫ z : Y, B z*W z*P y*(∫ w : Y, Q p w z * Q 0 w y) := by
    filter_upwards [hK.prod_left_ae] with y hy
    have h' (z w : Y) : K ((z,w),y) = B z*W z*P y*(Q p w z*Q 0 w y) := by
      unfold K A J
      dsimp only
      ring
    change (∫ q : Y × Y, K (q,y) ∂(volume : Measure Y).prod volume) = _
    rw [integral_prod _ hy]
    simp_rw [h',integral_const_mul]
  have hLeft : whittakerMixedBoundaryRemainder ell b r =
      ∫ q : Y × Y, ∫ y : Y, K (q,y) ∂volume ∂(volume : Measure Y).prod volume := by
    rw [integral_prod _ hK.integral_prod_left]
    simp_rw [hA,integral_const_mul]
    rfl
  refine ⟨hK,?_⟩
  rw [hLeft,integral_integral_swap (f := fun q y ↦ K (q,y)) hK]
  exact integral_congr_ae hZY

theorem whittakerMixedBoundaryRemainder_eq_sharedInput {n : ℕ} (ell : Fin (n+2) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let a := 2*(b:ℂ)
    let p := ell (Fin.last (n+1))+a
    let Y := Fin (n+1) → ℝ
    let B (z : Y) := whittakerTerminalLaplace r (whittakerLogCoordinates z)
    let W (z : Y) := grskComplexWhittakerIntegral (fun i ↦ -ell i.castSucc-a) (fun i ↦ -z i)
    let P := whittakerRightTrapezoidProfile n a r
    let Q (s : ℂ) (w z : Y) := whittakerBaxterKernel s (whittakerLogCoordinates w) (whittakerLogCoordinates z)
    whittakerMixedBoundaryRemainder ell b r = ∫ y : Y, ∫ z : Y, B z*W z*P y*
      (∫ w : Y, Q p w z*Q 0 w y) :=
  (whittakerMixedBoundaryRemainder_sharedInput ell hb hr hell).2

/-- After the shared-input contraction, the two terminal potentials are
coupled through the harmonic combination of their final coordinates. -/
theorem whittakerMixedBoundaryRemainder_eq_harmonicKernel {n : ℕ} (ell : Fin (n+2) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let a := 2*(b:ℂ)
    let p := ell (Fin.last (n+1))+a
    let Y := Fin (n+1) → ℝ
    let B (z : Y) := whittakerTerminalLaplace r (whittakerLogCoordinates z)
    let W (z : Y) := grskComplexWhittakerIntegral (fun i ↦ -ell i.castSucc-a) (fun i ↦ -z i)
    let P := whittakerRightTrapezoidProfile n a r
    let E (z y : Y) := Complex.exp (p*(Real.log (exp (z (Fin.last n))*exp (y (Fin.last n))/
      (exp (z (Fin.last n))+exp (y (Fin.last n)))):ℂ))
    let L (s : ℂ) (z : Y) (u : Fin n → ℝ) :=
      whittakerGiventalLink s (whittakerLogCoordinates z) (whittakerLogCoordinates u)
    whittakerMixedBoundaryRemainder ell b r = Complex.Gamma p *
      ∫ y : Y, ∫ z : Y, B z*W z*P y*E z y*(∫ u : Fin n → ℝ, L 0 z u*L (-p) y u) := by
  intro a p Y B W P E L
  rw [whittakerMixedBoundaryRemainder_eq_sharedInput ell hb hr hell]
  have hp : 0 < p.re := by
    unfold p a
    rw [show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,Complex.add_re,Complex.ofReal_re]
    linarith [hell (Fin.last (n+1))]
  have hQ (z y : Y) : (∫ w : Y, whittakerBaxterKernel p (whittakerLogCoordinates w)
      (whittakerLogCoordinates z) * whittakerBaxterKernel 0 (whittakerLogCoordinates w)
        (whittakerLogCoordinates y)) = Complex.Gamma p*E z y*(∫ u : Fin n → ℝ, L 0 z u*L (-p) y u) := by
    exact integral_whittakerBaxter_shared_input hp (whittakerLogCoordinates z) (whittakerLogCoordinates y)
      (fun _ ↦ exp_pos _) (fun _ ↦ exp_pos _)
  change (∫ y : Y, ∫ z : Y, B z*W z*P y*(∫ w : Y, whittakerBaxterKernel p
    (whittakerLogCoordinates w) (whittakerLogCoordinates z) * whittakerBaxterKernel 0
    (whittakerLogCoordinates w) (whittakerLogCoordinates y))) = _
  simp_rw [hQ]
  have hEq (z y : Y) : B z*W z*P y*(Complex.Gamma p*E z y*(∫ u : Fin n → ℝ, L 0 z u*L (-p) y u)) =
      Complex.Gamma p*(B z*W z*P y*E z y*(∫ u : Fin n → ℝ, L 0 z u*L (-p) y u)) := by ring
  simp_rw [hEq,integral_const_mul]

end HalfSpaceKPZ.Polymer
