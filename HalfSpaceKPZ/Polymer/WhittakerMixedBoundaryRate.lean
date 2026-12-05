module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundarySharedInput

/-! # The auxiliary Gamma rate in the mixed boundary contraction -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

private def commonRateWeight (p : ℂ) (r z y h : ℝ) : ℂ :=
  Complex.exp (p*(h:ℂ)-(((r+exp h)/z+(r+exp h)/y:ℝ):ℂ))

private theorem ofReal_norm_commonRateWeight (p : ℂ) (r z y h : ℝ) :
    (‖commonRateWeight p r z y h‖:ℂ) = commonRateWeight (p.re:ℂ) r z y h := by
  simp only [commonRateWeight,Complex.norm_exp,Complex.ofReal_exp,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_sub,Complex.ofReal_mul]

private theorem integrable_commonRateWeight {p : ℂ} (hp : 0 < p.re) {z y : ℝ}
    (hz : 0 < z) (hy : 0 < y) (r : ℝ) : Integrable (commonRateWeight p r z y) := by
  let c := z⁻¹+y⁻¹
  have hc : 0 < c := add_pos (inv_pos.mpr hz) (inv_pos.mpr hy)
  have hI := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
    (integrable_complexScaledLogInverseGammaWeight hp hc)
  have hE (h : ℝ) : commonRateWeight p r z y h = Complex.exp ((-(r/z+r/y):ℝ):ℂ)*
      complexScaledLogInverseGammaWeight p c (-h) := by
    simp only [commonRateWeight,complexScaledLogInverseGammaWeight,c,← Complex.exp_add,
      div_eq_mul_inv,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,neg_neg]
    congr 1
    ring
  change Integrable (fun h : ℝ ↦ commonRateWeight p r z y h)
  simp_rw [hE]
  exact hI.const_mul _

/-- The auxiliary rate and the common Givental row preserve the absolute
fiber integral of the shared-input Baxter factors. -/
private theorem integral_norm_commonRate_sharedInput {n : ℕ} {p : ℂ} (hp : 0 < p.re)
    (r : ℝ) (z y : Fin (n+1) → ℝ) :
    let B (x : Fin (n+1) → ℝ) := whittakerTerminalLaplace r (whittakerLogCoordinates x)
    let C := commonRateWeight p r (exp (z (Fin.last n))) (exp (y (Fin.last n)))
    let L (s : ℂ) (x : Fin (n+1) → ℝ) (u : Fin n → ℝ) :=
      whittakerGiventalLink s (whittakerLogCoordinates x) (whittakerLogCoordinates u)
    let Q (s : ℂ) (w x : Fin (n+1) → ℝ) :=
      whittakerBaxterKernel s (whittakerLogCoordinates w) (whittakerLogCoordinates x)
    (∫ h : ℝ, ‖C h‖)*(∫ u : Fin n → ℝ, ‖L 0 z u*L (-p) y u‖) =
      ‖B z‖*‖B y‖*(∫ w : Fin (n+1) → ℝ, ‖Q p w z*Q 0 w y‖) := by
  intro B C L Q
  let s : ℂ := (p.re:ℂ)
  let x := exp (z (Fin.last n))
  let t := exp (y (Fin.last n))
  let E := Complex.exp (s*(log (x*t/(x+t)):ℂ))
  have hs : 0 < s.re := by simpa only [s,Complex.ofReal_re] using hp
  have hC (h : ℝ) : (‖C h‖:ℂ) = commonRateWeight s r x t h := ofReal_norm_commonRateWeight p r x t h
  have hL (u : Fin n → ℝ) : (‖L 0 z u*L (-p) y u‖:ℂ) = L 0 z u*L (-s) y u := by
    simp only [L,norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerGiventalLink,Complex.zero_re,
      Complex.ofReal_zero,Complex.neg_re,Complex.ofReal_neg,s]
  have hQ (w : Fin (n+1) → ℝ) : (‖Q p w z*Q 0 w y‖:ℂ) = Q s w z*Q 0 w y := by
    simp only [Q,norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerBaxterKernel,Complex.zero_re,
      Complex.ofReal_zero,s]
  have hG : (∫ w : Fin (n+1) → ℝ, Q s w z*Q 0 w y) =
      Complex.Gamma s*E*(∫ u : Fin n → ℝ, L 0 z u*L (-s) y u) :=
    integral_whittakerBaxter_shared_input hs (whittakerLogCoordinates z) (whittakerLogCoordinates y)
      (fun _ ↦ exp_pos _) (fun _ ↦ exp_pos _)
  have hR : (∫ h : ℝ, commonRateWeight s r x t h) = B z*B y*Complex.Gamma s*E := by
    have h := integral_whittakerBoundary_harmonic hs (z := x) (y := t) (exp_pos _) (exp_pos _) r
    change (∫ h : ℝ, commonRateWeight s r x t h) =
      Complex.exp ((-r/x:ℝ):ℂ)*Complex.exp ((-r/t:ℝ):ℂ)*Complex.Gamma s*E
    simp only [← Complex.exp_add]
    have hArg : ((-r/x:ℝ):ℂ)+((-r/t:ℝ):ℂ) = ((-(r/x+r/t):ℝ):ℂ) := by push_cast; ring
    rw [hArg]
    exact h
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← integral_complex_ofReal,hC,hL,hQ]
  rw [show (‖B z‖:ℂ) = B z from ofReal_norm_whittakerTerminalLaplace r z,
    show (‖B y‖:ℂ) = B y from ofReal_norm_whittakerTerminalLaplace r y,hG,hR]
  ring

/-- The harmonic terminal factor shifts the two outer rates by the same
positive amount and leaves the rates inside the right profile at `r`. -/
theorem whittakerMixedBoundaryRemainder_eq_commonRate {n : ℕ} (ell : Fin (n+3) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let a := 2*(b:ℂ)
    let p := ell (Fin.last (n+2))+a
    let Y := Fin (n+2) → ℝ
    let U := Fin (n+1) → ℝ
    let B (s : ℝ) (z : Y) := whittakerTerminalLaplace s (whittakerLogCoordinates z)
    let W (z : Y) := grskComplexWhittakerIntegral (fun i ↦ -ell i.castSucc-a) (fun i ↦ -z i)
    let L (s : ℂ) (z : Y) (u : U) :=
      whittakerGiventalLink s (whittakerLogCoordinates z) (whittakerLogCoordinates u)
    let R (y : Y) := ∫ v : U, L a y v*whittakerRightBoundaryInner n a r v
    whittakerMixedBoundaryRemainder (n := n+1) ell b r = ∫ y : Y, ∫ z : Y, ∫ h : ℝ,
      Complex.exp (p*(h:ℂ))*(B (r+exp h) z*W z)*(B (r+exp h) y*R y)*
        (∫ u : U, L 0 z u*L (-p) y u) := by
  intro a p Y U B W L R
  let T (z : Y) := exp (z (Fin.last (n+1)))
  let E (z y : Y) := Complex.exp (p*(log (T z*T y/(T z+T y)):ℂ))
  let S (z y : Y) := ∫ u : U, L 0 z u*L (-p) y u
  have pc : 0 < p.re := by
    unfold p a
    rw [show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,Complex.add_re,Complex.ofReal_re]
    linarith [hell (Fin.last (n+2))]
  have hCommon (z y : Y) :
      (∫ h : ℝ, Complex.exp (p*(h:ℂ))*B (r+exp h) z*B (r+exp h) y) =
        B r z*B r y*Complex.Gamma p*E z y := by
    have h := integral_whittakerBoundary_harmonic pc
      (z := exp (z (Fin.last (n+1)))) (y := exp (y (Fin.last (n+1)))) (exp_pos _) (exp_pos _) r
    convert h using 1
    · apply integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      unfold B
      simp only [whittakerTerminalLaplace,whittakerLogCoordinates,← Complex.exp_add]
      congr 1
      push_cast
      ring
    · unfold B E T
      simp only [whittakerTerminalLaplace,whittakerLogCoordinates,← Complex.exp_add]
      congr 3
      push_cast
      ring
  rw [whittakerMixedBoundaryRemainder_eq_harmonicKernel ell hb hr hell]
  change Complex.Gamma p*(∫ y : Y, ∫ z : Y, B r z*W z*(B r y*R y)*E z y*S z y) = _
  rw [← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hEq (h : ℝ) : Complex.exp (p*(h:ℂ))*(B (r+exp h) z*W z)*(B (r+exp h) y*R y)*S z y =
      (W z*R y*S z y)*(Complex.exp (p*(h:ℂ))*B (r+exp h) z*B (r+exp h) y) := by ring
  change _ = ∫ h : ℝ, Complex.exp (p*(h:ℂ))*(B (r+exp h) z*W z)*(B (r+exp h) y*R y)*S z y
  simp_rw [hEq,integral_const_mul]
  rw [hCommon]
  ring

/-- The common-rate representation can be integrated first over its two
boundary rows. The terminal rate inside each resulting rank contraction is
`r + exp h`. -/
theorem whittakerMixedBoundaryRemainder_eq_commonRatePairing {n : ℕ} (ell : Fin (n+3) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let a := 2*(b:ℂ)
    let p := ell (Fin.last (n+2))+a
    let Y := Fin (n+2) → ℝ
    let U := Fin (n+1) → ℝ
    let B (s : ℝ) (z : Y) := whittakerTerminalLaplace s (whittakerLogCoordinates z)
    let W (z : Y) := grskComplexWhittakerIntegral (fun i ↦ -ell i.castSucc-a) (fun i ↦ -z i)
    let L (s : ℂ) (z : Y) (u : U) :=
      whittakerGiventalLink s (whittakerLogCoordinates z) (whittakerLogCoordinates u)
    let R (y : Y) := ∫ v : U, L a y v*whittakerRightBoundaryInner n a r v
    whittakerMixedBoundaryRemainder (n := n+1) ell b r = ∫ h : ℝ, ∫ u : U,
      Complex.exp (p*(h:ℂ))*(∫ z : Y, B (r+exp h) z*W z*L 0 z u)*
        (∫ y : Y, B (r+exp h) y*R y*L (-p) y u) := by
  intro a p Y U B W L R
  let V := ℝ × U
  let T (z : Y) := exp (z (Fin.last (n+1)))
  let C (z y : Y) (h : ℝ) := commonRateWeight p r (T z) (T y) h
  let Q (s : ℂ) (w z : Y) := whittakerBaxterKernel s (whittakerLogCoordinates w) (whittakerLogCoordinates z)
  let D (z y : Y) (q : V) := W z*R y*(C z y q.1*(L 0 z q.2*L (-p) y q.2))
  let K (q : (Y × Y) × V) := D q.1.2 q.1.1 q.2
  let J (q : (Y × Y) × Y) := B r q.1.2*W q.1.2*Q p q.2 q.1.2*
    (Q 0 q.2 q.1.1*(B r q.1.1*R q.1.1))
  have hp : 0 < p.re := by
    unfold p a
    rw [show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,Complex.add_re,Complex.ofReal_re]
    linarith [hell (Fin.last (n+2))]
  have mW : Measurable W := (measurable_grskComplexWhittakerIntegral _).comp (by fun_prop)
  have mL (s : ℂ) : Measurable (fun q : Y × U ↦ L s q.1 q.2) :=
    (continuous_whittakerGiventalLink_logs s).measurable
  have mH : Measurable (whittakerRightBoundaryInner n a r) := measurable_whittakerRightBoundaryInner n a r
  have mRU : Measurable (fun q : Y × U ↦ L a q.1 q.2*whittakerRightBoundaryInner n a r q.2) :=
    (mL a).mul (mH.comp measurable_snd)
  have mR : Measurable R := mRU.stronglyMeasurable.integral_prod_right'.measurable
  have mC : Measurable (fun q : (Y × Y) × ℝ ↦ C q.1.2 q.1.1 q.2) := by
    unfold C commonRateWeight T
    fun_prop
  have mWmap : Measurable (fun q : (Y × Y) × V ↦ q.1.2) := measurable_fst.snd
  have mRmap : Measurable (fun q : (Y × Y) × V ↦ q.1.1) := measurable_fst.fst
  have mCmap : Measurable (fun q : (Y × Y) × V ↦ (q.1,q.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have mL₀map : Measurable (fun q : (Y × Y) × V ↦ (q.1.2,q.2.2)) :=
    measurable_fst.snd.prodMk measurable_snd.snd
  have mL₁map : Measurable (fun q : (Y × Y) × V ↦ (q.1.1,q.2.2)) :=
    measurable_fst.fst.prodMk measurable_snd.snd
  have mW' := mW.comp mWmap
  have mR' := mR.comp mRmap
  have mC' := mC.comp mCmap
  have mL₀ := (mL 0).comp mL₀map
  have mL₁ := (mL (-p)).comp mL₁map
  have mK : Measurable K := (mW'.mul mR').mul (mC'.mul (mL₀.mul mL₁))
  have hJ : Integrable J (((volume : Measure Y).prod volume).prod volume) := by
    have hRaw := (whittakerMixedBoundaryRemainder_sharedInput (n := n+1) ell hb hr hell).1
    have hAssoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (Y × Y) × Y ≃ᵐ Y × (Y × Y))
        (((volume : Measure Y).prod volume).prod volume) (volume.prod (volume.prod volume)) :=
      measurePreserving_prodAssoc _ _ _
    have hSwap := Measure.measurePreserving_swap (μ := (volume : Measure Y))
      (ν := (volume : Measure Y).prod (volume : Measure Y))
    have hi := (hSwap.comp hAssoc).integrable_comp_of_integrable hRaw
    change Integrable (fun q : (Y × Y) × Y ↦ B r q.1.2*W q.1.2*Q p q.2 q.1.2*
      (Q 0 q.2 q.1.1*(B r q.1.1*R q.1.1))) _ at hi
    exact hi
  have hK : Integrable K (((volume : Measure Y).prod volume).prod ((volume : Measure ℝ).prod volume)) := by
    refine (integrable_prod_iff mK.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun q ↦ ?_
      have hC := integrable_commonRateWeight hp (z := T q.2) (y := T q.1) (exp_pos _) (exp_pos _) r
      have hL : Integrable (fun u : U ↦ L 0 q.2 u*L (-p) q.1 u) :=
        integrable_whittakerGiventalLinks_sharedInput hp (whittakerLogCoordinates q.2)
          (whittakerLogCoordinates q.1) (fun _ ↦ exp_pos _) (fun _ ↦ exp_pos _)
      change Integrable (fun v : V ↦ W q.2*R q.1*(C q.2 q.1 v.1*(L 0 q.2 v.2*L (-p) q.1 v.2))) _
      exact (hC.mul_prod hL).const_mul _
    · have hNorm (q : Y × Y) :
          (∫ v : V, ‖K (q,v)‖ ∂(volume : Measure ℝ).prod volume) = ∫ w : Y, ‖J (q,w)‖ := by
        have h1 (v : V) : ‖K (q,v)‖ = ‖W q.2*R q.1‖*(‖C q.2 q.1 v.1‖*‖L 0 q.2 v.2*L (-p) q.1 v.2‖) := by
          change ‖W q.2*R q.1*(C q.2 q.1 v.1*(L 0 q.2 v.2*L (-p) q.1 v.2))‖ = _
          simp only [norm_mul]
        have h2 (w : Y) : ‖J (q,w)‖ = ‖W q.2*R q.1‖*(‖B r q.2‖*‖B r q.1‖)*‖Q p w q.2*Q 0 w q.1‖ := by
          simp only [J,norm_mul]
          ring
        simp_rw [h1,h2]
        change (∫ v : ℝ × U, ‖W q.2*R q.1‖*(‖C q.2 q.1 v.1‖*‖L 0 q.2 v.2*L (-p) q.1 v.2‖)
          ∂(volume : Measure ℝ).prod volume) = _
        simp only [integral_const_mul]
        rw [integral_prod_mul (fun h : ℝ ↦ ‖C q.2 q.1 h‖) (fun u : U ↦ ‖L 0 q.2 u*L (-p) q.1 u‖)]
        have hh := integral_norm_commonRate_sharedInput hp r q.2 q.1
        change (∫ h : ℝ, ‖C q.2 q.1 h‖)*(∫ u : U, ‖L 0 q.2 u*L (-p) q.1 u‖) = _ at hh
        rw [hh]
        ring
      simpa only [hNorm] using hJ.norm.integral_prod_left
  have hFactor (z y : Y) (h : ℝ) : C z y h = Complex.exp (p*(h:ℂ))*B (r+exp h) z*B (r+exp h) y := by
    unfold C commonRateWeight B T
    simp only [whittakerTerminalLaplace,whittakerLogCoordinates,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hLhs : whittakerMixedBoundaryRemainder (n := n+1) ell b r =
      ∫ q : Y × Y, ∫ v : V, K (q,v) ∂(volume : Measure ℝ).prod volume ∂(volume : Measure Y).prod volume := by
    rw [whittakerMixedBoundaryRemainder_eq_commonRate ell hb hr hell,integral_prod _ hK.integral_prod_left]
    apply integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have h1 (v : V) : K ((y,z),v) = W z*R y*(C z y v.1*(L 0 z v.2*L (-p) y v.2)) := rfl
    simp_rw [h1,integral_const_mul]
    rw [integral_prod_mul (C z y) (fun u : U ↦ L 0 z u*L (-p) y u)]
    rw [← integral_mul_const,← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    rw [hFactor]
    ring
  rw [hLhs,integral_integral_swap (f := fun q v ↦ K (q,v)) hK]
  have hIntegrand : Integrable (fun v : V ↦ ∫ q : Y × Y, K (q,v) ∂(volume : Measure Y).prod volume)
      ((volume : Measure ℝ).prod volume) := hK.integral_prod_right
  rw [integral_prod _ hIntegrand]
  apply integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  apply integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have h2 (q : Y × Y) : K (q,(h,u)) = Complex.exp (p*(h:ℂ))*
      ((B (r+exp h) q.1*R q.1*L (-p) q.1 u)*(B (r+exp h) q.2*W q.2*L 0 q.2 u)) := by
    change W q.2*R q.1*(C q.2 q.1 h*(L 0 q.2 u*L (-p) q.1 u)) = _
    rw [hFactor]
    ring
  simp_rw [h2,integral_const_mul]
  rw [integral_prod_mul (fun y : Y ↦ B (r+exp h) y*R y*L (-p) y u)
    (fun z : Y ↦ B (r+exp h) z*W z*L 0 z u)]
  ring

end HalfSpaceKPZ.Polymer
