module

public import HalfSpaceKPZ.Polymer.WhittakerOddBoundaryAbsolute
public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundaryNorm
public import HalfSpaceKPZ.Polymer.WhittakerBoundaryAbsoluteContraction
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The mixed integral remaining after a right-boundary rank step -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

private theorem norm_GiventalLink_grskWhittaker_le {n : ℕ} (ν : Fin (n+2) → ℂ)
    (x : Fin (n+2) → ℝ) :
    (∫ v : Fin (n+1) → ℝ, ‖whittakerGiventalLink (ν (Fin.last (n+1)))
      (whittakerLogCoordinates x) (whittakerLogCoordinates v)*
        grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -v i)‖) ≤
      ‖grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) (fun i ↦ -x i)‖ := by
  let Y := Fin (n+1) → ℝ
  let ρ (i : Fin (n+2)) : ℂ := ((ν i).re:ℂ)
  let F (v : Y) := whittakerGiventalLink (ν (Fin.last (n+1)))
    (whittakerLogCoordinates x) (whittakerLogCoordinates v)*
      grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -v i)
  let G (v : Y) := whittakerGiventalLink (ρ (Fin.last (n+1)))
    (whittakerLogCoordinates x) (whittakerLogCoordinates v)*
      grskComplexWhittakerIntegral (fun i ↦ ρ i.castSucc) (fun i ↦ -v i)
  have hF : Integrable F := integrable_whittakerGiventalLink_grskComplexWhittakerIntegral ν x
  have hG : Integrable G := integrable_whittakerGiventalLink_grskComplexWhittakerIntegral ρ x
  have hBound (v : Y) : ‖F v‖ ≤ ‖G v‖ := by
    unfold F G ρ
    simp only [norm_mul]
    rw [← ofReal_norm_whittakerGiventalLink,Complex.norm_of_nonneg (norm_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := norm_grskComplexWhittakerIntegral_le_real (fun i ↦ ν i.castSucc) (fun i ↦ -v i)
    rw [← ofReal_norm_grskComplexWhittakerIntegral_real (fun i ↦ (ν i.castSucc).re),Complex.ofReal_re] at h
    exact h
  have hEq (v : Y) : (‖G v‖:ℂ) = G v := by
    unfold G ρ
    rw [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerGiventalLink,Complex.ofReal_re,
      ofReal_norm_grskComplexWhittakerIntegral_real]
  exact (integral_mono hF.norm hG.norm hBound).trans_eq (by
    rw [integral_norm_eq_norm_integral_of_real_nonneg G hEq]
    exact congrArg norm (rank_step_log_integral ρ x))

/-- The mixed right-profile integral after the first terminal contraction
and the GL adjoint Baxter step. -/
@[expose] def whittakerMixedBoundaryRemainder {n : ℕ} (ell : Fin (n+2) → ℂ)
    (b : ℝ) (r : ℝ) : ℂ :=
  ∫ z : Fin (n+1) → ℝ, whittakerTerminalLaplace r (whittakerLogCoordinates z) *
    grskComplexWhittakerIntegral (fun i ↦ -ell i.castSucc-2*(b:ℂ)) (fun i ↦ -z i) *
      ∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel (ell (Fin.last (n+1))+2*(b:ℂ))
        (whittakerLogCoordinates w) (whittakerLogCoordinates z)*whittakerRightBoundaryInner n (2*(b:ℂ)) r w

private theorem integrable_mixedProfile_before_contraction {n : ℕ} (ell : Fin (n+2) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let a := 2*(b:ℂ)
    let ν : Fin (n+2) → ℂ := fun i ↦ -ell i-a
    let X := Fin (n+2) → ℝ
    let Y := Fin (n+1) → ℝ
    Integrable (fun p : X × (Y × Y) ↦
      whittakerTerminalLaplace r (whittakerLogCoordinates p.1) *
        (whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates p.1)
          (whittakerLogCoordinates p.2.1) *
            grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -p.2.1 i)) *
        (whittakerGiventalLink a (whittakerLogCoordinates p.1) (whittakerLogCoordinates p.2.2) *
          whittakerRightBoundaryInner n a r p.2.2))
      ((volume : Measure X).prod ((volume : Measure Y).prod volume)) := by
  intro a ν X Y
  let B (x : X) := whittakerTerminalLaplace r (whittakerLogCoordinates x)
  let V (x : X) (v : Y) :=
    whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
      grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -v i)
  let W (x : X) (w : Y) := whittakerGiventalLink a (whittakerLogCoordinates x)
      (whittakerLogCoordinates w)*whittakerRightBoundaryInner n a r w
  let F (p : X × (Y × Y)) := B p.1*V p.1 p.2.1*W p.1 p.2.2
  change Integrable F _
  have mL (s : ℂ) : Measurable (fun p : X × Y ↦
      whittakerGiventalLink s (whittakerLogCoordinates p.1) (whittakerLogCoordinates p.2)) :=
    (continuous_whittakerGiventalLink_logs s).measurable
  have mΨ : Measurable (fun v : Y ↦ grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -v i)) :=
    (measurable_grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc)).comp (by fun_prop)
  have mH : Measurable (whittakerRightBoundaryInner n a r) := measurable_whittakerRightBoundaryInner n a r
  have mV : Measurable (fun p : X × Y ↦ V p.1 p.2) := (mL (ν (Fin.last (n+1)))).mul (mΨ.comp measurable_snd)
  have mW : Measurable (fun p : X × Y ↦ W p.1 p.2) := (mL a).mul (mH.comp measurable_snd)
  have mB : Measurable B := (continuous_whittakerTerminalLaplace_logs r).measurable
  have mπ : Measurable (fun p : X × (Y × Y) ↦ p.1) := measurable_fst
  have mπV : Measurable (fun p : X × (Y × Y) ↦ (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have mπW : Measurable (fun p : X × (Y × Y) ↦ (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have mB' := mB.comp mπ
  have mV' := mV.comp mπV
  have mW' := mW.comp mπW
  have mF : Measurable F := (mB'.mul mV').mul mW'
  obtain ⟨C,hC,hW⟩ := integrable_norm_GiventalLink_mul_rightBoundaryInner n
    (a := 2*b) (by positivity) hr.le
  have ha : ((2*b:ℝ):ℂ) = a := by unfold a; push_cast; ring
  rw [ha] at hW
  have hV (x : X) : Integrable (V x) := integrable_whittakerGiventalLink_grskComplexWhittakerIntegral ν x
  have hWI (x : X) : Integrable (W x) := by
    have hMap : Measurable (fun y : Y ↦ (x,y)) := measurable_const.prodMk measurable_id
    have hm := mW.comp hMap
    have hm' : AEStronglyMeasurable (W x) volume := hm.aestronglyMeasurable
    have hi : Integrable (fun y : Y ↦ ‖W x y‖) := (hW x).1
    exact hi.mono' hm' (ae_of_all _ fun y ↦ le_rfl)
  let W0 (x : X) := grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -x i)
  let W' (x : X) := grskComplexWhittakerIntegral (fun i ↦ -((ell i).re:ℂ)) (fun i ↦ -x i)
  let M (x : X) := C*(‖B x‖*‖W' x‖*‖W0 x‖)
  have hMaj : Integrable M := by
    have hI := integrable_grskComplexBumpStade_southeast_laplace
      (fun _ : Fin (n+2) ↦ 0) (fun i ↦ ((ell i).re:ℂ))
      (fun _ j ↦ by simpa only [zero_add,Complex.ofReal_re] using hell j) hr
    have hB (x : X) : ‖(exp (-r*exp (-x (Fin.last (n+1)))):ℂ)‖ = ‖B x‖ := by
      simp only [B,whittakerTerminalLaplace,whittakerLogCoordinates,Complex.norm_exp,
        Complex.ofReal_re,div_eq_mul_inv,Real.exp_neg,Complex.norm_of_nonneg (exp_pos _).le]
    have hNeg (x : X) : -x = fun i ↦ -x i := rfl
    have hI' := (Measure.measurePreserving_neg (volume : Measure X)).integrable_comp_of_integrable hI.norm
    have hM : Integrable (fun x : X ↦ ‖B x‖*‖W' x‖*‖W0 x‖) := by
      simpa only [Function.comp_def,norm_mul,neg_zero,W',W0,hNeg,hB] using hI'
    exact hM.const_mul C
  refine (integrable_prod_iff mF.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun x ↦ ((hV x).const_mul (B x)).mul_prod (hWI x)
  · refine hMaj.mono' mF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hInt : (∫ p : Y × Y, ‖F (x,p)‖ ∂(volume : Measure Y).prod volume) =
        ‖B x‖*(∫ v : Y, ‖V x v‖)*(∫ w : Y, ‖W x w‖) := by
      simp only [F,norm_mul]
      rw [integral_prod_mul (fun v : Y ↦ ‖B x‖*‖V x v‖) (fun w : Y ↦ ‖W x w‖),integral_const_mul]
    rw [hInt]
    have hVX := norm_GiventalLink_grskWhittaker_le ν x
    have hShift :
        whittakerLogCharacter a x *
          grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) (fun i ↦ -x i) = W' x := by
      have hν (i : Fin (n+2)) : ((ν i).re:ℂ) = -((ell i).re:ℂ)-a := by
        unfold ν
        rw [← ha]
        simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_sub,Complex.ofReal_neg]
      have hχ : Complex.exp (-a*∑ i : Fin (n+2), ((-x i:ℝ):ℂ)) = whittakerLogCharacter a x := by
        unfold whittakerLogCharacter
        simp only [Complex.ofReal_neg,Finset.sum_neg_distrib,mul_neg,neg_mul,neg_neg,Complex.ofReal_sum]
      -- Move the parameter in the opposite direction of the row character.
      have hh := grskComplexWhittakerIntegral_shift (fun i ↦ ((ν i).re:ℂ)) a (fun i ↦ -x i)
      rw [hχ] at hh
      have hνa : (fun i : Fin (n+2) ↦ ((ν i).re:ℂ)+a) = fun i ↦ -((ell i).re:ℂ) := by
        funext i
        rw [hν]
        ring
      rw [hνa] at hh
      exact hh.symm
    have hScale := congrArg norm hShift
    rw [norm_mul] at hScale
    have hWX := (hW x).2
    calc
      _ ≤ ‖B x‖*‖grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) (fun i ↦ -x i)‖*
          (C*‖whittakerLogCharacter a x‖*‖W0 x‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hVX (norm_nonneg _)) hWX
          (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ = C*(‖B x‖*(‖whittakerLogCharacter a x‖*
          ‖grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) (fun i ↦ -x i)‖)*‖W0 x‖) := by ring
      _ = M x := by rw [hScale]

/-- The right-profile transform splits into a terminal Gamma factor, the
adjoint Baxter eigenvalue on the old parameters, and the mixed integral. -/
theorem whittakerRightTrapezoidTransform_mixedBoundaryReduction {n : ℕ}
    (ell : Fin (n+2) → ℂ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let Y := Fin (n+1) → ℝ
    Integrable (fun q : Y × Y ↦ whittakerTerminalLaplace r (whittakerLogCoordinates q.1) *
      grskComplexWhittakerIntegral (fun i ↦ -ell i.castSucc-2*(b:ℂ)) (fun i ↦ -q.1 i) *
        (whittakerBaxterKernel (ell (Fin.last (n+1))+2*(b:ℂ))
          (whittakerLogCoordinates q.2) (whittakerLogCoordinates q.1)*whittakerRightBoundaryInner n (2*(b:ℂ)) r q.2))
        ((volume : Measure Y).prod volume) ∧
    whittakerRightTrapezoidTransform ell (b:ℂ) r =
      Complex.Gamma (ell (Fin.last (n+1))) *
        Complex.exp (-(ell (Fin.last (n+1)))*(log r:ℂ)) *
        (∏ i : Fin (n+1), Complex.Gamma (ell i.castSucc)) *
          whittakerMixedBoundaryRemainder ell b r := by
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let a := 2*(b:ℂ)
  let e := ell (Fin.last (n+1))
  let p := e+a
  let ν (i : Fin (n+2)) := -ell i-a
  let B {m : ℕ} (z : Fin (m+1) → ℝ) := whittakerTerminalLaplace r (whittakerLogCoordinates z)
  let Q (c : ℂ) (v z : Y) := whittakerBaxterKernel c (whittakerLogCoordinates v) (whittakerLogCoordinates z)
  let L (c : ℂ) (x : X) (v : Y) := whittakerGiventalLink c (whittakerLogCoordinates x) (whittakerLogCoordinates v)
  let W (v : Y) := grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -v i)
  let H := whittakerRightBoundaryInner n a r
  let F (x : X) (u : Y × Y) := B x*(L (-p) x u.1*W u.1)*(L a x u.2*H u.2)
  let G (z : Y) (u : Y × Y) := B z*(Q (-a) u.1 z*W u.1)*(Q p u.2 z*H u.2)
  let c := Complex.Gamma e*Complex.exp (-e*(log r:ℂ))
  let c₀ := Real.Gamma e.re*exp (-e.re*log r)
  let g := ∏ i : Fin (n+1), Complex.Gamma (ell i.castSucc)
  have he : 0 < e.re := hell _
  have hpq : (-p+a).re < 0 := by
    have h : -p+a = -e := by unfold p; ring
    rw [h,Complex.neg_re]
    exact neg_lt_zero.mpr he
  have hLower : 0 < (-a+p).re := by
    have h : -a+p = e := by unfold p; ring
    rwa [h]
  have hc₀ : 0 < c₀ := mul_pos (Real.Gamma_pos_of_pos he) (exp_pos _)
  have hF : Integrable (Function.uncurry F) ((volume : Measure X).prod ((volume : Measure Y).prod volume)) := by
    have hh := integrable_mixedProfile_before_contraction ell hb hr hell
    have hLast : ν (Fin.last (n+1)) = -p := by unfold ν p e; ring
    change Integrable (fun q : X × (Y × Y) ↦ B q.1 *
      (L (-p) q.1 q.2.1 * W q.2.1) * (L a q.1 q.2.2 * H q.2.2)) _
    simpa only [B,L,W,H,hLast,a,ν] using hh
  have hAbs (u : Y × Y) : (∫ x : X, ‖F x u‖) = c₀*(∫ z : Y, ‖G z u‖) := by
    have h := integral_norm_whittakerGiventalLinks_terminalLaplace (-p) a hpq hr u.1 u.2
    have heq : -p+a = -e := by unfold p; ring
    simp only [heq,Complex.neg_re,neg_neg] at h
    have hL (x : X) : ‖F x u‖ =
        ‖B x*L (-p) x u.1*L a x u.2‖*(‖W u.1‖*‖H u.2‖) := by
      simp only [F,norm_mul]
      ring
    have hR (z : Y) : ‖G z u‖ =
        ‖B z*Q (-a) u.1 z*Q p u.2 z‖*(‖W u.1‖*‖H u.2‖) := by
      simp only [G,norm_mul]
      ring
    simp_rw [hL,hR,integral_mul_const]
    have h' : (∫ x : X, ‖B x*L (-p) x u.1*L a x u.2‖) =
        c₀*(∫ z : Y, ‖B z*Q (-a) u.1 z*Q p u.2 z‖) := by
      simpa only [B,L,Q,c₀,neg_neg,neg_mul] using h
    rw [h']
    ring
  have hEq (u : Y × Y) : (∫ x : X, F x u) = c*(∫ z : Y, G z u) := by
    have h := integral_whittakerGiventalLinks_terminalLaplace (n := n) (-p) a hpq hr
      (whittakerLogCoordinates u.1) (whittakerLogCoordinates u.2) (fun _ ↦ exp_pos _) (fun _ ↦ exp_pos _)
    have hL (x : X) : F x u = (B x*L (-p) x u.1*L a x u.2)*(W u.1*H u.2) := by
      unfold F
      ring
    have hR (z : Y) : G z u = (B z*Q (-a) u.1 z*Q p u.2 z)*(W u.1*H u.2) := by
      unfold G
      ring
    simp_rw [hL,hR,integral_mul_const]
    have heq : -p+a = -e := by unfold p; ring
    have h' : (∫ x : X, B x*L (-p) x u.1*L a x u.2) =
        c*(∫ z : Y, B z*Q (-a) u.1 z*Q p u.2 z) := by
      rw [heq,neg_neg] at h
      change (∫ x : Fin (n+2) → ℝ, Complex.exp ((-r/exp (x (Fin.last (n+1))):ℝ):ℂ) *
        whittakerGiventalLink (-p) (fun i ↦ exp (x i)) (whittakerLogCoordinates u.1) *
        whittakerGiventalLink a (fun i ↦ exp (x i)) (whittakerLogCoordinates u.2)) =
        Complex.Gamma e * Complex.exp (-e*(log r:ℂ)) *
          ∫ z : Fin (n+1) → ℝ, Complex.exp ((-r/exp (z (Fin.last n)):ℝ):ℂ) *
            whittakerBaxterKernel (-a) (whittakerLogCoordinates u.1) (fun i ↦ exp (z i)) *
            whittakerBaxterKernel p (whittakerLogCoordinates u.2) (fun i ↦ exp (z i))
      simpa only [neg_neg] using h
    rw [h']
    ring
  have mG : Measurable (Function.uncurry G) := by
    have mB : Measurable (B (m := n)) := (continuous_whittakerTerminalLaplace_logs r).measurable
    have mW : Measurable W := (measurable_grskComplexWhittakerIntegral _).comp (by fun_prop)
    have mH : Measurable H := measurable_whittakerRightBoundaryInner n a r
    have mQ (s : ℂ) : Measurable (fun p : Y × Y ↦ Q s p.1 p.2) :=
      (continuous_whittakerBaxterKernel_logs s).measurable
    change Measurable (fun v : Y × (Y × Y) ↦ B v.1 * (Q (-a) v.2.1 v.1*W v.2.1) *
      (Q p v.2.2 v.1*H v.2.2))
    exact ((mB.comp measurable_fst).mul
      (((mQ (-a)).comp (measurable_snd.fst.prodMk measurable_fst)).mul (mW.comp measurable_snd.fst))).mul
      (((mQ p).comp (measurable_snd.snd.prodMk measurable_fst)).mul (mH.comp measurable_snd.snd))
  have hG : Integrable (Function.uncurry G) ((volume : Measure Y).prod ((volume : Measure Y).prod volume)) := by
    apply integrable_swap_iff.mp
    refine (integrable_prod_iff (mG.comp measurable_swap).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun u ↦ ?_
      have hi := integrable_whittakerBaxterKernel_shared_output_terminal (-a) p hLower u.1 u.2 hr.le
      have hR (z : Y) : G z u = (B z*Q (-a) u.1 z*Q p u.2 z)*(W u.1*H u.2) := by
        unfold G
        ring
      change Integrable (fun z : Y ↦ G z u)
      simp_rw [hR]
      exact hi.mul_const _
    · have hi : Integrable (fun u : Y × Y ↦ ∫ x : X, ‖F x u‖) := hF.swap.norm.integral_prod_left
      simp_rw [hAbs] at hi
      have hi' := hi.const_mul c₀⁻¹
      change Integrable (fun u : Y × Y ↦ ∫ z : Y, ‖G z u‖)
      simpa only [← mul_assoc,inv_mul_cancel₀ hc₀.ne',one_mul] using hi'
  have hFirst (x : X) : (∫ u : Y × Y, F x u ∂(volume : Measure Y).prod volume) =
      grskComplexWhittakerIntegral ν (fun i ↦ -x i)*whittakerRightTrapezoidProfile (n+1) a r x := by
    have hProd (u : Y × Y) : F x u = B x*((L (-p) x u.1*W u.1)*(L a x u.2*H u.2)) := by
      unfold F
      ring
    simp_rw [hProd,integral_const_mul]
    rw [integral_prod_mul (fun v : Y ↦ L (-p) x v*W v) (fun w : Y ↦ L a x w*H w)]
    have hV : (∫ v : Y, L (-p) x v*W v) = grskComplexWhittakerIntegral ν (fun i ↦ -x i) := by
      have hLast : ν (Fin.last (n+1)) = -p := by unfold ν p e; ring
      simpa only [L,W,hLast] using rank_step_log_integral ν x
    rw [hV]
    change B x*(grskComplexWhittakerIntegral ν (fun i ↦ -x i)*
      ∫ w : Y, L a x w*H w) =
        grskComplexWhittakerIntegral ν (fun i ↦ -x i)*(B x*∫ w : Y, L a x w*H w)
    ring
  have hTransition :
      (∫ x : X, ∫ u : Y × Y, F x u ∂(volume : Measure Y).prod volume) =
        c*(∫ z : Y, ∫ u : Y × Y, G z u ∂(volume : Measure Y).prod volume) := by
    rw [integral_integral_swap hF,integral_integral_swap hG]
    simp_rw [hEq,integral_const_mul]
  have hFiber (z w : Y) : (∫ v : Y, G z (v,w)) =
      g*(B z*W z*(Q p w z*H w)) := by
    have hh := (integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n
      (-a) (fun i ↦ ν i.castSucc)
      (fun i ↦ by
        have heq : -a-ν i.castSucc = ell i.castSucc := by unfold ν; ring
        rw [heq]
        exact hell i.castSucc) z).2
    have hEig : (∫ v : Y, Q (-a) v z*W v) = g*W z := by
      have heq (i : Fin (n+1)) : -a-ν i.castSucc = ell i.castSucc := by unfold ν; ring
      simpa only [Q,W,g,heq] using hh
    change (∫ v : Y, B z*(Q (-a) v z*W v)*(Q p w z*H w)) = _
    rw [integral_mul_const,integral_const_mul,hEig]
    ring
  have hMixed : Integrable (fun q : Y × Y ↦ B q.1*W q.1*(Q p q.2 q.1*H q.2))
      ((volume : Measure Y).prod volume) := by
    have hSwap : MeasurePreserving (Prod.swap : Y × Y → Y × Y) (volume.prod volume)
        ((volume : Measure Y).prod volume) := Measure.measurePreserving_swap
    have hAssoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (Y × Y) × Y ≃ᵐ Y × (Y × Y))
        (((volume : Measure Y).prod volume).prod volume) (volume.prod (volume.prod volume)) :=
      measurePreserving_prodAssoc _ _ _
    have hComp := hAssoc.integrable_comp_of_integrable
      (((MeasurePreserving.id (volume : Measure Y)).prod hSwap).integrable_comp_of_integrable hG)
    have hI : Integrable (fun q : Y × Y ↦ ∫ v : Y, G q.1 (v,q.2))
        ((volume : Measure Y).prod volume) := hComp.integral_prod_left
    have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero_of_re_pos (hell i.castSucc)
    simp_rw [hFiber] at hI
    simpa only [← mul_assoc,inv_mul_cancel₀ hg,one_mul] using hI.const_mul g⁻¹
  have hLast :
      (∫ z : Y, ∫ u : Y × Y, G z u ∂(volume : Measure Y).prod volume) =
        g*whittakerMixedBoundaryRemainder ell b r := by
    have hAE : ∀ᵐ z : Y, Integrable (fun u : Y × Y ↦ G z u) ((volume : Measure Y).prod volume) :=
      hG.prod_right_ae
    unfold whittakerMixedBoundaryRemainder
    change (∫ z : Y, ∫ u : Y × Y, G z u ∂(volume : Measure Y).prod volume) =
      g*∫ z : Y, B z*W z*(∫ w : Y, Q p w z*H w)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hAE] with z hz
    rw [integral_prod_symm _ hz]
    simp_rw [hFiber,mul_assoc,integral_const_mul]
  have hT : whittakerRightTrapezoidTransform ell (b:ℂ) r =
      ∫ x : X, ∫ u : Y × Y, F x u ∂(volume : Measure Y).prod volume := by
    simp_rw [hFirst]
    rfl
  refine ⟨hMixed,?_⟩
  rw [hT,hTransition,hLast]
  change c*(g*whittakerMixedBoundaryRemainder ell b r) = c*g*whittakerMixedBoundaryRemainder ell b r
  ring

/-- Exact evaluation of the first contraction with the mixed integral retained. -/
theorem whittakerRightTrapezoidTransform_eq_mixedBoundaryRemainder {n : ℕ}
    (ell : Fin (n+2) → ℂ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    whittakerRightTrapezoidTransform ell (b:ℂ) r =
      Complex.Gamma (ell (Fin.last (n+1))) *
        Complex.exp (-(ell (Fin.last (n+1)))*(log r:ℂ)) *
        (∏ i : Fin (n+1), Complex.Gamma (ell i.castSucc)) *
          whittakerMixedBoundaryRemainder ell b r :=
  (whittakerRightTrapezoidTransform_mixedBoundaryReduction ell hb hr hell).2

end HalfSpaceKPZ.Polymer
