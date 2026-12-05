module

public import HalfSpaceKPZ.Polymer.WhittakerTerminalBranching

/-! # The common-rate right leg in arbitrary width -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

/-- A terminal Baxter pair can be integrated against the inner right
boundary profile in any width. -/
theorem integrable_whittakerTerminalBaxter_rightBoundaryInner (n : ℕ) (p : ℂ)
    {a s r : ℝ} (ha : 0 < a) (hs : 0 < s) (hr : 0 ≤ r) (hp : a < p.re)
    (u : Fin (n+1) → ℝ) :
    Integrable (fun q : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦
      whittakerTerminalLaplace s (whittakerLogCoordinates q.1)*
        whittakerBaxterKernel (-(a:ℂ)) (whittakerLogCoordinates u) (whittakerLogCoordinates q.1)*
        (whittakerBaxterKernel p (whittakerLogCoordinates q.2) (whittakerLogCoordinates q.1)*
          whittakerRightBoundaryInner n (a:ℂ) r q.2)) (volume.prod volume) := by
  let Y := Fin (n+1) → ℝ
  let ν (i : Fin (n+1)) := (a:ℂ)
  let P (z : Y) := grskComplexWhittakerIntegral ν (fun i ↦ -z i)
  let B (z : Y) := whittakerTerminalLaplace s (whittakerLogCoordinates z)
  let Q (k : ℂ) (v z : Y) := whittakerBaxterKernel k (whittakerLogCoordinates v) (whittakerLogCoordinates z)
  let H := whittakerRightBoundaryInner n (a:ℂ) r
  let F (q : Y × Y) := B q.1*Q (-(a:ℂ)) u q.1*(Q p q.2 q.1*H q.2)
  let g := ∏ i : Fin (n+1), Real.Gamma (p.re-(ν i).re)
  obtain ⟨C,hC,hH⟩ := exists_norm_whittakerRightBoundaryInner_le n ha hr
  have hP (v : Y) : ‖H v‖ ≤ C*‖P v‖ := by
    have hh := grskComplexWhittakerIntegral_shift (fun _ : Fin (n+1) ↦ (0:ℂ)) (a:ℂ) (fun i ↦ -v i)
    simp only [zero_add,Complex.ofReal_neg,Finset.sum_neg_distrib,mul_neg,neg_mul,neg_neg] at hh
    have hχ : Complex.exp ((a:ℂ)*∑ i : Fin (n+1), (v i:ℂ)) = whittakerLogCharacter (a:ℂ) v := by
      rw [← Complex.ofReal_sum]; rfl
    rw [hχ] at hh
    have hN := congrArg norm hh
    rw [norm_mul] at hN
    change ‖P v‖ = _ at hN
    rw [hN,← mul_assoc]
    exact hH v
  have hStrip (i : Fin (n+1)) : 0 < p.re - (ν i).re := by simpa only [ν,Complex.ofReal_re] using sub_pos.mpr hp
  have hAdj (z : Y) := (integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n p ν
    (by simpa only [Complex.sub_re] using hStrip) z).1
  have hQnorm (v z : Y) : ‖Q p v z‖ = ‖Q (p.re:ℂ) v z‖ := by
    have hh := congrArg norm (ofReal_norm_whittakerBaxterKernel p v z)
    simpa only [Complex.norm_of_nonneg (norm_nonneg _)] using hh
  have hN (z : Y) : (∫ v : Y, ‖Q p v z*P v‖) ≤ g*‖P z‖ := by
    have hh := integral_whittakerAdjointBaxter_norm_le p.re ν hStrip z
    change (∫ v : Y, ‖Q (p.re:ℂ) v z*P v‖) ≤ g*‖P z‖ at hh
    simp_rw [norm_mul,hQnorm]
    simpa only [norm_mul] using hh
  have mH : Measurable H := measurable_whittakerRightBoundaryInner n (a:ℂ) r
  have mB : Measurable B := (continuous_whittakerTerminalLaplace_logs s).measurable
  have mQ (k : ℂ) : Measurable (fun q : Y × Y ↦ Q k q.1 q.2) := (continuous_whittakerBaxterKernel_logs k).measurable
  have mMap₁ : Measurable (fun q : Y × Y ↦ (u,q.1)) := measurable_const.prodMk measurable_fst
  have mMap₂ : Measurable (Prod.swap : Y × Y → Y × Y) := measurable_swap
  have mMap₃ : Measurable (Prod.fst : Y × Y → Y) := measurable_fst
  have mMap₄ : Measurable (Prod.snd : Y × Y → Y) := measurable_snd
  have mQ₁ := (mQ (-(a:ℂ))).comp mMap₁
  have mQ₂ := (mQ p).comp mMap₂
  have mB' := mB.comp mMap₃
  have mH' := mH.comp mMap₄
  have mF : Measurable F := (mB'.mul mQ₁).mul (mQ₂.mul mH')
  have hPoint (z v : Y) : ‖F (z,v)‖ ≤ (C*‖B z*Q (-(a:ℂ)) u z‖)*‖Q p v z*P v‖ := by
    simp only [F,norm_mul]
    have hh := mul_le_mul_of_nonneg_left (hP v) (norm_nonneg (Q p v z))
    have hj := mul_le_mul_of_nonneg_left hh (mul_nonneg (norm_nonneg (B z)) (norm_nonneg (Q (-(a:ℂ)) u z)))
    simpa only [mul_assoc,mul_left_comm] using hj
  have hBound (z : Y) : (∫ v : Y, ‖F (z,v)‖) ≤ C*g*‖B z*Q (-(a:ℂ)) u z*P z‖ := by
    have hM : Measurable (fun v : Y ↦ (z,v)) := measurable_const.prodMk measurable_id
    have mFz : AEStronglyMeasurable (fun v : Y ↦ F (z,v)) volume := (mF.comp hM).aestronglyMeasurable
    have hI : Integrable (fun v : Y ↦ (C*‖B z*Q (-(a:ℂ)) u z‖)*‖Q p v z*P v‖) :=
      (hAdj z).norm.const_mul _
    have hi := hI.mono' mFz (ae_of_all _ (hPoint z))
    have hG := integral_mono hi.norm hI (hPoint z)
    rw [integral_const_mul] at hG
    have hNonneg : 0 ≤ C*‖B z*Q (-(a:ℂ)) u z‖ := mul_nonneg hC (norm_nonneg _)
    calc
      _ ≤ (C*‖B z*Q (-(a:ℂ)) u z‖)*(g*‖P z‖) := hG.trans (mul_le_mul_of_nonneg_left (hN z) hNonneg)
      _ = _ := by rw [norm_mul (B z*Q (-(a:ℂ)) u z)]; ring
  have hI : Integrable (fun z : Y ↦ C*g*‖B z*Q (-(a:ℂ)) u z*P z‖) :=
    (integrable_whittakerTerminalBaxter_grskWhittaker (-(a:ℂ)) ν hs u).norm.const_mul _
  change Integrable F ((volume : Measure Y).prod volume)
  refine (integrable_prod_iff mF.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine ae_of_all _ fun z ↦ ?_
    have hM : Measurable (fun v : Y ↦ (z,v)) := measurable_const.prodMk measurable_id
    exact ((hAdj z).norm.const_mul (C*‖B z*Q (-(a:ℂ)) u z‖)).mono'
      (mF.comp hM).aestronglyMeasurable (ae_of_all _ (hPoint z))
  · refine hI.mono' mF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hBound z

/-- The common-rate right leg becomes an adjoint Baxter operator on the
profile with its top terminal potential removed. -/
theorem integral_whittakerTerminalGivental_rightBoundary {n : ℕ} (p : ℂ)
    {a s r : ℝ} (ha : 0 < a) (hs : 0 < s) (hr : 0 ≤ r) (hp : a < p.re) (u : Fin (n+1) → ℝ) :
    let z := Fin.snoc (α := fun _ ↦ ℝ) u (log s)
    let H := whittakerRightBoundaryInner n (a:ℂ) r
    (∫ x : Fin (n+2) → ℝ, whittakerTerminalLaplace s (whittakerLogCoordinates x)*
      whittakerGiventalLink (-p) (whittakerLogCoordinates x) (whittakerLogCoordinates u)*
        (∫ v : Fin (n+1) → ℝ, whittakerGiventalLink (a:ℂ) (whittakerLogCoordinates x)
          (whittakerLogCoordinates v)*H v)) =
      Complex.exp (-p*(log s:ℂ)) * ∫ y : Fin (n+2) → ℝ,
        whittakerBaxterKernel p (whittakerLogCoordinates y) (whittakerLogCoordinates z)*
        (∫ v : Fin (n+1) → ℝ, whittakerGiventalLink (a:ℂ) (whittakerLogCoordinates y)
          (whittakerLogCoordinates v)*H v) := by
  intro z H
  let Y := Fin (n+1) → ℝ
  let X := Fin (n+2) → ℝ
  let T {d : ℕ} (x : Fin d → ℝ) := whittakerLogCoordinates x
  let B {d : ℕ} (x : Fin (d+1) → ℝ) := whittakerTerminalLaplace s (T x)
  let L (k : ℂ) (x : X) (v : Y) := whittakerGiventalLink k (T x) (T v)
  let Q {d : ℕ} (k : ℂ) (x y : Fin d → ℝ) := whittakerBaxterKernel k (T x) (T y)
  let e := p-(a:ℂ)
  let c := Real.Gamma (p.re-a)*exp (a*log s)
  let c' := Complex.Gamma e*Complex.exp ((a:ℂ)*(log s:ℂ))
  let F (q : Y × Y) := B q.1*Q (-(a:ℂ)) u q.1*Q p q.2 q.1
  let G (q : X × Y) := Q p q.1 z*L a q.1 q.2
  have he : 0 < e.re := by unfold e; simp only [Complex.sub_re,Complex.ofReal_re]; linarith
  have hc : 0 < c := mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hp)) (exp_pos _)
  have hAbsorb (w : Y) : B w*Q (-(a:ℂ)) u w = Complex.exp (-(a:ℂ)*(log s:ℂ))*L a z w := by
    simpa only [neg_neg] using whittakerBaxter_absorb_terminal (-(a:ℂ)) hs u w
  have hAbsorb' (w : Y) : L a z w = Complex.exp ((a:ℂ)*(log s:ℂ))*(B w*Q (-(a:ℂ)) u w) := by
    rw [hAbsorb,← mul_assoc,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_mul]
  have hAbs (v : Y) : (∫ y : X, ‖G (y,v)‖) = c*(∫ w : Y, ‖F (w,v)‖) := by
    have h := integral_whittakerBaxter_adjoint_mul_GiventalLink (p.re:ℂ) (a:ℂ)
      (by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr hp) z v
    have hL (y : X) : (‖G (y,v)‖:ℂ) = Q (p.re:ℂ) y z*L a y v := by
      change (‖Q p y z*L a y v‖:ℂ) = _
      have hQ' : (‖Q p y z‖:ℂ) = Q (p.re:ℂ) y z := ofReal_norm_whittakerBaxterKernel p y z
      have hL' : (‖L a y v‖:ℂ) = L a y v := by
        simpa only [Complex.ofReal_re] using ofReal_norm_whittakerGiventalLink (a:ℂ) y v
      rw [norm_mul,Complex.ofReal_mul,hQ',hL']
    have hR (w : Y) : (‖F (w,v)‖:ℂ) = B w*Q (-(a:ℂ)) u w*Q (p.re:ℂ) v w := by
      change (‖B w*Q (-(a:ℂ)) u w*Q p v w‖:ℂ) = _
      have hB' : (‖B w‖:ℂ) = B w := ofReal_norm_whittakerTerminalLaplace s w
      have hQ₁' : (‖Q (-(a:ℂ)) u w‖:ℂ) = Q (-(a:ℂ)) u w := by
        simpa only [Complex.neg_re,Complex.ofReal_re,Complex.ofReal_neg] using
          ofReal_norm_whittakerBaxterKernel (-(a:ℂ)) u w
      have hQ₂' : (‖Q p v w‖:ℂ) = Q (p.re:ℂ) v w := ofReal_norm_whittakerBaxterKernel p v w
      rw [norm_mul,norm_mul,Complex.ofReal_mul,Complex.ofReal_mul,hB',hQ₁',hQ₂']
    have hRight (w : Y) : L a z w*Q (p.re:ℂ) v w =
        Complex.exp ((a:ℂ)*(log s:ℂ))*(‖F (w,v)‖:ℂ) := by rw [hAbsorb',hR,mul_assoc]
    change (∫ y : X, Q (p.re:ℂ) y z*L a y v) =
      Complex.Gamma ((p.re:ℂ)-(a:ℂ))*(∫ w : Y, L a z w*Q (p.re:ℂ) v w) at h
    simp_rw [← hL,hRight,integral_const_mul,integral_complex_ofReal] at h
    apply Complex.ofReal_injective
    simpa only [c,Complex.ofReal_mul,Complex.ofReal_exp,Complex.Gamma_ofReal,
      ← Complex.ofReal_sub,mul_assoc] using h
  have hExact (v : Y) : (∫ y : X, G (y,v)) = c'*(∫ w : Y, F (w,v)) := by
    have h := integral_whittakerBaxter_adjoint_mul_GiventalLink p (a:ℂ) he z v
    change (∫ y : X, G (y,v)) = Complex.Gamma e*(∫ w : Y, L a z w*Q p v w) at h
    simp_rw [hAbsorb',mul_assoc,integral_const_mul] at h
    simpa only [F,c',mul_assoc] using h
  have hSmall := integrable_whittakerTerminalBaxter_rightBoundaryInner n p ha hs hr hp u
  have hSmall' : Integrable (fun t : Y × Y ↦ F t*H t.2) ((volume : Measure Y).prod volume) := by
    have hF (t : Y × Y) : F t*H t.2 = B t.1*Q (-(a:ℂ)) u t.1*(Q p t.2 t.1*H t.2) := by unfold F; ring
    simp_rw [hF]
    exact hSmall
  have mG : Measurable G := by
    have mQ₂ : Continuous (fun t : X × X ↦ Q p t.1 t.2) := continuous_whittakerBaxterKernel_logs p
    have mArg : Continuous (fun y : X ↦ (y,z)) := continuous_id.prodMk continuous_const
    have mQ := mQ₂.comp mArg
    have mL : Continuous (fun t : X × Y ↦ L a t.1 t.2) := continuous_whittakerGiventalLink_logs (a:ℂ)
    have mMap : Measurable (Prod.fst : X × Y → X) := measurable_fst
    have mQ' := mQ.measurable.comp mMap
    exact mQ'.mul mL.measurable
  have mH : Measurable H := measurable_whittakerRightBoundaryInner n (a:ℂ) r
  have hBig : Integrable (fun t : X × Y ↦ G t*H t.2) ((volume : Measure X).prod volume) := by
    have mMap : Measurable (Prod.snd : X × Y → Y) := measurable_snd
    have mH' := mH.comp mMap
    have mK : Measurable (fun t : X × Y ↦ G t*H t.2) := mG.mul mH'
    apply integrable_swap_iff.mp
    refine (integrable_prod_iff (mK.comp measurable_swap).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun v ↦ ?_
      have hGmeas : Measurable (fun y : X ↦ G (y,v)) := by
        have mMap : Measurable (fun y : X ↦ (y,v)) := measurable_id.prodMk measurable_const
        exact mG.comp mMap
      have hF : Integrable (fun w : Y ↦ F (w,v)) :=
        integrable_whittakerBaxterKernel_shared_output_terminal (-(a:ℂ)) p
          (by simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re]; linarith) u v hs.le
      have hFpos : 0 < (∫ w : Y, ‖F (w,v)‖) := by
        apply (integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hF.norm).mpr
        have hS : Function.support (fun w : Y ↦ ‖F (w,v)‖) = Set.univ := by
          apply Set.eq_univ_of_forall
          intro w
          rw [Function.mem_support,norm_ne_zero_iff]
          unfold F B Q whittakerTerminalLaplace whittakerBaxterKernel
          exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
        rw [hS]
        exact Measure.measure_univ_pos.mpr (NeZero.ne _)
      have hGv : Integrable (fun y : X ↦ G (y,v)) := by
        by_contra h
        have hNot : ¬ Integrable (fun y : X ↦ ‖G (y,v)‖) := fun hi ↦
          (integrable_norm_iff hGmeas.aestronglyMeasurable).mp hi |> h
        have h0 := integral_undef hNot
        rw [hAbs] at h0
        exact (mul_pos hc hFpos).ne' h0
      change Integrable (fun y : X ↦ G (y,v)*H v)
      exact hGv.mul_const _
    · have hN (v : Y) : (∫ y : X, ‖G (y,v)*H v‖) = c*(∫ w : Y, ‖F (w,v)*H v‖) := by
        simp_rw [norm_mul,integral_mul_const]
        rw [hAbs]
        ring
      have h := hSmall'.swap.norm.integral_prod_left.const_mul c
      exact h.congr (ae_of_all _ fun v ↦ (hN v).symm)
  have hSwap : (∫ y : X, ∫ v : Y, G (y,v)*H v) = c'*(∫ w : Y, ∫ v : Y, F (w,v)*H v) := by
    rw [integral_integral_swap (f := fun y v ↦ G (y,v)*H v) hBig,
      integral_integral_swap (f := fun w v ↦ F (w,v)*H v) hSmall',← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    rw [integral_mul_const,integral_mul_const,hExact]
    ring
  have h := integral_whittakerGivental_terminal_compose (-p) (a:ℂ)
    (by simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re]; linarith) hs u mH
    (by simpa only [neg_neg] using hSmall)
  have hArg : -p+(a:ℂ) = -e := by unfold e; ring
  rw [hArg,neg_neg,neg_neg] at h
  change (∫ x : X, B x*L (-p) x u*(∫ v : Y, L a x v*H v)) = _
  rw [h]
  change Complex.Gamma e*Complex.exp (-e*(log s:ℂ))*(∫ w : Y, B w*Q (-(a:ℂ)) u w*
    (∫ v : Y, Q p v w*H v)) =
    Complex.exp (-p*(log s:ℂ))*(∫ y : X, Q p y z*(∫ v : Y, L a y v*H v))
  simp_rw [← integral_const_mul]
  have h₁ (w : Y) (v : Y) : B w*Q (-(a:ℂ)) u w*(Q p v w*H v) = F (w,v)*H v := by unfold F; ring
  have h₂ (y : X) (v : Y) : Q p y z*(L a y v*H v) = G (y,v)*H v := by unfold G; ring
  -- Move the constant characters outside the rank integrals.
  simp_rw [h₁,h₂,integral_const_mul]
  rw [hSwap]
  have hE : Complex.exp (-p*(log s:ℂ))*Complex.exp ((a:ℂ)*(log s:ℂ)) = Complex.exp (-e*(log s:ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    unfold e
    ring
  unfold c'
  rw [← hE]
  ring

end HalfSpaceKPZ.Polymer
