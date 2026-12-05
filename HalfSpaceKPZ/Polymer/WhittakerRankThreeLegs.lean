module

public import HalfSpaceKPZ.Polymer.WhittakerTerminalComposition
public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundaryRate
import HalfSpaceKPZ.Polymer.WhittakerPlancherelRankOne
import Mathlib.MeasureTheory.Integral.Pi

/-! # The two terminal contractions inside the width-three pairing -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

private theorem integrable_whittakerMellinEdge_twoSided {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (s : ℂ) : Integrable (whittakerMellinEdge A B s) := by
  let d := |s.re| + 1
  let G (x : ℝ) := ‖complexScaledLogInverseGammaWeight (d:ℂ) A (-x)‖
  let H (x : ℝ) := ‖complexScaledLogInverseGammaWeight (d:ℂ) B x‖
  have hd : 0 < ((d:ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have hG : Integrable G := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
    (integrable_complexScaledLogInverseGammaWeight hd hA)).norm
  have hH : Integrable H := (integrable_complexScaledLogInverseGammaWeight hd hB).norm
  have hM : Continuous (whittakerMellinEdge A B s) := by unfold whittakerMellinEdge; fun_prop
  refine (hG.add hH).mono' hM.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖whittakerMellinEdge A B s x‖ ≤ G x+H x
  have hGx : G x = exp (d*x-A*exp x) := by
    simp only [G,complexScaledLogInverseGammaWeight,Complex.norm_exp,Complex.sub_re,Complex.neg_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,neg_neg,mul_zero,sub_zero]
    congr 1
    ring
  have hHx : H x = exp (-d*x-B*exp (-x)) := by
    simp only [H,complexScaledLogInverseGammaWeight,Complex.norm_exp,Complex.sub_re,Complex.mul_re,
      Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring_nf
  simp only [whittakerMellinEdge,Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  by_cases hx : 0 ≤ x
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    rw [hGx,exp_le_exp]
    have hh : s.re ≤ d := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    linarith [mul_le_mul_of_nonneg_right hh hx, mul_nonneg hB.le (exp_pos (-x)).le]
  · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
    rw [hHx,exp_le_exp]
    have hh : -d ≤ s.re := by
      have h := neg_le_abs s.re
      unfold d
      linarith
    linarith [mul_le_mul_of_nonpos_right hh (le_of_not_ge hx),mul_nonneg hA.le (exp_pos x).le]

private theorem integrable_terminal_baxter_rankOne (p q : ℂ) {r : ℝ} (hr : 0 < r) (u : Fin 1 → ℝ) :
    Integrable (fun z : Fin 1 → ℝ ↦ whittakerTerminalLaplace r (whittakerLogCoordinates z) *
      whittakerBaxterKernel p (whittakerLogCoordinates u) (whittakerLogCoordinates z) *
        grskComplexWhittakerIntegral (fun _ ↦ q) (fun i ↦ -z i)) := by
  let f := whittakerMellinEdge (exp (-u 0)) r (p+q)
  let c := Complex.exp (-p*(u 0:ℂ))
  have hF (z : Fin 1 → ℝ) : whittakerTerminalLaplace r (whittakerLogCoordinates z) *
      whittakerBaxterKernel p (whittakerLogCoordinates u) (whittakerLogCoordinates z) *
        grskComplexWhittakerIntegral (fun _ ↦ q) (fun i ↦ -z i) = c*f (z 0) := by
    simp only [whittakerTerminalLaplace,whittakerLogCoordinates,whittakerBaxterKernel,Real.log_exp,
      Fin.sum_univ_one,Fin.val_zero,ite_true,add_zero,grskComplexWhittakerIntegral_rankOne,
      f,c,whittakerMellinEdge,← Complex.exp_add,div_eq_mul_inv,← exp_neg]
    congr 1
    push_cast
    ring
  simp_rw [hF]
  have hI : Integrable f := integrable_whittakerMellinEdge_twoSided (exp_pos _) hr _
  have hX : Integrable (fun z : Fin 1 → ℝ ↦ f (z 0)) := by
    simpa only [Fin.prod_univ_one,volume_pi] using Integrable.fintype_prod (fun _ : Fin 1 ↦ hI)
  exact hX.const_mul _

private theorem integral_norm_adjoint_baxter_rankOne {p : ℂ} {q : ℝ}
    (hp : 0 < p.re-q) (z : Fin 1 → ℝ) :
    let f (v : Fin 1 → ℝ) := whittakerBaxterKernel p (whittakerLogCoordinates v) (whittakerLogCoordinates z)*
      grskComplexWhittakerIntegral (fun _ ↦ (q:ℂ)) (fun i ↦ -v i)
    Integrable f ∧ (∫ v : Fin 1 → ℝ, ‖f v‖) =
      Real.Gamma (p.re-q)*‖grskComplexWhittakerIntegral (fun _ ↦ (q:ℂ)) (fun i ↦ -z i)‖ := by
  intro f
  let W (x : Fin 1 → ℝ) := grskComplexWhittakerIntegral (fun _ ↦ (q:ℂ)) (fun i ↦ -x i)
  let F (v : Fin 1 → ℝ) := whittakerBaxterKernel (p.re:ℂ) (whittakerLogCoordinates v) (whittakerLogCoordinates z)*W v
  have h (v : Fin 1 → ℝ) : (‖f v‖:ℂ) = F v := by
    simp only [f,F,W,norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerBaxterKernel,
      ofReal_norm_grskComplexWhittakerIntegral_real]
  have hf := integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral 0 p (fun _ ↦ (q:ℂ))
    (fun _ ↦ by simpa only [Complex.sub_re,Complex.ofReal_re] using hp) z
  have hI := integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral 0 (p.re:ℂ) (fun _ ↦ (q:ℂ))
    (fun _ ↦ by simpa only [Complex.sub_re,Complex.ofReal_re] using hp) z
  refine ⟨hf.1,?_⟩
  have hNorm : (∫ v : Fin 1 → ℝ, (‖f v‖:ℂ)) = ∫ v : Fin 1 → ℝ, F v := by simp_rw [h]
  rw [integral_complex_ofReal] at hNorm
  have hEq : (∫ v : Fin 1 → ℝ, F v) = ((Real.Gamma (p.re-q)):ℂ)*W z := by
    have hh := hI.2
    rw [Fin.prod_univ_one (fun _ : Fin (0+1) ↦ Complex.Gamma ((p.re:ℂ)-(q:ℂ))),
      ← Complex.ofReal_sub,Complex.Gamma_ofReal] at hh
    exact hh
  rw [hEq] at hNorm
  have hR := congrArg norm hNorm
  simpa only [Complex.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),norm_mul,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hp).le] using hR

private theorem integrable_terminal_baxter_with_character_rankOne (p k : ℂ) {q r D : ℝ}
    (hp : 0 < k.re-q) (hr : 0 < r) (u : Fin 1 → ℝ)
    {P : (Fin 1 → ℝ) → ℂ} (mP : Measurable P)
    (hP : ∀ v, ‖P v‖ ≤ D*‖grskComplexWhittakerIntegral (fun _ ↦ (q:ℂ)) (fun i ↦ -v i)‖) :
    Integrable (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      whittakerTerminalLaplace r (whittakerLogCoordinates q.1) *
        whittakerBaxterKernel p (whittakerLogCoordinates u) (whittakerLogCoordinates q.1) *
        (whittakerBaxterKernel k (whittakerLogCoordinates q.2) (whittakerLogCoordinates q.1)*P q.2))
      (volume.prod volume) := by
  let Y := Fin 1 → ℝ
  let B (z : Y) := whittakerTerminalLaplace r (whittakerLogCoordinates z)
  let Q (s : ℂ) (v z : Y) := whittakerBaxterKernel s (whittakerLogCoordinates v) (whittakerLogCoordinates z)
  let W (z : Y) := grskComplexWhittakerIntegral (fun _ ↦ (q:ℂ)) (fun i ↦ -z i)
  let F (t : Y × Y) := B t.1*Q p u t.1*(Q k t.2 t.1*P t.2)
  let G (t : Y × Y) := B t.1*Q p u t.1*(Q k t.2 t.1*W t.2)
  let C := D*Real.Gamma (k.re-q)
  have mY₁ : Measurable (Prod.fst : Y × Y → Y) := measurable_fst
  have mY₂ : Measurable (Prod.snd : Y × Y → Y) := measurable_snd
  have mSwap : Measurable (Prod.swap : Y × Y → Y × Y) := measurable_swap
  have mB : Measurable B := (continuous_whittakerTerminalLaplace_logs r).measurable
  have mQ (s : ℂ) : Measurable (fun q : Y × Y ↦ Q s q.1 q.2) := (continuous_whittakerBaxterKernel_logs s).measurable
  have mMapU : Measurable (fun z : Y ↦ (u,z)) := measurable_const.prodMk measurable_id
  have mQ₁ := (mQ p).comp mMapU
  have mB₁ := mB.comp mY₁
  have mQ₁' := mQ₁.comp mY₁
  have mQ₂ := (mQ k).comp mSwap
  have mP₂ := mP.comp mY₂
  have mF : Measurable F := (mB₁.mul mQ₁').mul (mQ₂.mul mP₂)
  have hAdj (z : Y) := integral_norm_adjoint_baxter_rankOne hp z
  have iF (z : Y) : Integrable (fun v : Y ↦ F (z,v)) := by
    have mMapZ : Measurable (fun v : Y ↦ (z,v)) := measurable_const.prodMk measurable_id
    have mFz := mF.comp mMapZ
    have hG : Integrable (fun v : Y ↦ G (z,v)) := ((hAdj z).1).const_mul (B z*Q p u z)
    refine (hG.norm.const_mul D).mono' mFz.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    simp only [F,G,norm_mul]
    have hh := mul_le_mul_of_nonneg_left (hP v) (norm_nonneg (Q k v z))
    have hj := mul_le_mul_of_nonneg_left hh (mul_nonneg (norm_nonneg (B z)) (norm_nonneg (Q p u z)))
    simpa only [mul_assoc,mul_left_comm] using hj
  have hBound (z : Y) : (∫ v : Y, ‖F (z,v)‖) ≤ C*‖B z*Q p u z*W z‖ := by
    have hPoint (v : Y) : ‖F (z,v)‖ ≤ (D*‖B z*Q p u z‖)*‖Q k v z*W v‖ := by
      simp only [F,norm_mul]
      have hh := mul_le_mul_of_nonneg_left (hP v) (norm_nonneg (Q k v z))
      have hj := mul_le_mul_of_nonneg_left hh (mul_nonneg (norm_nonneg (B z)) (norm_nonneg (Q p u z)))
      simpa only [mul_assoc,mul_left_comm] using hj
    have hi := integral_mono (iF z).norm (((hAdj z).1).norm.const_mul (D*‖B z*Q p u z‖)) hPoint
    rw [integral_const_mul,(hAdj z).2] at hi
    refine hi.trans_eq ?_
    unfold C
    rw [norm_mul (B z*Q p u z)]
    ring
  have hMaj : Integrable (fun z : Y ↦ C*‖B z*Q p u z*W z‖) :=
    (integrable_terminal_baxter_rankOne p (q:ℂ) hr u).norm.const_mul C
  change Integrable F ((volume : Measure Y).prod volume)
  refine (integrable_prod_iff mF.aestronglyMeasurable).mpr ⟨ae_of_all _ iF,?_⟩
  refine hMaj.mono' mF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hBound z

/-- The left leg of the common-rate pairing at width three. -/
theorem integral_whittakerRankThreeLeftLeg (ρ : Fin 2 → ℂ) (hρ : ∀ i, (ρ i).re < 0)
    {s : ℝ} (hs : 0 < s) (u : Fin 1 → ℝ) :
    (∫ x : Fin 2 → ℝ, whittakerTerminalLaplace s (whittakerLogCoordinates x)*
      grskComplexWhittakerIntegral ρ (fun i ↦ -x i)*
      whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates u)) =
      Complex.Gamma (-ρ 1)*Complex.exp (ρ 1*(log s:ℂ))*Complex.Gamma (-ρ 0)*
        ∫ z : Fin 1 → ℝ, whittakerTerminalLaplace s (whittakerLogCoordinates z)*
          whittakerBaxterKernel (-ρ 1) (whittakerLogCoordinates u) (whittakerLogCoordinates z)*
            grskComplexWhittakerIntegral (fun _ ↦ ρ 0) (fun i ↦ -z i) := by
  let B {n : ℕ} (x : Fin (n+1) → ℝ) := whittakerTerminalLaplace s (whittakerLogCoordinates x)
  let Q (p : ℂ) (v z : Fin 1 → ℝ) := whittakerBaxterKernel p (whittakerLogCoordinates v) (whittakerLogCoordinates z)
  let L (p : ℂ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :=
    whittakerGiventalLink p (whittakerLogCoordinates x) (whittakerLogCoordinates u)
  let P (z : Fin 1 → ℝ) := grskComplexWhittakerIntegral (fun _ ↦ ρ 0) (fun i ↦ -z i)
  have mP : Measurable P := (measurable_grskComplexWhittakerIntegral _).comp (by fun_prop)
  have hPost := integrable_terminal_baxter_with_character_rankOne (-ρ 1) 0
    (q := (ρ 0).re) (D := 1) (by simpa only [Complex.zero_re,zero_sub,neg_pos] using hρ 0)
    hs u mP (fun v ↦ by
      simp only [P,one_mul,grskComplexWhittakerIntegral_rankOne,Complex.norm_exp,Complex.neg_re,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,le_refl])
  have h := integral_whittakerGivental_terminal_compose 0 (ρ 1)
    (by simpa only [zero_add] using hρ 1) hs u mP (by simpa only [neg_zero] using hPost)
  simp only [zero_add,neg_zero] at h
  have hRec (x : Fin 2 → ℝ) : (∫ v : Fin 1 → ℝ, L (ρ 1) x v*P v) =
      grskComplexWhittakerIntegral ρ (fun i ↦ -x i) := by
    have hParam : (fun i : Fin 1 ↦ ρ i.castSucc) = fun _ ↦ ρ 0 := by
      funext i
      rw [Subsingleton.elim i 0,Fin.castSucc_zero]
    have hh := rank_step_log_integral ρ x
    rw [hParam,show Fin.last (0+1) = (1 : Fin 2) from rfl] at hh
    exact hh
  have hEig (z : Fin 1 → ℝ) : (∫ v : Fin 1 → ℝ, Q 0 v z*P v) = Complex.Gamma (-ρ 0)*P z := by
    have hi := (integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral 0 0 (fun _ ↦ ρ 0)
      (fun _ ↦ by simpa only [zero_sub,Complex.neg_re,neg_pos] using hρ 0) z).2
    rw [Fin.prod_univ_one (fun _ : Fin (0+1) ↦ Complex.Gamma (0-ρ 0)),zero_sub] at hi
    exact hi
  change (∫ x : Fin 2 → ℝ, B x*L 0 x u*(∫ v : Fin 1 → ℝ, L (ρ 1) x v*P v)) =
    Complex.Gamma (-ρ 1)*Complex.exp (ρ 1*(log s:ℂ))*(∫ z : Fin 1 → ℝ, B z*Q (-ρ 1) u z*
      (∫ v : Fin 1 → ℝ, Q 0 v z*P v)) at h
  simp_rw [hRec,hEig] at h
  have hR (z : Fin 1 → ℝ) : B z*Q (-ρ 1) u z*(Complex.Gamma (-ρ 0)*P z) =
      Complex.Gamma (-ρ 0)*(B z*Q (-ρ 1) u z*P z) := by ring
  simp_rw [hR,integral_const_mul] at h
  have hLeft (x : Fin 2 → ℝ) : B x*grskComplexWhittakerIntegral ρ (fun i ↦ -x i)*L 0 x u =
      B x*L 0 x u*grskComplexWhittakerIntegral ρ (fun i ↦ -x i) := by ring
  change (∫ x : Fin 2 → ℝ, B x*grskComplexWhittakerIntegral ρ (fun i ↦ -x i)*L 0 x u) = _
  simp_rw [hLeft]
  simpa only [mul_assoc] using h

/-- The right leg of the common-rate pairing at width three. -/
theorem integral_whittakerRankThreeRightLeg (p : ℂ) {a s r : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hr : 0 ≤ r) (hp : a < p.re) (u : Fin 1 → ℝ) :
    (∫ x : Fin 2 → ℝ, whittakerTerminalLaplace s (whittakerLogCoordinates x)*
      (∫ v : Fin 1 → ℝ, whittakerGiventalLink (a:ℂ) (whittakerLogCoordinates x)
        (whittakerLogCoordinates v)*whittakerRightBoundaryInner 0 (a:ℂ) r v)*
      whittakerGiventalLink (-p) (whittakerLogCoordinates x) (whittakerLogCoordinates u)) =
    Complex.Gamma (p-(a:ℂ))*Complex.exp (((a:ℂ)-p)*(log s:ℂ))*
      ∫ z : Fin 1 → ℝ, whittakerTerminalLaplace s (whittakerLogCoordinates z)*
        whittakerBaxterKernel (-(a:ℂ)) (whittakerLogCoordinates u) (whittakerLogCoordinates z)*
          (∫ v : Fin 1 → ℝ, whittakerBaxterKernel p (whittakerLogCoordinates v)
            (whittakerLogCoordinates z)*whittakerRightBoundaryInner 0 (a:ℂ) r v) := by
  let P := whittakerRightBoundaryInner 0 (a:ℂ) r
  have mP := measurable_whittakerRightBoundaryInner 0 (a:ℂ) r
  obtain ⟨D,_,hB⟩ := exists_norm_whittakerRightBoundaryInner_le 0 ha hr
  have hBound (v : Fin 1 → ℝ) : ‖P v‖ ≤ D*‖grskComplexWhittakerIntegral (fun _ ↦ (a:ℂ)) (fun i ↦ -v i)‖ := by
    have hC : whittakerLogCharacter (a:ℂ) v = grskComplexWhittakerIntegral (fun _ ↦ (a:ℂ)) (fun i ↦ -v i) := by
      simp only [whittakerLogCharacter,grskComplexWhittakerIntegral_rankOne,Fin.sum_univ_one,
        Complex.ofReal_neg,mul_neg,neg_neg]
    simpa only [P,hC,grskComplexWhittakerIntegral_rankOne,zero_mul,neg_zero,Complex.exp_zero,norm_one,mul_one] using hB v
  have hK := integrable_terminal_baxter_with_character_rankOne (-(a:ℂ)) p (sub_pos.mpr hp) hs u mP hBound
  have hStrip : (-p+(a:ℂ)).re < 0 := by rw [Complex.add_re,Complex.neg_re,Complex.ofReal_re]; linarith
  have h := integral_whittakerGivental_terminal_compose (-p) (a:ℂ) hStrip hs u mP (by simpa only [neg_neg] using hK)
  have hArg : -p+(a:ℂ) = (a:ℂ)-p := by ring
  have hNeg : -((a:ℂ)-p) = p-(a:ℂ) := by ring
  rw [hArg,hNeg,neg_neg] at h
  have hLeft (x : Fin 2 → ℝ) : whittakerTerminalLaplace s (whittakerLogCoordinates x)*
      (∫ v : Fin 1 → ℝ, whittakerGiventalLink (a:ℂ) (whittakerLogCoordinates x)
        (whittakerLogCoordinates v)*P v)*whittakerGiventalLink (-p) (whittakerLogCoordinates x) (whittakerLogCoordinates u) =
        whittakerTerminalLaplace s (whittakerLogCoordinates x)*
          whittakerGiventalLink (-p) (whittakerLogCoordinates x) (whittakerLogCoordinates u)*
            (∫ v : Fin 1 → ℝ, whittakerGiventalLink (a:ℂ) (whittakerLogCoordinates x)
              (whittakerLogCoordinates v)*P v) := by ring
  change (∫ x : Fin 2 → ℝ, whittakerTerminalLaplace s (whittakerLogCoordinates x)*
      (∫ v : Fin 1 → ℝ, whittakerGiventalLink (a:ℂ) (whittakerLogCoordinates x)
        (whittakerLogCoordinates v)*P v)*whittakerGiventalLink (-p) (whittakerLogCoordinates x) (whittakerLogCoordinates u)) = _
  simp_rw [hLeft]
  exact h

end HalfSpaceKPZ.Polymer
