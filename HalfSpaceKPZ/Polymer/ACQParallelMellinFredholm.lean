module

public import HalfSpaceKPZ.Polymer.ACQParallelMellinEnvelope
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import Mathlib.MeasureTheory.Group.Prod

/-! # The Fredholm coefficients of the pure right Mellin contours -/

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_det_columns {k : ℕ} (A : Fin k → Fin k → ℝ → ℂ)
    (hA : ∀ i j, Integrable (A i j)) :
    (Matrix.of fun i j ↦ ∫ t : ℝ, A i j t).det =
      ∫ t : Fin k → ℝ, (Matrix.of fun i j ↦ A i j (t j)).det := by
  simp only [Matrix.det_apply',Matrix.of_apply]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro σ _
    rw [integral_const_mul,integral_fintype_prod_volume_eq_prod]
  · intro σ _
    exact (Integrable.fintype_prod (fun j ↦ hA (σ j) j)).const_mul _

/-- Pure right contribution with `v` on the line `x` and `w` on the
line `x+δ`. The variables of this kernel parameterize the `w` line. -/
@[expose] noncomputable def homogeneousRightMellinKernel (d : ℕ) (γ r x δ : ℝ) (y y' : ℝ) : ℂ :=
  let w (u : ℝ) := ((x+δ:ℝ):ℂ)+(u:ℂ)*Complex.I
  let H := logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (w y') (w y)
  (2*(π:ℂ))⁻¹^2 * ∫ v : ℝ, H ((x:ℂ)+(v:ℂ)*Complex.I)

private theorem continuous_homogeneousMellin_vertical (d : ℕ) (γ r : ℝ) {x : ℝ} (hx : 0 < x) (hγ : x < γ) :
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    Continuous (fun y : ℝ ↦ F ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  intro F
  apply continuous_iff_continuousAt.mpr
  intro y
  have hR : ((x:ℂ)+(y:ℂ)*Complex.I).re = x := by simp [Complex.add_re,Complex.mul_re]
  have hF := homogeneousMellin_holomorphic_ne_zero_on_positive_strip (d := d) γ r
    (z := (x:ℂ)+(y:ℂ)*Complex.I) (by rw [hR]; exact hx) (by rw [hR]; exact hγ)
  exact hF.1.continuousAt.comp' (f := fun t : ℝ ↦ (x:ℂ)+(t:ℂ)*Complex.I) (by fun_prop)

set_option maxHeartbeats 1000000 in
private theorem fredholmPlusTerm_homogeneousRight_eq_parallel (d k : ℕ) {γ x δ : ℝ} (hx : 0 < x)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hγ : x+δ < γ) (hd : 1 ≤ (d:ℝ)*δ) (r : ℝ) :
    fredholmPlusTerm volume (homogeneousRightMellinKernel d γ r x δ) k =
      let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
      let s := finiteVerticalPoint (fun _ : Fin k ↦ δ)
      ((k.factorial:ℂ)⁻¹*(2*(π:ℂ))⁻¹^(2*k))*
        ∫ t : Fin k → ℝ, (∏ j, (π:ℂ)/Complex.sin (-(π:ℂ)*s t j))*
          ∫ y : Fin k → ℝ, parallelMellinDetIntegrand F (s t) (finiteVerticalPoint (fun _ ↦ x) y) := by
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let v (y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  let w (t : ℝ) := ((x+δ:ℝ):ℂ)+(t:ℂ)*Complex.I
  let s (t : ℝ) := (δ:ℂ)+(t:ℂ)*Complex.I
  let W (t : ℝ) := (π:ℂ)/Complex.sin (-(π:ℂ)*s t)
  let A (y t : ℝ) := ((π:ℂ)/Complex.sin ((π:ℂ)*(v y-w t)))*F (w t)/F (v y)
  let B (t y : ℝ) := (w t-v y)⁻¹
  let P := (2*(π:ℂ))⁻¹^2
  have hvre (y : ℝ) : (v y).re = x := by simp [v,Complex.add_re,Complex.mul_re]
  have hwre (t : ℝ) : (w t).re = x+δ := by simp [w,Complex.add_re,Complex.mul_re]
  have hW (y t : ℝ) : w (y+t) = v y+s t := by unfold v w s; push_cast; ring
  have hFB (y : ℝ) : F (v y) ≠ 0 := (homogeneousMellin_holomorphic_ne_zero_on_positive_strip (d := d) γ r
    (z := v y) (by rw [hvre]; exact hx) (by rw [hvre]; linarith)).2
  have hvF : Continuous (F ∘ v) := continuous_homogeneousMellin_vertical d γ r hx (by linarith)
  have hwF : Continuous (F ∘ w) := continuous_homogeneousMellin_vertical d γ r (by linarith) hγ
  have hSin (y t : ℝ) : Complex.sin ((π:ℂ)*(v y-w t)) ≠ 0 := by
    have hRe : (v y-w t).re = -δ := by rw [Complex.sub_re,hvre,hwre]; ring
    refine complex_sin_pi_mul_ne_zero_of_strip (by rw [hRe]; linarith) (by rw [hRe]; linarith) ?_
    intro h
    rw [h,Complex.zero_re] at hRe
    linarith
  have hCau (t y : ℝ) : w t-v y ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    rw [Complex.sub_re,hvre,hwre,Complex.zero_re] at he
    linarith
  have hAB (t y : ℝ) : ‖B t y‖ ≤ δ⁻¹ := by
    unfold B
    rw [norm_inv]
    apply inv_anti₀ hδ
    have hh := Complex.abs_re_le_norm (w t-v y)
    rw [Complex.sub_re,hwre,hvre,add_sub_cancel_left,abs_of_pos hδ] at hh
    exact hh
  obtain ⟨g,C,hg,hgB,hC,hCI,_,_,hEnv⟩ := exists_homogeneousMellin_parallel_ratio_envelope d hx le_rfl hδ hγ hd r
  obtain ⟨S,hS,hSine⟩ := exists_norm_inv_sin_pi_mul_bound_Icc (a := -δ) (b := -δ)
    (by linarith) le_rfl (by linarith)
  let E (t : ℝ) := π*S*C t*exp (-π*|t|)
  have hE : Integrable E := by
    simpa only [E,mul_assoc] using hCI.const_mul (π*S)
  have hE₀ (t : ℝ) : 0 ≤ E t := by
    unfold E
    exact mul_nonneg (mul_nonneg (mul_nonneg pi_pos.le hS.le) (hC t)) (exp_nonneg _)
  have hAeq (y t : ℝ) : A y (y+t) = W t*F (v y+s t)/F (v y) := by
    unfold A W
    rw [hW,show v y-(v y+s t) = -s t by ring,mul_neg,neg_mul]
  have hAW (t : ℝ) : ‖W t‖ ≤ π*S*exp (-π*|t|) := by
    unfold W
    rw [show -(π:ℂ)*s t = (π:ℂ)*(-s t) by ring,norm_div,div_eq_mul_inv,Complex.norm_of_nonneg pi_pos.le]
    have h := hSine (-s t) (by simp [s,Complex.add_re,Complex.mul_re,Complex.neg_re])
    simp only [norm_inv,Complex.neg_im,abs_neg] at h
    have hIm : (s t).im = t := by simp [s,Complex.add_im,Complex.mul_im]
    rw [hIm] at h
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h pi_pos.le
  have hAoff (y t : ℝ) : ‖A y (y+t)‖ ≤ g y*E t := by
    rw [hAeq,mul_div_assoc,norm_mul]
    refine (mul_le_mul (hAW t) (hEnv x ⟨le_rfl,le_rfl⟩ y t)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold E
    ring
  have hACont : Continuous (Function.uncurry A) := by
    have hA₁ : Continuous (Function.uncurry (fun y t ↦ (π:ℂ)/Complex.sin ((π:ℂ)*(v y-w t)))) := by
      unfold Function.uncurry
      exact continuous_const.div (by unfold v w; fun_prop) (fun p ↦ hSin p.1 p.2)
    exact (hA₁.mul (hwF.comp continuous_snd)).div (hvF.comp continuous_fst) (fun p ↦ hFB p.1)
  have hBCont : Continuous (Function.uncurry B) := by
    unfold Function.uncurry B
    exact (show Continuous (fun p : ℝ × ℝ ↦ w p.1-v p.2) by unfold w v; fun_prop).inv₀
      (fun p ↦ hCau p.1 p.2)
  have hRow (t t' : ℝ) : Integrable (fun y : ℝ ↦ A y t'*B t y) := by
    have hShift : Integrable (fun y : ℝ ↦ E (t'-y)) := by
      have hmp := (measurePreserving_add_left volume t').comp (Measure.measurePreserving_neg volume)
      simpa only [Function.comp_def,sub_eq_add_neg] using
        hmp.integrable_comp_of_integrable hE
    have hAr : Continuous (fun y : ℝ ↦ A y t') :=
      hACont.comp' (f := fun y : ℝ ↦ (y,t')) (by fun_prop)
    have hBr : Continuous (fun y : ℝ ↦ B t y) :=
      hBCont.comp' (f := fun y : ℝ ↦ (t,y)) (by fun_prop)
    refine (hShift.const_mul δ⁻¹).mono' (hAr.mul hBr).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have h := hAoff y (t'-y)
    rw [add_sub_cancel y] at h
    rw [norm_mul]
    exact (mul_le_mul h (hAB t y) (norm_nonneg _) (mul_nonneg (hgB y).1 (hE₀ _))).trans (by
      simpa only [one_mul,mul_comm,mul_left_comm,mul_assoc] using
        mul_le_mul_of_nonneg_right (hgB y).2 (mul_nonneg (hE₀ _) (inv_nonneg.mpr hδ.le)))
  have hk (t t' : ℝ) : homogeneousRightMellinKernel d γ r x δ t t' =
      ∫ y : ℝ, P*A y t'*B t y := by
    change P*(∫ y : ℝ, logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
      (w t') (w t) (v y)) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    unfold A B logGammaContourPair
    simp only [F,div_eq_mul_inv,mul_inv]
    ring
  let X := Fin k → ℝ
  let H (p : X × X) := (∏ j, P*A (p.1 j) (p.2 j))*
    (Matrix.of fun i j ↦ B (p.2 i) (p.1 j)).det
  let T (p : X × X) := (p.1,p.1+p.2)
  have hT : MeasurePreserving T ((volume : Measure X).prod volume) ((volume : Measure X).prod volume) := by
    simpa only [T,add_comm] using (measurePreserving_prod_add_right (volume : Measure X) volume)
  have hTM : MeasurableEmbedding T := (MeasurableEquiv.shearAddRight X).measurableEmbedding
  have hHCont : Continuous H := by
    unfold H
    have h₁ (j : Fin k) : Continuous (fun p : X × X ↦ P*A (p.1 j) (p.2 j)) :=
      (hACont.comp' (f := fun p : X × X ↦ (p.1 j,p.2 j)) (by fun_prop)).const_mul _
    have h₂ (i j : Fin k) : Continuous (fun p : X × X ↦ B (p.2 i) (p.1 j)) :=
      hBCont.comp' (f := fun p : X × X ↦ (p.2 i,p.1 j)) (by fun_prop)
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact (continuous_finsetProd _ fun j _ ↦ h₁ j).mul
      (continuous_finsetSum _ fun σ _ ↦ (continuous_finsetProd _ fun j _ ↦ h₂ (σ j) j).const_mul _)
  have hHC : Integrable (H ∘ T) ((volume : Measure X).prod volume) := by
    let Q := (k.factorial:ℝ)*(δ⁻¹)^k*‖P‖^k
    have hQ : 0 ≤ Q := by unfold Q; positivity
    have hI := ((Integrable.fintype_prod (fun _ : Fin k ↦ hg)).mul_prod
      (Integrable.fintype_prod (fun _ : Fin k ↦ hE))).const_mul Q
    have hCT : Continuous T := by unfold T; fun_prop
    refine hI.mono' (hHCont.comp hCT).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_def,H,T,Pi.add_apply]
    rw [norm_mul,norm_prod]
    have hD := norm_det_le_factorial_mul_prod (Matrix.of fun i j ↦ B (p.1 i+p.2 i) (p.1 j))
      (fun _ ↦ δ⁻¹) (fun i j ↦ hAB _ _)
    simp only [prod_const,card_univ,Fintype.card_fin] at hD
    have hA' : (∏ j, ‖P*A (p.1 j) (p.1 j+p.2 j)‖) ≤
        ‖P‖^k*(∏ j, g (p.1 j))*(∏ j, E (p.2 j)) := by
      simp only [norm_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc]
      rw [← prod_mul_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hAoff _ _)
    have hP₀ : 0 ≤ ‖P‖^k*(∏ j, g (p.1 j))*(∏ j, E (p.2 j)) :=
      mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (prod_nonneg fun j _ ↦ (hgB (p.1 j)).1))
        (prod_nonneg fun j _ ↦ hE₀ (p.2 j))
    exact (mul_le_mul hA' hD (norm_nonneg _) hP₀).trans_eq (by unfold Q; ring)
  have hH : Integrable H ((volume : Measure X).prod volume) := (hT.integrable_comp_emb hTM).mp hHC
  have hCoeff : fredholmPlusTerm volume (homogeneousRightMellinKernel d γ r x δ) k =
      (k.factorial:ℂ)⁻¹*∫ p : X × X, H p ∂(volume : Measure X).prod volume := by
    unfold fredholmPlusTerm
    congr 1
    rw [integral_prod_symm _ hH]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    let M (i j : Fin k) (y : ℝ) := P*A y (t j)*B (t i) y
    have hM (i j : Fin k) : Integrable (M i j) := by
      simpa only [M,mul_assoc] using (hRow (t i) (t j)).const_mul P
    simp_rw [hk]
    exact (integral_det_columns M hM).trans (integral_congr_ae (ae_of_all _ fun y ↦ by
      unfold H M
      exact Matrix.det_mul_row _ _))
  rw [hCoeff,← hT.integral_comp hTM]
  change (k.factorial:ℂ)⁻¹*(∫ p : X × X, (H ∘ T) p ∂(volume : Measure X).prod volume) = _
  rw [integral_prod_symm _ hHC]
  have hEval (y t : X) : H (T (y,t)) = P^k*(∏ j, W (t j))*
      parallelMellinDetIntegrand F (finiteVerticalPoint (fun _ : Fin k ↦ δ) t) (finiteVerticalPoint (fun _ ↦ x) y) := by
    change ((∏ j, P*A (y j) (y j+t j))*(Matrix.of fun i j ↦ B (y i+t i) (y j)).det) = _
    simp only [hAeq,B,hW,finiteVerticalPoint,parallelMellinDetIntegrand,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,div_eq_mul_inv]
    ring
  simp_rw [Function.comp_def,hEval,integral_const_mul]
  simp only [mul_assoc,integral_const_mul]
  rw [← mul_assoc]
  have hP : P^k = (2*(π:ℂ))⁻¹^(2*k) := by unfold P; rw [← pow_mul]
  rw [hP,mul_assoc]
  rfl

/-- The pure right part of every homogeneous Mellin Fredholm coefficient
is invariant under a common translation to the right at a fixed gap. -/
theorem fredholmPlusTerm_homogeneousRightMellin_parallel_shift (d k : ℕ) {a b δ γ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hδ₁ : δ < 1) (hγ : b+δ < γ) (hd : 1 ≤ (d:ℝ)*δ)
    (r : ℝ) :
    fredholmPlusTerm volume (homogeneousRightMellinKernel d γ r b δ) k =
      fredholmPlusTerm volume (homogeneousRightMellinKernel d γ r a δ) k := by
  rw [fredholmPlusTerm_homogeneousRight_eq_parallel d k (ha.trans_le hab) hδ hδ₁ hγ hd r,
    fredholmPlusTerm_homogeneousRight_eq_parallel d k ha hδ hδ₁ (by linarith) hd r]
  rcases k with k | k
  · simp [parallelMellinDetIntegrand]
  · have hs (t : Fin (k+1) → ℝ) (j : Fin (k+1)) :
        (finiteVerticalPoint (fun _ : Fin (k+1) ↦ δ) t j).re = δ := by
      simp [finiteVerticalPoint,Complex.add_re,Complex.mul_re]
    simp_rw [integral_homogeneousMellinDetIntegrand_parallel_shift d k ha hab hδ hγ hd r _ (hs _)]

end HalfSpaceKPZ.Polymer
