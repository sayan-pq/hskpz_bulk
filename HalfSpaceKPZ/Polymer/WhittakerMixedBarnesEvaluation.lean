module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesSklyanin
public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesCrossEnvelope

/-! # All-width evaluation of the mixed Barnes integral -/

noncomputable section
public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private abbrev spectralLine {d : ℕ} (δ : ℝ) (y : Fin d → ℝ) : Fin d → ℂ :=
  finiteVerticalPoint (fun _ ↦ δ) y

private abbrev spectralNormalization (d : ℕ) : ℂ := ((2*(π:ℂ))^d)*((d.factorial:ℕ):ℂ)

private def nestedOuterFactor {n : ℕ} (a : Fin (n+3) → ℂ) (b : ℂ) (z : Fin (n+2) → ℂ) : ℂ :=
  (∏ j, (∏ i, Complex.Gamma (a i-z j))*Complex.Gamma (b+z j)*Complex.Gamma (-b+z j)) *
    (∏ q ∈ spectrumPairs (n+2), mixedBarnesSkewPair (z q.1-z q.2))

private def nestedInnerFactor {n : ℕ} (β v : Fin (n+1) → ℂ) : ℂ :=
  (∏ k, ∏ l, Complex.Gamma (β l+v k)*Complex.Gamma (-β l+v k)) *
    (∏ q ∈ spectrumPairs (n+1), mixedBarnesPairFactor (v q.1) (v q.2))

private def nestedGammaFactor {d : ℕ} (a : Fin d → ℂ) (b : ℂ) : ℂ :=
  ∏ i, Complex.Gamma (a i+b)*Complex.Gamma (a i-b)

private theorem mixedBarnesCrossProduct_eq_outer_mul {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) (b : ℂ) (z : Fin (n+2) → ℂ) (v : Fin (n+1) → ℂ) :
    mixedBarnesCrossProduct a β b z v = nestedOuterFactor a b z*mixedBarnesProduct z β v := by
  have hCross : (∏ j, ∏ k, Complex.Gamma (z j-v k)) = ∏ k, ∏ j, Complex.Gamma (z j-v k) := prod_comm
  simp only [mixedBarnesCrossProduct,nestedOuterFactor,mixedBarnesProduct,mixedBarnesCoordinateFactor,hCross]
  simp_rw [prod_mul_distrib]
  ring

private theorem nestedOuterFactor_mul_gammaValue {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) (b : ℂ) (z : Fin (n+2) → ℂ) :
    nestedOuterFactor a b z*mixedBarnesGammaValue z β = mixedBarnesProduct a (Fin.snoc β b) z := by
  have hP (j : Fin (n+2)) : (∏ k, Complex.Gamma (Fin.snoc (α := fun _ ↦ ℂ) β b k+z j)) =
      (∏ k, Complex.Gamma (z j+β k))*Complex.Gamma (b+z j) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,add_comm (z j)]
  have hM (j : Fin (n+2)) : (∏ k, Complex.Gamma (-Fin.snoc (α := fun _ ↦ ℂ) β b k+z j)) =
      (∏ k, Complex.Gamma (z j-β k))*Complex.Gamma (-b+z j) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,sub_eq_neg_add]
  simp only [nestedOuterFactor,mixedBarnesGammaValue,mixedBarnesProduct,mixedBarnesCoordinateFactor,hP,hM,
    mixedBarnesPairFactor,mixedBarnesSkewPair]
  simp_rw [prod_mul_distrib,div_eq_mul_inv,prod_inv_distrib]
  ring

private theorem mixedBarnesNested_inner {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) (b : ℂ) (δs δt : ℝ)
    (hLower : ∀ w : Fin (n+2) → ℂ, (∀ j, δs < (w j).re) →
      mixedBarnesIntegral w β δs = mixedBarnesGammaValue w β)
    (hst : δs < δt) (y : Fin (n+2) → ℝ) :
    (∫ x, mixedBarnesCrossProduct a β b (spectralLine δt y) (spectralLine δs x)) /
        spectralNormalization (n+1) = mixedBarnesProduct a (Fin.snoc β b) (spectralLine δt y) := by
  let z := spectralLine δt y
  simp_rw [mixedBarnesCrossProduct_eq_outer_mul]
  rw [integral_const_mul,mul_div_assoc]
  change nestedOuterFactor a b z*mixedBarnesIntegral z β δs = _
  rw [hLower, nestedOuterFactor_mul_gammaValue]
  intro i
  simpa [z,spectralLine,finiteVerticalPoint,Complex.mul_re] using hst

private def nestedLeftShapes {n : ℕ} (b : ℂ) (δ : ℝ) (v : Fin (n+1) → ℂ) : Fin (n+3) → ℂ :=
  Fin.snoc (Fin.snoc (fun i ↦ (δ:ℂ)-v i) ((δ:ℂ)+b)) ((δ:ℂ)-b)

private theorem prod_nestedLeftShapes {n : ℕ} (b : ℂ) (δ : ℝ) (v : Fin (n+1) → ℂ) (F : ℂ → ℂ) :
    (∏ j, F (nestedLeftShapes b δ v j)) =
      (∏ k, F ((δ:ℂ)-v k))*F ((δ:ℂ)+b)*F ((δ:ℂ)-b) := by
  rw [Fin.prod_univ_castSucc]
  simp only [nestedLeftShapes,Fin.snoc_castSucc,Fin.snoc_last]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

private theorem sum_nestedLeftShapes {n : ℕ} (b : ℂ) (δ : ℝ) (v : Fin (n+1) → ℂ) :
    (∑ j, nestedLeftShapes b δ v j) = (∑ k, ((δ:ℂ)-v k))+((δ:ℂ)+b)+((δ:ℂ)-b) := by
  rw [Fin.sum_univ_castSucc]
  simp only [nestedLeftShapes,Fin.snoc_castSucc,Fin.snoc_last]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

private theorem mixedBarnesCrossProduct_eq_inner_mul_rectangular {n : ℕ}
    (a : Fin (n+3) → ℂ) (β v : Fin (n+1) → ℂ) (b : ℂ) (δ : ℝ) (y : Fin (n+2) → ℝ) :
    let z := spectralLine δ y
    mixedBarnesCrossProduct a β b z v = nestedInnerFactor β v *
      (((∏ j, (∏ i, Complex.Gamma (nestedLeftShapes b δ v i+(y j:ℂ)*Complex.I))*
        (∏ i, Complex.Gamma ((a i-(δ:ℂ))-(y j:ℂ)*Complex.I)))) *
        (∏ q ∈ spectrumPairs (n+2), mixedBarnesSkewPair (z q.1-z q.2))) := by
  intro z
  have hPos (j : Fin (n+2)) :
      (∏ i, Complex.Gamma (nestedLeftShapes b δ v i+(y j:ℂ)*Complex.I)) =
        (∏ k, Complex.Gamma (z j-v k))*Complex.Gamma (b+z j)*Complex.Gamma (-b+z j) := by
    rw [prod_nestedLeftShapes _ _ _ (fun w ↦ Complex.Gamma (w+(y j:ℂ)*Complex.I))]
    have h (k : Fin (n+1)) : (δ:ℂ)-v k+(y j:ℂ)*Complex.I = z j-v k := by
      unfold z spectralLine finiteVerticalPoint
      ring
    have hPlus : (δ:ℂ)+b+(y j:ℂ)*Complex.I = b+z j := by unfold z spectralLine finiteVerticalPoint; ring
    have hMinus : (δ:ℂ)-b+(y j:ℂ)*Complex.I = -b+z j := by unfold z spectralLine finiteVerticalPoint; ring
    simp only [h,hPlus,hMinus]
  have hNeg (j : Fin (n+2)) (i : Fin (n+3)) :
      (a i-(δ:ℂ))-(y j:ℂ)*Complex.I = a i-z j := by unfold z spectralLine finiteVerticalPoint; ring
  simp only [mixedBarnesCrossProduct,nestedInnerFactor,hPos,hNeg]
  simp_rw [prod_mul_distrib]
  ring

private theorem rectangular_cross_value {n : ℕ} (a : Fin (n+3) → ℂ) (v : Fin (n+1) → ℂ) (b : ℂ)
    {δs δt : ℝ} (hst : δs < δt) (hv : ∀ k, (v k).re = δs)
    (ha : ∀ i, δt < (a i).re) (hb : |b.re| < δt) :
    whittakerRectangularBarnesComplexIntegral (n := n+1) (nestedLeftShapes b δt v) (fun i ↦ a i-(δt:ℂ)) =
      nestedGammaFactor a b *
        ((∏ k, ∏ i, Complex.Gamma (a i-v k))/Complex.Gamma ((∑ i, a i)-(∑ k, v k))) := by
  let P := nestedLeftShapes b δt v
  let Q (j : Fin (n+3)) := a j-(δt:ℂ)
  have hP (j : Fin (n+3)) : 0 < (P j).re := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa only [P,nestedLeftShapes,Fin.snoc_last,Complex.sub_re,Complex.ofReal_re] using
        sub_pos.mpr (abs_lt.mp hb).2
    · refine Fin.lastCases ?_ (fun l ↦ ?_) k
      · simp only [P,nestedLeftShapes,Fin.snoc_castSucc,Fin.snoc_last,Complex.add_re,Complex.ofReal_re]
        linarith [(abs_lt.mp hb).1]
      · simpa only [P,nestedLeftShapes,Fin.snoc_castSucc,Complex.sub_re,Complex.ofReal_re,hv] using sub_pos.mpr hst
  have hQ (j : Fin (n+3)) : 0 < (Q j).re := by
    simpa only [Q,Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr (ha j)
  have hS : (∑ i, P i)+(∑ i, Q i) = (∑ i, a i)-(∑ k, v k) := by
    rw [sum_nestedLeftShapes]
    simp only [Q,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have hN (j : Fin (n+3)) : (∏ i, Complex.Gamma (P i+Q j)) =
      (∏ k, Complex.Gamma (a j-v k))*(Complex.Gamma (a j+b)*Complex.Gamma (a j-b)) := by
    rw [prod_nestedLeftShapes _ _ _ (fun w ↦ Complex.Gamma (w+Q j))]
    have hk (k : Fin (n+1)) : (δt:ℂ)-v k+Q j = a j-v k := by unfold Q; ring
    have hp : (δt:ℂ)+b+Q j = a j+b := by unfold Q; ring
    have hm : (δt:ℂ)-b+Q j = a j-b := by unfold Q; ring
    simp only [hk,hp,hm,mul_assoc]
  change whittakerRectangularBarnesComplexIntegral P Q = _
  rw [whittakerRectangularBarnesComplexIntegral_eq_gamma P Q hP hQ,hS]
  have hSwap : (∏ i, ∏ j, Complex.Gamma (P i+Q j)) = ∏ j, ∏ i, Complex.Gamma (P i+Q j) := prod_comm
  rw [hSwap]
  simp only [hN,prod_mul_distrib,nestedGammaFactor]
  have hSwap' : (∏ j, ∏ k, Complex.Gamma (a j-v k)) = ∏ k, ∏ j, Complex.Gamma (a j-v k) := prod_comm
  rw [hSwap']
  ring

private theorem nestedInnerFactor_mul_rectangular_value {n : ℕ}
    (a : Fin (n+3) → ℂ) (β v : Fin (n+1) → ℂ) (b : ℂ) :
    nestedInnerFactor β v *
        (nestedGammaFactor a b *
          ((∏ k, ∏ i, Complex.Gamma (a i-v k))/Complex.Gamma ((∑ i, a i)-(∑ k, v k)))) =
      nestedGammaFactor a b*mixedBarnesCompanionProduct a β v := by
  simp only [nestedInnerFactor,mixedBarnesCompanionProduct,mixedBarnesProduct,mixedBarnesCoordinateFactor]
  simp_rw [prod_mul_distrib,div_eq_mul_inv]
  ring

private theorem mixedBarnesNested_outer {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) (b : ℂ) {δs δt : ℝ} (hst : δs < δt)
    (ha : ∀ i, δt < (a i).re) (hb : |b.re| < δt) (x : Fin (n+1) → ℝ) :
    (∫ y, mixedBarnesCrossProduct a β b (spectralLine δt y) (spectralLine δs x)) /
        spectralNormalization (n+2) = nestedGammaFactor a b *
          mixedBarnesCompanionProduct a β (spectralLine δs x) := by
  let v := spectralLine δs x
  have hv (i : Fin (n+1)) : (v i).re = δs := by simp [v,spectralLine,finiteVerticalPoint,Complex.mul_re]
  simp_rw [mixedBarnesCrossProduct_eq_inner_mul_rectangular]
  rw [integral_const_mul,mul_div_assoc]
  have h := integral_whittakerSklyaninMeasure_eq_verticalPairs (n := n+1) δt
    (fun y ↦ ∏ j, (∏ i, Complex.Gamma (nestedLeftShapes b δt v i+(y j:ℂ)*Complex.I))*
       (∏ i, Complex.Gamma ((a i-(δt:ℂ))-(y j:ℂ)*Complex.I)))
  change whittakerRectangularBarnesComplexIntegral (nestedLeftShapes b δt v) (fun i ↦ a i-(δt:ℂ)) = _ at h
  simp only [mixedBarnesSkewPair,spectralLine,spectralNormalization]
  rw [← h,rectangular_cross_value a v b hst hv ha hb,nestedInnerFactor_mul_rectangular_value]

private theorem nestedGammaFactor_mul_value {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) (b : ℂ) :
    nestedGammaFactor a b*mixedBarnesGammaValue a β = mixedBarnesGammaValue a (Fin.snoc β b) := by
  have h (i : Fin (n+3)) :
      (∏ j, Complex.Gamma (a i+Fin.snoc (α := fun _ ↦ ℂ) β b j)*Complex.Gamma (a i-Fin.snoc (α := fun _ ↦ ℂ) β b j)) =
        (∏ j, Complex.Gamma (a i+β j)*Complex.Gamma (a i-β j))*
          (Complex.Gamma (a i+b)*Complex.Gamma (a i-b)) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
  simp only [nestedGammaFactor,mixedBarnesGammaValue,h,prod_mul_distrib]
  ring

/-- One rank step for the mixed Barnes evaluation. The contour on the
lower-rank integral lies strictly inside the contour on the higher rank. -/
theorem mixedBarnesIntegral_next_eq_gamma_of_lower {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) (b : ℂ) {δs δt : ℝ} (hs : 0 < δs) (hst : δs < δt)
    (ha : ∀ i, δt < (a i).re) (hβ : ∀ i, |(β i).re| < δs) (hb : |b.re| < δt)
    (hLower : ∀ w : Fin (n+2) → ℂ, (∀ j, δs < (w j).re) →
      mixedBarnesIntegral w β δs = mixedBarnesGammaValue w β) :
    mixedBarnesIntegral a (Fin.snoc β b) δt = mixedBarnesGammaValue a (Fin.snoc β b) := by
  let H (y : Fin (n+2) → ℝ) (x : Fin (n+1) → ℝ) :=
    mixedBarnesCrossProduct a β b (spectralLine δt y) (spectralLine δs x)
  let S := spectralNormalization (n+1)
  let T := spectralNormalization (n+2)
  have hJ : Integrable (fun p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) ↦ H p.1 p.2)
      (volume.prod volume) := integrable_mixedBarnesCrossProduct a β b hs hst ha hβ hb
  have hSwap := integral_integral_swap (f := H) hJ
  have hg := mixedBarnesCompanionIntegral_eq_gamma_of_mixed a β hs
    (fun i ↦ hst.trans (ha i)) hβ (hLower _ (fun i ↦ hst.trans (ha i.castSucc)))
  calc
    mixedBarnesIntegral a (Fin.snoc β b) δt =
        (∫ y, (∫ x, H y x)/S)/T := by
          unfold mixedBarnesIntegral
          congr 1
          apply integral_congr_ae
          exact ae_of_all _ fun y ↦ (mixedBarnesNested_inner a β b δs δt hLower hst y).symm
    _ = (∫ x, (∫ y, H y x)/T)/S := by
          simp only [integral_div,hSwap,div_div]
          rw [mul_comm S T]
    _ = nestedGammaFactor a b * mixedBarnesCompanionIntegral a β δs := by
          unfold mixedBarnesCompanionIntegral
          rw [← mul_div_assoc,← integral_const_mul]
          congr 1
          apply integral_congr_ae
          exact ae_of_all _ fun x ↦ mixedBarnesNested_outer a β b hst ha hb x
    _ = mixedBarnesGammaValue a (Fin.snoc β b) := by rw [hg,nestedGammaFactor_mul_value]

/-- The mixed Barnes integral equals its Gamma product in the entire
positive strip, at every finite spectral width. -/
theorem mixedBarnesIntegral_eq_gamma {n : ℕ} (a : Fin (n+2) → ℂ) (β : Fin (n+1) → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ) :
    mixedBarnesIntegral a β δ = mixedBarnesGammaValue a β := by
  induction n generalizing δ with
  | zero => exact mixedBarnesIntegral_width_one_eq_gamma a β ha (hβ 0)
  | succ n ih =>
    let β₀ (i : Fin (n+1)) := β i.castSucc
    let b := β (Fin.last (n+1))
    obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin (n+1)))
      (fun i ↦ |(β₀ i).re|) univ_nonempty
    let δs := (|(β₀ j).re|+δ)/2
    have hs : 0 < δs := by unfold δs; linarith [abs_nonneg (β₀ j).re]
    have hst : δs < δ := by unfold δs; linarith [hβ j.castSucc]
    have hb : |b.re| < δ := hβ _
    have hβ₀ (i : Fin (n+1)) : |(β₀ i).re| < δs := by
      exact (hj i (mem_univ _)).trans_lt (by unfold δs; linarith [hβ j.castSucc])
    have hE : Fin.snoc β₀ b = β := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact Fin.snoc_last _ _
      · exact Fin.snoc_castSucc _ _ _
    have h := mixedBarnesIntegral_next_eq_gamma_of_lower a β₀ b hs hst ha hβ₀ hb
      (fun w hw ↦ ih w β₀ hs hw hβ₀)
    rwa [hE] at h

/-- The companion integral has the same all-width Gamma evaluation. -/
theorem mixedBarnesCompanionIntegral_eq_gamma {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ) :
    mixedBarnesCompanionIntegral a β δ = mixedBarnesGammaValue a β :=
  mixedBarnesCompanionIntegral_eq_gamma_of_mixed a β hδ ha hβ
    (mixedBarnesIntegral_eq_gamma (fun i : Fin (n+2) ↦ a i.castSucc) β hδ (fun i ↦ ha i.castSucc) hβ)

/-- The spectral Gamma product with a common positive shape on the right
and the low-rank contours recentered at `b+c`. -/
theorem integral_mixedBarnes_constant_shape_eq_gamma {n : ℕ} (ell : Fin (n+2) → ℂ)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hell : ∀ i, c < (ell i).re) :
    (∫ y : Fin (n+1) → ℝ,
       ((∏ j, (∏ i, Complex.Gamma (ell i-(c:ℂ)-(y j:ℂ)*Complex.I)) *
         (Complex.Gamma ((c:ℂ)+(y j:ℂ)*Complex.I) *
           Complex.Gamma (2*(b:ℂ)+(c:ℂ)+(y j:ℂ)*Complex.I))^(n+1)) *
        (∏ q ∈ spectrumPairs (n+1),
          (Complex.Gamma (2*(b:ℂ)+2*(c:ℂ)+(↑(y q.1+y q.2):ℂ)*Complex.I))⁻¹))
       ∂whittakerSklyaninMeasure n) =
      (∏ i, (Complex.Gamma (ell i)*Complex.Gamma (ell i+2*(b:ℂ)))^(n+1)) /
        (∏ q ∈ spectrumPairs (n+2), Complex.Gamma (ell q.1+ell q.2+2*(b:ℂ))) := by
  let a (i : Fin (n+2)) := ell i+(b:ℂ)
  let β (_ : Fin (n+1)) : ℂ := (b:ℂ)
  let δ := b+c
  have ha (i : Fin (n+2)) : δ < (a i).re := by
    simp only [δ,a,Complex.add_re,Complex.ofReal_re]
    linarith [hell i]
  have hβ (i : Fin (n+1)) : |(β i).re| < δ := by
    simp only [β,δ,Complex.ofReal_re,abs_of_pos hb]
    linarith
  have h := mixedBarnesIntegral_eq_gamma a β (by positivity : 0 < δ) ha hβ
  rw [mixedBarnesIntegral_eq_sklyanin] at h
  have hCoordinate (y : Fin (n+1) → ℝ) (j : Fin (n+1)) :
      mixedBarnesCoordinateFactor a β (spectralLine δ y j) =
        (∏ i, Complex.Gamma (ell i-(c:ℂ)-(y j:ℂ)*Complex.I)) *
          (Complex.Gamma ((c:ℂ)+(y j:ℂ)*Complex.I) *
            Complex.Gamma (2*(b:ℂ)+(c:ℂ)+(y j:ℂ)*Complex.I))^(n+1) := by
    have hA (i : Fin (n+2)) : a i-spectralLine δ y j = ell i-(c:ℂ)-(y j:ℂ)*Complex.I := by
      unfold a spectralLine finiteVerticalPoint δ
      push_cast
      ring
    have hB (i : Fin (n+1)) : β i+spectralLine δ y j = 2*(b:ℂ)+(c:ℂ)+(y j:ℂ)*Complex.I := by
      unfold β spectralLine finiteVerticalPoint δ
      push_cast
      ring
    have hC (i : Fin (n+1)) : -β i+spectralLine δ y j = (c:ℂ)+(y j:ℂ)*Complex.I := by
      unfold β spectralLine finiteVerticalPoint δ
      push_cast
      ring
    simp only [mixedBarnesCoordinateFactor,hA,hB,hC,prod_const,card_univ,Fintype.card_fin,mul_pow]
    ring
  have hPair (y : Fin (n+1) → ℝ) (q : Fin (n+1) × Fin (n+1)) :
      spectralLine δ y q.1+spectralLine δ y q.2 =
        2*(b:ℂ)+2*(c:ℂ)+(↑(y q.1+y q.2):ℂ)*Complex.I := by
    unfold spectralLine finiteVerticalPoint δ
    push_cast
    ring
  have hV : mixedBarnesGammaValue a β =
      (∏ i, (Complex.Gamma (ell i)*Complex.Gamma (ell i+2*(b:ℂ)))^(n+1)) /
        (∏ q ∈ spectrumPairs (n+2), Complex.Gamma (ell q.1+ell q.2+2*(b:ℂ))) := by
    have hN (i : Fin (n+2)) (j : Fin (n+1)) :
        a i+β j = ell i+2*(b:ℂ) ∧ a i-β j = ell i := by
      unfold a β
      constructor <;> ring
    have hD (q : Fin (n+2) × Fin (n+2)) : a q.1+a q.2 = ell q.1+ell q.2+2*(b:ℂ) := by
      unfold a
      ring
    simp only [mixedBarnesGammaValue,(hN _ _).1,(hN _ _).2,hD,prod_const,card_univ,Fintype.card_fin]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [mul_comm (Complex.Gamma (ell i+2*(b:ℂ)))]
  exact hV ▸ (by simpa only [hCoordinate,hPair,spectralLine] using h)

end HalfSpaceKPZ.Polymer
