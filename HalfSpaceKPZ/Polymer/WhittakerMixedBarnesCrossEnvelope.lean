module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesEnvelope
public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesProductBounds

/-! # Absolute convergence of the nested mixed Barnes integral -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

@[expose] def mixedBarnesSkewPair (w : ℂ) : ℂ :=
  w*Complex.sin ((π:ℂ)*w)/(-(π:ℂ))

/-- The joint integrand of the rank step: the ordinary rectangular
integral has one higher dimension than the mixed integral. -/
@[expose] def mixedBarnesCrossProduct {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) (b : ℂ)
    (z : Fin (n+2) → ℂ) (v : Fin (n+1) → ℂ) : ℂ :=
  ((∏ j, (∏ i, Complex.Gamma (a i-z j))*Complex.Gamma (b+z j)*Complex.Gamma (-b+z j)) *
    (∏ q ∈ spectrumPairs (n+2), mixedBarnesSkewPair (z q.1-z q.2))) *
  ((∏ k, ∏ l, Complex.Gamma (β l+v k)*Complex.Gamma (-β l+v k)) *
    (∏ q ∈ spectrumPairs (n+1), mixedBarnesPairFactor (v q.1) (v q.2))) *
  ∏ j, ∏ k, Complex.Gamma (z j-v k)

private abbrev CrossLines (n : ℕ) := (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
private abbrev rowRadius {d : ℕ} (x : Fin d → ℝ) := ∑ i, |x i|
private abbrev crossScale {n : ℕ} (x : CrossLines n) := 1+rowRadius x.1+rowRadius x.2
private abbrev withinDistance {d : ℕ} (x : Fin d → ℝ) :=
  ∑ q ∈ spectrumPairs d, |x q.1-x q.2|
private abbrev withinSum {d : ℕ} (x : Fin d → ℝ) :=
  ∑ q ∈ spectrumPairs d, |x q.1+x q.2|

private theorem crossScale_nonneg {n : ℕ} (x : CrossLines n) : 0 ≤ crossScale x := by
  unfold crossScale rowRadius
  positivity

private theorem abs_coord_le_rowRadius {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ rowRadius x :=
  single_le_sum (fun j _ ↦ abs_nonneg (x j)) (mem_univ i)

private theorem abs_two_coords_le_rowRadius {d : ℕ} (x : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) :
    |x i|+|x j| ≤ rowRadius x := by
  have h := single_le_sum (s := univ.erase i) (fun k _ ↦ abs_nonneg (x k))
    (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
  change _ ≤ ∑ k, |x k|
  rw [← sum_erase_add _ _ (mem_univ i)]
  linarith

private theorem withinDistance_le {d : ℕ} (x : Fin (d+1) → ℝ) :
    withinDistance x ≤ (d:ℝ)*rowRadius x := by
  rw [← sum_spectrumPairs_coordinates (fun i ↦ |x i|)]
  exact sum_le_sum fun q _ ↦ by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (x q.1) 0 (x q.2)

private theorem withinSum_le {d : ℕ} (x : Fin (d+1) → ℝ) :
    withinSum x ≤ (d:ℝ)*rowRadius x := by
  rw [← sum_spectrumPairs_coordinates (fun i ↦ |x i|)]
  exact sum_le_sum fun q _ ↦ abs_add_le _ _

private theorem orderedDistance_eq {d : ℕ} (x : Fin d → ℝ) :
    (∑ i, ∑ j, |x i-x j|) = 2*withinDistance x := by
  let F (q : Fin d × Fin d) := |x q.1-x q.2|
  change (∑ i, ∑ j, F (i,j)) = _
  rw [← Fintype.sum_prod_type F, sum_all_pairs_eq_sum_spectrumPairs F (fun i ↦ by simp [F])]
  unfold withinDistance
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  simp only [F,Prod.swap,abs_sub_comm (x q.2) (x q.1),two_mul]

private theorem crossRate_le {n : ℕ} (t : Fin (n+2) → ℝ) (s : Fin (n+1) → ℝ) :
    -((n:ℝ)+5)*rowRadius t+2*withinDistance t+
      (-2*((n:ℝ)+1)*rowRadius s+(2*withinDistance s+withinSum s))-
        (∑ j, ∑ k, |t j-s k|) ≤ -2*(rowRadius t+rowRadius s) := by
  have hCross := mixedBarnes_crossDistance_ge_within t s
  rw [orderedDistance_eq,orderedDistance_eq] at hCross
  have ht := withinDistance_le t
  push_cast at ht
  have hs := withinDistance_le s
  have hp := withinSum_le s
  have ht0 : 0 ≤ rowRadius t := sum_nonneg fun i _ ↦ abs_nonneg _
  linarith

private theorem skewPair_envelope {Ω : Type*} {B y : Ω → ℝ}
    (hB : ∀ x, 0 ≤ B x) (hy : ∀ x, 1+|y x| ≤ B x) :
    BarnesProductEnvelope B (fun x ↦ 2*|y x|)
      (fun x ↦ mixedBarnesSkewPair ((y x:ℂ)*Complex.I)) := by
  have hL := BarnesProductEnvelope.linear (c := 0) hy
  have hS := BarnesProductEnvelope.sine (B := B) (y := y) (c := 0)
  have hC := BarnesProductEnvelope.of_constant_norm_bound (B := B)
    (f := fun _ : Ω ↦ (-(π:ℂ))⁻¹) (C := ‖(-(π:ℂ))⁻¹‖+1) (by positivity)
    (fun _ ↦ le_add_of_nonneg_right zero_le_one)
  simpa only [mixedBarnesSkewPair,zero_add,add_zero,div_eq_mul_inv] using
    BarnesProductEnvelope.mul hB (BarnesProductEnvelope.mul hB hL hS) hC

/-- The cross-contour Barnes weight has exponential decay in the total
absolute size of both spectral rows. -/
private theorem mixedBarnesCrossProduct_envelope {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) (b : ℂ)
    {δt δs : ℝ} (hs : 0 < δs) (hst : δs < δt)
    (ha : ∀ i, δt < (a i).re) (hβ : ∀ i, |(β i).re| < δs) (hb : |b.re| < δt) :
    BarnesProductEnvelope crossScale (fun x : CrossLines n ↦ -2*(rowRadius x.1+rowRadius x.2))
      (fun x ↦ mixedBarnesCrossProduct a β b (finiteVerticalPoint (fun _ ↦ δt) x.1)
        (finiteVerticalPoint (fun _ ↦ δs) x.2)) := by
  let z (x : CrossLines n) := finiteVerticalPoint (fun _ ↦ δt) x.1
  let v (x : CrossLines n) := finiteVerticalPoint (fun _ ↦ δs) x.2
  have ht (j : Fin (n+2)) (x : CrossLines n) : 1+|x.1 j| ≤ crossScale x := by
    linarith [abs_coord_le_rowRadius x.1 j,show 0 ≤ rowRadius x.2 from sum_nonneg fun i _ ↦ abs_nonneg _]
  have hu (j : Fin (n+1)) (x : CrossLines n) : 1+|x.2 j| ≤ crossScale x := by
    linarith [abs_coord_le_rowRadius x.2 j,show 0 ≤ rowRadius x.1 from sum_nonneg fun i _ ↦ abs_nonneg _]
  have ht' {j k : Fin (n+2)} (hjk : j ≠ k) (x : CrossLines n) :
      1+|x.1 j-x.1 k| ≤ crossScale x := by
    have h := abs_sub_le (x.1 j) 0 (x.1 k)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [abs_two_coords_le_rowRadius x.1 hjk,show 0 ≤ rowRadius x.2 from sum_nonneg fun i _ ↦ abs_nonneg _]
  have hu' {j k : Fin (n+1)} (hjk : j ≠ k) (x : CrossLines n) :
      1+|x.2 j-x.2 k| ≤ crossScale x := by
    have h := abs_sub_le (x.2 j) 0 (x.2 k)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [abs_two_coords_le_rowRadius x.2 hjk,show 0 ≤ rowRadius x.1 from sum_nonneg fun i _ ↦ abs_nonneg _]
  have hOuter : BarnesProductEnvelope crossScale (fun x : CrossLines n ↦ -((n:ℝ)+5)*rowRadius x.1)
      (fun x ↦ ∏ j, (∏ i, Complex.Gamma (a i-z x j))*Complex.Gamma (b+z x j)*Complex.Gamma (-b+z x j)) := by
    have hGammaA (j : Fin (n+2)) : BarnesProductEnvelope crossScale
        (fun x : CrossLines n ↦ ∑ _ : Fin (n+3), -|x.1 j|) (fun x ↦ ∏ i, Complex.Gamma (a i-z x j)) := by
      apply BarnesProductEnvelope.prod univ
      intro i _
      have hh (x : CrossLines n) : a i-z x j = a i-(δt:ℂ)+((↑(-x.1 j):ℂ)*Complex.I) := by
        unfold z finiteVerticalPoint
        push_cast
        ring
      simp_rw [hh]
      simpa only [abs_neg] using BarnesProductEnvelope.gamma
        (c := a i-(δt:ℂ)) (y := fun x : CrossLines n ↦ -x.1 j)
        (fun x ↦ by simpa only [abs_neg] using ht j x)
        (by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr (ha i))
    have hGammaB (e : ℂ) (he : -δt < e.re) (j : Fin (n+2)) :
        BarnesProductEnvelope crossScale (fun x : CrossLines n ↦ -|x.1 j|)
          (fun x ↦ Complex.Gamma (e+z x j)) := by
      simpa only [z,finiteVerticalPoint,← add_assoc] using
        BarnesProductEnvelope.gamma (c := e+(δt:ℂ)) (ht j)
          (by simp only [Complex.add_re,Complex.ofReal_re]; linarith)
    have h := BarnesProductEnvelope.prod univ (fun j _ ↦ BarnesProductEnvelope.mul crossScale_nonneg
      (BarnesProductEnvelope.mul crossScale_nonneg (hGammaA j) (hGammaB b (abs_lt.mp hb).1 j))
      (hGammaB (-b) (by rw [Complex.neg_re]; linarith [(abs_lt.mp hb).2]) j))
    refine h.rate_mono crossScale_nonneg (fun x ↦ ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    rw [mul_sum]
    exact sum_le_sum fun j _ ↦ by ring_nf; rfl
  have hSkew : BarnesProductEnvelope crossScale (fun x : CrossLines n ↦ 2*withinDistance x.1)
      (fun x ↦ ∏ q ∈ spectrumPairs (n+2), mixedBarnesSkewPair (z x q.1-z x q.2)) := by
    rw [show (fun x : CrossLines n ↦ 2*withinDistance x.1) =
      (fun x ↦ ∑ q ∈ spectrumPairs (n+2), 2*|x.1 q.1-x.1 q.2|) from funext fun x ↦ mul_sum ..]
    apply BarnesProductEnvelope.prod
    intro q hq
    have hh (x : CrossLines n) : z x q.1-z x q.2 = ((↑(x.1 q.1-x.1 q.2):ℂ)*Complex.I) := by
      unfold z finiteVerticalPoint
      push_cast
      ring
    simpa only [hh] using skewPair_envelope crossScale_nonneg (ht' (mem_filter.mp hq).2.ne)
  have hInner : BarnesProductEnvelope crossScale (fun x : CrossLines n ↦ -2*((n:ℝ)+1)*rowRadius x.2)
      (fun x ↦ ∏ k, ∏ l, Complex.Gamma (β l+v x k)*Complex.Gamma (-β l+v x k)) := by
    have hGamma (e : ℂ) (he : -δs < e.re) (j : Fin (n+1)) :
        BarnesProductEnvelope crossScale (fun x : CrossLines n ↦ -|x.2 j|)
          (fun x ↦ Complex.Gamma (e+v x j)) := by
      simpa only [v,finiteVerticalPoint,← add_assoc] using
        BarnesProductEnvelope.gamma (c := e+(δs:ℂ)) (hu j)
          (by simp only [Complex.add_re,Complex.ofReal_re]; linarith)
    have h := BarnesProductEnvelope.prod univ (fun k _ ↦ BarnesProductEnvelope.prod univ
      (fun l _ ↦ BarnesProductEnvelope.mul crossScale_nonneg (hGamma (β l) (abs_lt.mp (hβ l)).1 k)
        (hGamma (-β l) (by rw [Complex.neg_re]; linarith [(abs_lt.mp (hβ l)).2]) k)))
    refine h.rate_mono crossScale_nonneg (fun x ↦ ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_sum]
    exact sum_le_sum fun j _ ↦ by ring_nf; rfl
  have hPairs : BarnesProductEnvelope crossScale (fun x : CrossLines n ↦
      2*withinDistance x.2+withinSum x.2) (fun x ↦ ∏ q ∈ spectrumPairs (n+1), mixedBarnesPairFactor (v x q.1) (v x q.2)) := by
    rw [show (fun x : CrossLines n ↦ 2*withinDistance x.2+withinSum x.2) =
      (fun x ↦ ∑ q ∈ spectrumPairs (n+1), (2*|x.2 q.1-x.2 q.2|+|x.2 q.1+x.2 q.2|)) from
        funext fun x ↦ by unfold withinDistance withinSum; rw [mul_sum,sum_add_distrib]]
    apply BarnesProductEnvelope.prod
    intro q hq
    have hne : q.1 ≠ q.2 := (mem_filter.mp hq).2.ne
    have hh (x : CrossLines n) : v x q.1-v x q.2 = ((↑(x.2 q.1-x.2 q.2):ℂ)*Complex.I) := by
      unfold v finiteVerticalPoint
      push_cast
      ring
    have hj (x : CrossLines n) : v x q.1+v x q.2 = ((2*δs:ℝ):ℂ)+((↑(x.2 q.1+x.2 q.2):ℂ)*Complex.I) := by
      unfold v finiteVerticalPoint
      push_cast
      ring
    have hInv := BarnesProductEnvelope.gamma_inv (B := crossScale) (c := ((2*δs:ℝ):ℂ))
      (y := fun x : CrossLines n ↦ x.2 q.1+x.2 q.2) (fun x ↦ by
        linarith [abs_add_le (x.2 q.1) (x.2 q.2),abs_two_coords_le_rowRadius x.2 hne,
          show 0 ≤ rowRadius x.1 from sum_nonneg fun i _ ↦ abs_nonneg _])
      (by rw [Complex.ofReal_re]; positivity)
    simpa only [mixedBarnesPairFactor,mixedBarnesSkewPair,hh,hj] using
      BarnesProductEnvelope.mul crossScale_nonneg (skewPair_envelope crossScale_nonneg (hu' hne)) hInv
  have hCross : BarnesProductEnvelope crossScale
      (fun x : CrossLines n ↦ -(∑ j, ∑ k, |x.1 j-x.2 k|))
      (fun x ↦ ∏ j, ∏ k, Complex.Gamma (z x j-v x k)) := by
    simp only [← sum_neg_distrib]
    apply BarnesProductEnvelope.prod univ
    intro j _
    apply BarnesProductEnvelope.prod univ
    intro k _
    have hh (x : CrossLines n) : z x j-v x k = ((δt-δs:ℝ):ℂ)+((↑(x.1 j-x.2 k):ℂ)*Complex.I) := by
      unfold z v finiteVerticalPoint
      push_cast
      ring
    simp_rw [hh]
    apply BarnesProductEnvelope.gamma _ (by simpa only [Complex.ofReal_re] using sub_pos.mpr hst)
    intro x
    have hd := abs_sub_le (x.1 j) 0 (x.2 k)
    simp only [sub_zero,zero_sub,abs_neg] at hd
    linarith [abs_coord_le_rowRadius x.1 j,abs_coord_le_rowRadius x.2 k]
  exact (BarnesProductEnvelope.mul crossScale_nonneg
    (BarnesProductEnvelope.mul crossScale_nonneg (BarnesProductEnvelope.mul crossScale_nonneg hOuter hSkew)
      (BarnesProductEnvelope.mul crossScale_nonneg hInner hPairs)) hCross).rate_mono
    crossScale_nonneg (fun x ↦ by simpa only [sub_eq_add_neg] using crossRate_le x.1 x.2)

private theorem measurable_mixedBarnesCrossProduct {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) (b : ℂ)
    {δt δs : ℝ} (hs : 0 < δs) (hst : δs < δt)
    (ha : ∀ i, δt < (a i).re) (hβ : ∀ i, |(β i).re| < δs) (hb : |b.re| < δt) :
    Measurable (fun x : CrossLines n ↦ mixedBarnesCrossProduct a β b
      (finiteVerticalPoint (fun _ ↦ δt) x.1) (finiteVerticalPoint (fun _ ↦ δs) x.2)) := by
  let z (j : Fin (n+2)) (x : CrossLines n) := finiteVerticalPoint (fun _ ↦ δt) x.1 j
  let v (k : Fin (n+1)) (x : CrossLines n) := finiteVerticalPoint (fun _ ↦ δs) x.2 k
  have mz (j : Fin (n+2)) : Continuous (z j) := by unfold z finiteVerticalPoint; fun_prop
  have mv (k : Fin (n+1)) : Continuous (v k) := by unfold v finiteVerticalPoint; fun_prop
  have hz (j : Fin (n+2)) (x : CrossLines n) : (z j x).re = δt := by simp [z,finiteVerticalPoint,Complex.mul_re]
  have hv (k : Fin (n+1)) (x : CrossLines n) : (v k x).re = δs := by simp [v,finiteVerticalPoint,Complex.mul_re]
  have mGammaAdd {g : CrossLines n → ℂ} (mg : Continuous g)
      (δ : ℝ) (hG : ∀ x, (g x).re = δ) (e : ℂ) (he : -δ < e.re) :
      Measurable (fun x ↦ Complex.Gamma (e+g x)) :=
    (continuous_Gamma_comp_of_re_pos (g := fun x ↦ e+g x) (continuous_const.add mg) (fun x ↦ by
      simp only [Complex.add_re,hG]; linarith)).measurable
  have mSkew {g : CrossLines n → ℂ} (mg : Continuous g) : Measurable (fun x ↦ mixedBarnesSkewPair (g x)) := by
    unfold mixedBarnesSkewPair
    exact (mg.mul (Complex.continuous_sin.comp (continuous_const.mul mg))).measurable.div_const _
  unfold mixedBarnesCrossProduct
  apply Measurable.mul
  · apply Measurable.mul
    · apply Measurable.mul
      · apply Finset.measurable_fun_prod
        intro j _
        apply Measurable.mul
        · apply Measurable.mul
          · apply Finset.measurable_fun_prod
            intro i _
            exact (continuous_Gamma_comp_of_re_pos (g := fun x ↦ a i-z j x)
              (continuous_const.sub (mz j)) (fun x ↦ by
              simpa only [Complex.sub_re,hz] using sub_pos.mpr (ha i))).measurable
          · exact mGammaAdd (mz j) δt (hz j) b (abs_lt.mp hb).1
        · exact mGammaAdd (mz j) δt (hz j) (-b) (by rw [Complex.neg_re]; linarith [(abs_lt.mp hb).2])
      · apply Finset.measurable_fun_prod
        intro q _
        exact mSkew ((mz q.1).sub (mz q.2))
    · apply Measurable.mul
      · apply Finset.measurable_fun_prod
        intro k _
        apply Finset.measurable_fun_prod
        intro l _
        exact (mGammaAdd (mv k) δs (hv k) (β l) (abs_lt.mp (hβ l)).1).mul
          (mGammaAdd (mv k) δs (hv k) (-β l) (by rw [Complex.neg_re]; linarith [(abs_lt.mp (hβ l)).2]))
      · apply Finset.measurable_fun_prod
        intro q _
        apply Measurable.mul
        · exact mSkew ((mv q.1).sub (mv q.2))
        · exact (continuous_Gamma_comp_of_re_pos (g := fun x ↦ v q.1 x+v q.2 x)
            ((mv q.1).add (mv q.2)) (fun x ↦ by
            simp only [Complex.add_re,hv]; positivity)).measurable.inv
  · apply Finset.measurable_fun_prod
    intro j _
    apply Finset.measurable_fun_prod
    intro k _
    exact (continuous_Gamma_comp_of_re_pos (g := fun x ↦ z j x-v k x) ((mz j).sub (mv k)) (fun x ↦ by
      simpa only [Complex.sub_re,hz,hv] using sub_pos.mpr hst)).measurable

/-- Absolute convergence of the joint Barnes integrand allows the two
spectral integrations in the rank step to be interchanged. -/
theorem integrable_mixedBarnesCrossProduct {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) (b : ℂ)
    {δt δs : ℝ} (hs : 0 < δs) (hst : δs < δt)
    (ha : ∀ i, δt < (a i).re) (hβ : ∀ i, |(β i).re| < δs) (hb : |b.re| < δt) :
    Integrable (fun x : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) ↦ mixedBarnesCrossProduct a β b
      (finiteVerticalPoint (fun _ ↦ δt) x.1) (finiteVerticalPoint (fun _ ↦ δs) x.2)) (volume.prod volume) := by
  obtain ⟨C,hC,k,hBound⟩ := mixedBarnesCrossProduct_envelope a β b hs hst ha hβ hb
  let G (d : ℕ) (x : Fin d → ℝ) := (1+rowRadius x)^k*exp (π/2*(-2*rowRadius x))
  have hG (d : ℕ) : Integrable (G d) := by
    simpa only [G,rowRadius,one_mul] using
      BarnesProductEnvelope.integrable_bound (J := Fin d) k (by norm_num : (0:ℝ) < 2) 1 zero_le_one
  apply (((hG (n+2)).mul_prod (hG (n+1))).const_mul C).mono'
    (measurable_mixedBarnesCrossProduct a β b hs hst ha hβ hb).aestronglyMeasurable
  refine ae_of_all _ fun x ↦ (hBound x).trans ?_
  have h₁ : 0 ≤ rowRadius x.1 := sum_nonneg (fun i _ ↦ abs_nonneg _)
  have h₂ : 0 ≤ rowRadius x.2 := sum_nonneg (fun i _ ↦ abs_nonneg _)
  have hB : crossScale x ≤ (1+rowRadius x.1)*(1+rowRadius x.2) := by
    change 1+rowRadius x.1+rowRadius x.2 ≤ _
    nlinarith [mul_nonneg h₁ h₂]
  change C*(crossScale x)^k*exp (π/2*(-2*(rowRadius x.1+rowRadius x.2))) ≤ C*(G _ x.1*G _ x.2)
  calc
    _ ≤ C*((1+rowRadius x.1)*(1+rowRadius x.2))^k*exp (π/2*(-2*(rowRadius x.1+rowRadius x.2))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (crossScale_nonneg x) hB _) hC.le) (exp_nonneg _)
    _ = _ := by
      unfold G
      rw [show π/2*(-2*(rowRadius x.1+rowRadius x.2)) =
        π/2*(-2*rowRadius x.1)+π/2*(-2*rowRadius x.2) by ring,exp_add,mul_pow]
      ring

end HalfSpaceKPZ.Polymer
