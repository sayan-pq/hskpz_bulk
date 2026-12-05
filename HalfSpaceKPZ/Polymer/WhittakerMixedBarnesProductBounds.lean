module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesProductEnvelope
public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesCompanionRecurrence
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Absolute convergence of the mixed Barnes densities -/

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private abbrev spectralRadius {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, |y i|
private abbrev spectralScale {n : ℕ} (y : Fin n → ℝ) : ℝ := 1+spectralRadius y
private abbrev verticalSpectral {n : ℕ} (δ : ℝ) (y : Fin n → ℝ) : Fin n → ℂ :=
  finiteVerticalPoint (fun _ ↦ δ) y

private theorem abs_coordinate_le_radius {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    |y i| ≤ spectralRadius y := by
  exact single_le_sum (f := fun j ↦ |y j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)

private theorem abs_pair_sum_le_radius {n : ℕ} (y : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    |y i|+|y j| ≤ spectralRadius y := by
  classical
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have h := single_le_sum (s := univ.erase i) (fun (k : Fin n) _ ↦ abs_nonneg (y k)) hj
  change |y i|+|y j| ≤ ∑ k, |y k|
  rw [← sum_erase_add _ _ (mem_univ i)]
  linarith

private theorem abs_sum_coordinate_le_radius {n : ℕ} (y : Fin n → ℝ) :
    |∑ i, y i| ≤ spectralRadius y := Finset.abs_sum_le_sum_abs _ _

private theorem verticalSpectral_add {n : ℕ} (δ : ℝ) (y : Fin n → ℝ) (i j : Fin n) :
    verticalSpectral δ y i+verticalSpectral δ y j = (2*δ:ℝ)+(↑(y i+y j):ℂ)*Complex.I := by
  unfold verticalSpectral finiteVerticalPoint
  push_cast
  ring

private theorem verticalSpectral_sub {n : ℕ} (δ : ℝ) (y : Fin n → ℝ) (i j : Fin n) :
    verticalSpectral δ y i-verticalSpectral δ y j = (↑(y i-y j):ℂ)*Complex.I := by
  unfold verticalSpectral finiteVerticalPoint
  push_cast
  ring

private theorem spectralScale_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ spectralScale y := by
  have h : 0 ≤ spectralRadius y := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

private theorem coordinateGammaEnvelope {p m : ℕ} (a : Fin p → ℂ) (β : Fin m → ℂ)
    {δ : ℝ} (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) (i : Fin m) :
    BarnesProductEnvelope spectralScale (fun y : Fin m → ℝ ↦ -((p:ℝ)+2*m)*|y i|)
      (fun y ↦ mixedBarnesCoordinateFactor a β (verticalSpectral δ y i)) := by
  have hA : BarnesProductEnvelope spectralScale (fun y : Fin m → ℝ ↦ ∑ _ : Fin p, -|y i|)
      (fun y ↦ ∏ j, Complex.Gamma (a j-verticalSpectral δ y i)) := by
    apply BarnesProductEnvelope.prod univ
    intro j _
    have hh (y : Fin m → ℝ) : a j-verticalSpectral δ y i = a j-(δ:ℂ)+((↑(-y i):ℂ)*Complex.I) := by
      unfold verticalSpectral finiteVerticalPoint
      push_cast
      ring
    simp_rw [hh]
    have h := BarnesProductEnvelope.gamma (B := spectralScale) (c := a j-(δ:ℂ))
      (y := fun y : Fin m → ℝ ↦ -y i) (fun y ↦ by
        simpa only [abs_neg] using add_le_add_right (abs_coordinate_le_radius y i) 1) (by simpa using sub_pos.mpr (ha j))
    simpa only [abs_neg] using h
  have hB (e : ℂ) (hb : ∀ j, -δ < (e*β j).re) :
      BarnesProductEnvelope spectralScale (fun y : Fin m → ℝ ↦ ∑ _ : Fin m, -|y i|)
        (fun y ↦ ∏ j, Complex.Gamma (e*β j+verticalSpectral δ y i)) := by
    apply BarnesProductEnvelope.prod univ
    intro j _
    have hh (y : Fin m → ℝ) : e*β j+verticalSpectral δ y i = e*β j+(δ:ℂ)+(↑(y i):ℂ)*Complex.I := by
      unfold verticalSpectral finiteVerticalPoint
      ring
    simp_rw [hh]
    exact BarnesProductEnvelope.gamma (fun y ↦ add_le_add_right (abs_coordinate_le_radius y i) 1)
      (by simp only [Complex.add_re,Complex.ofReal_re]; linarith [hb j])
  have hPos := hB 1 (fun j ↦ by simpa only [one_mul] using (abs_lt.mp (hβ j)).1)
  have hNeg := hB (-1) (fun j ↦ by
    rw [neg_one_mul,Complex.neg_re]
    exact neg_lt_neg (abs_lt.mp (hβ j)).2)
  simp only [one_mul,neg_one_mul] at hPos hNeg
  have h := BarnesProductEnvelope.mul spectralScale_nonneg hA
    (BarnesProductEnvelope.mul spectralScale_nonneg hPos hNeg)
  refine (h.rate_mono spectralScale_nonneg (fun y ↦ ?_))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring_nf
  rfl

private theorem pairGammaEnvelope {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {i j : Fin (n+1)} (hij : i ≠ j)
    (cancel : Bool) :
    BarnesProductEnvelope spectralScale (fun y : Fin (n+1) → ℝ ↦ 3*(|y i|+|y j|))
      (fun y ↦ (((verticalSpectral δ y i-verticalSpectral δ y j)^(if cancel then 0 else 1) *
        Complex.sin ((π:ℂ)*(verticalSpectral δ y i-verticalSpectral δ y j)))/(-(π:ℂ))) *
        (Complex.Gamma (verticalSpectral δ y i+verticalSpectral δ y j))⁻¹) := by
  have hB (y : Fin (n+1) → ℝ) : 1+|y i-y j| ≤ spectralScale y :=
    add_le_add_right ((abs_sub_le (y i) 0 (y j)).trans (by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_pair_sum_le_radius y hij)) 1
  have hE : BarnesProductEnvelope spectralScale (fun _ ↦ 0)
      (fun y : Fin (n+1) → ℝ ↦ (((↑(y i-y j):ℂ)*Complex.I)^(if cancel then 0 else 1))/(-(π:ℂ))) := by
    have hπ := BarnesProductEnvelope.of_constant_norm_bound (B := spectralScale) (f :=
      fun _ : Fin (n+1) → ℝ ↦ (-(π:ℂ))⁻¹) (C := ‖(-(π:ℂ))⁻¹‖+1) (by positivity)
      (fun _ ↦ le_add_of_nonneg_right zero_le_one)
    cases cancel
    · have h := BarnesProductEnvelope.linear (c := 0) hB
      simp only [zero_add] at h
      simpa only [Bool.false_eq_true,ite_false,pow_one,add_zero,div_eq_mul_inv] using
        BarnesProductEnvelope.mul spectralScale_nonneg h hπ
    · simpa only [ite_true,pow_zero,one_div] using hπ
  have hS : BarnesProductEnvelope spectralScale (fun y : Fin (n+1) → ℝ ↦ 2*|y i-y j|)
      (fun y ↦ Complex.sin ((π:ℂ)*((↑(y i-y j):ℂ)*Complex.I))) := by
    simpa only [zero_add] using (BarnesProductEnvelope.sine (B := spectralScale) (c := 0)
      (y := fun y : Fin (n+1) → ℝ ↦ y i-y j))
  have hG : BarnesProductEnvelope spectralScale (fun y : Fin (n+1) → ℝ ↦ |y i+y j|)
      (fun y ↦ (Complex.Gamma ((2*δ:ℝ)+(↑(y i+y j):ℂ)*Complex.I))⁻¹) :=
    BarnesProductEnvelope.gamma_inv (fun y ↦ add_le_add_right ((abs_add_le _ _).trans
      (abs_pair_sum_le_radius y hij)) 1) (by simpa using mul_pos (by norm_num : (0:ℝ)<2) hδ)
  have h := BarnesProductEnvelope.mul spectralScale_nonneg
    (BarnesProductEnvelope.mul spectralScale_nonneg hE hS) hG
  have h' := h.rate_mono spectralScale_nonneg (s := fun y ↦ 3*(|y i|+|y j|)) (fun y ↦ by
    have hd := abs_sub_le (y i) 0 (y j)
    simp only [sub_zero,zero_sub,abs_neg] at hd
    linarith [abs_add_le (y i) (y j)])
  simp_rw [verticalSpectral_add,verticalSpectral_sub]
  convert h' using 1
  funext y
  ring

/-- Uniform polynomial control with the sharp net rate from the
coordinate and pair Gamma families of the mixed Barnes integrand. -/
theorem mixedBarnesProduct_envelope {p n : ℕ} (a : Fin p → ℂ) (β : Fin (n+1) → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    BarnesProductEnvelope (fun y ↦ 1+∑ i, |y i|) (fun y ↦ ((n:ℝ)-p-2)*(∑ i, |y i|))
      (fun y ↦ mixedBarnesProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)) := by
  unfold mixedBarnesProduct
  have hA := BarnesProductEnvelope.prod (B := spectralScale) univ fun i _ ↦
    coordinateGammaEnvelope a β ha hβ i
  have hG := BarnesProductEnvelope.prod (B := spectralScale) (spectrumPairs (n+1)) fun i hi ↦
    (by simpa only [mixedBarnesPairFactor,Bool.false_eq_true,ite_false,pow_one] using
      pairGammaEnvelope hδ ((mem_filter.mp hi).2.ne) false : BarnesProductEnvelope spectralScale
        (fun y ↦ 3*(|y i.1|+|y i.2|))
        (fun y ↦ mixedBarnesPairFactor (verticalSpectral δ y i.1) (verticalSpectral δ y i.2)))
  have h := BarnesProductEnvelope.mul spectralScale_nonneg hA hG
  refine h.rate_mono spectralScale_nonneg fun y ↦ ?_
  rw [← mul_sum,← mul_sum,sum_spectrumPairs_coordinates (fun i ↦ |y i|)]
  push_cast
  ring_nf
  rfl

private theorem companionTotal_re_gt {n : ℕ} (a : Fin (n+3) → ℂ) {δ : ℝ}
    (ha : ∀ j, δ < (a j).re) :
    2*δ < ((∑ i, a i)-(((n+1:ℕ):ℝ)*δ:ℝ)).re := by
  have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (n+3)))) univ_nonempty (fun j _ ↦ ha j)
  have hRe : (∑ j, a j).re=∑ j, (a j).re := by
    simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM a univ
  simp only [Complex.sub_re,Complex.ofReal_re,hRe]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h ⊢
  linarith

private theorem companionTotal_eq {n : ℕ} (a : Fin (n+3) → ℂ) (δ : ℝ) (y : Fin (n+1) → ℝ) :
    (∑ i, a i)-(∑ j, verticalSpectral δ y j) =
      (∑ i, a i)-(((n+1:ℕ):ℝ)*δ:ℝ)+(↑(-(∑ j, y j)):ℂ)*Complex.I := by
  unfold verticalSpectral finiteVerticalPoint
  push_cast
  rw [sum_add_distrib,← sum_mul]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

private theorem totalGammaEnvelope {n : ℕ} (a : Fin (n+3) → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) :
    BarnesProductEnvelope spectralScale (fun y : Fin (n+1) → ℝ ↦ spectralRadius y)
      (fun y ↦ (Complex.Gamma ((∑ i, a i)-(∑ j, verticalSpectral δ y j)))⁻¹) := by
  let c := (∑ i, a i)-(((n+1:ℕ):ℝ)*δ:ℝ)
  have hc : 0 < c.re := (by positivity : 0 < 2*δ).trans (companionTotal_re_gt a ha)
  simp_rw [companionTotal_eq]
  have h := BarnesProductEnvelope.gamma_inv (B := spectralScale)
    (y := fun y : Fin (n+1) → ℝ ↦ -(∑ j, y j))
    (fun y ↦ add_le_add_right ((abs_neg _).trans_le (abs_sum_coordinate_le_radius y)) 1) hc
  exact h.rate_mono spectralScale_nonneg fun y ↦ (abs_neg _).trans_le (abs_sum_coordinate_le_radius y)

/-- The single total reciprocal Gamma of the companion is compensated
by its extra negative Gamma factor for each coordinate. -/
theorem mixedBarnesCompanionProduct_envelope {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    BarnesProductEnvelope (fun y ↦ 1+∑ i, |y i|) (fun y ↦ -4*(∑ i, |y i|))
      (fun y ↦ mixedBarnesCompanionProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)) := by
  unfold mixedBarnesCompanionProduct
  have h := BarnesProductEnvelope.mul spectralScale_nonneg (mixedBarnesProduct_envelope a β hδ ha hβ)
    (totalGammaEnvelope a hδ ha)
  refine h.rate_mono spectralScale_nonneg fun y ↦ ?_
  push_cast
  ring_nf
  rfl


/-- Gamma is continuous along a continuous family in the positive
half-plane. -/
theorem continuous_Gamma_comp_of_re_pos {Ω : Type*} [TopologicalSpace Ω] {g : Ω → ℂ}
    (hg : Continuous g) (h : ∀ x, 0 < (g x).re) : Continuous (fun x ↦ Complex.Gamma (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (Complex.continuousAt_Gamma _ (fun k hk ↦ ?_)).comp' hg.continuousAt
  have hx := h x
  rw [hk,Complex.neg_re,Complex.natCast_re] at hx
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem verticalSpectral_re {m : ℕ} (δ : ℝ) (y : Fin m → ℝ) (i : Fin m) :
    (verticalSpectral δ y i).re = δ := by
  simp [verticalSpectral,finiteVerticalPoint,Complex.mul_re]

private theorem continuous_verticalSpectral {m : ℕ} (δ : ℝ) (i : Fin m) :
    Continuous (fun y : Fin m → ℝ ↦ verticalSpectral δ y i) := by
  unfold verticalSpectral finiteVerticalPoint
  fun_prop

/-- The raw mixed Barnes kernel is measurable on each common vertical
contour satisfying the Gamma strip conditions. -/
theorem measurable_mixedBarnesProduct {p n : ℕ} (a : Fin p → ℂ) (β : Fin (n+1) → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    Measurable (fun y ↦ mixedBarnesProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)) := by
  unfold mixedBarnesProduct mixedBarnesCoordinateFactor mixedBarnesPairFactor
  apply Measurable.mul
  · apply Finset.measurable_fun_prod
    intro i _
    have hz := continuous_verticalSpectral δ i
    apply Measurable.mul
    · apply Finset.measurable_fun_prod
      intro j _
      exact (continuous_Gamma_comp_of_re_pos (g := fun y ↦ a j-verticalSpectral δ y i)
          (continuous_const.sub hz) (fun y ↦ by
        simpa only [Complex.sub_re,verticalSpectral_re] using sub_pos.mpr (ha j))).measurable
    · apply Measurable.mul
      · apply Finset.measurable_fun_prod
        intro j _
        exact (continuous_Gamma_comp_of_re_pos (g := fun y ↦ β j+verticalSpectral δ y i)
          (continuous_const.add hz) (fun y ↦ by
          simp only [Complex.add_re,verticalSpectral_re]
          linarith [(abs_lt.mp (hβ j)).1])).measurable
      · apply Finset.measurable_fun_prod
        intro j _
        exact (continuous_Gamma_comp_of_re_pos (g := fun y ↦ -β j+verticalSpectral δ y i)
          (continuous_const.add hz) (fun y ↦ by
          simp only [Complex.add_re,Complex.neg_re,verticalSpectral_re]
          linarith [(abs_lt.mp (hβ j)).2])).measurable
  · apply Finset.measurable_fun_prod
    intro i _
    have hx := continuous_verticalSpectral δ i.1
    have hy := continuous_verticalSpectral δ i.2
    apply Measurable.mul
    · have h : Continuous (fun y ↦ verticalSpectral δ y i.1-verticalSpectral δ y i.2) := hx.sub hy
      have hS : Continuous (fun y ↦ Complex.sin ((π:ℂ)*(verticalSpectral δ y i.1-verticalSpectral δ y i.2))) :=
        Complex.continuous_sin.comp (continuous_const.mul h)
      exact (h.mul hS).measurable.div_const _
    · exact (continuous_Gamma_comp_of_re_pos (g := fun y ↦ verticalSpectral δ y i.1+verticalSpectral δ y i.2)
      (hx.add hy) (fun y ↦ by
        simp only [Complex.add_re,verticalSpectral_re]
        positivity)).measurable.inv

private theorem measurable_mixedBarnesCompanionProduct {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    Measurable (fun y ↦ mixedBarnesCompanionProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)) := by
  unfold mixedBarnesCompanionProduct
  apply (measurable_mixedBarnesProduct a β hδ ha hβ).mul
  have hZ : Continuous (fun y : Fin (n+1) → ℝ ↦ (∑ i, a i)-(∑ j, verticalSpectral δ y j)) :=
    continuous_const.sub (continuous_finsetSum _ fun j _ ↦ continuous_verticalSpectral δ j)
  exact (continuous_Gamma_comp_of_re_pos hZ (fun y ↦ by
    rw [companionTotal_eq]
    simpa [Complex.mul_re] using (by positivity : 0 < 2*δ).trans (companionTotal_re_gt a ha))).measurable.inv

/-- The normalized mixed Barnes product contour is absolutely convergent. -/
theorem integrable_mixedBarnesProduct {n : ℕ} (a : Fin (n+2) → ℂ) (β : Fin (n+1) → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    Integrable (fun y ↦ mixedBarnesProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)) := by
  refine BarnesProductEnvelope.integrable (measurable_mixedBarnesProduct a β hδ ha hβ).aestronglyMeasurable
    (by norm_num : 0 < (4:ℝ)) ?_
  apply (mixedBarnesProduct_envelope a β hδ ha hβ).rate_mono spectralScale_nonneg
  intro y
  push_cast
  ring_nf
  rfl

/-- The companion mixed Barnes product contour is absolutely convergent. -/
theorem integrable_mixedBarnesCompanionProduct {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    Integrable (fun y ↦ mixedBarnesCompanionProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)) :=
  BarnesProductEnvelope.integrable (measurable_mixedBarnesCompanionProduct a β hδ ha hβ).aestronglyMeasurable
    (by norm_num : 0 < (4:ℝ)) (mixedBarnesCompanionProduct_envelope a β hδ ha hβ)


private def pairDiffDivisor {m : ℕ} (i : Fin m) (z : Fin m → ℂ) (j k : Fin m) : ℂ :=
  if j=i then z j-z k else if k=i then z k-z j else 1

private theorem prod_pairDiffDivisor {n : ℕ} (i : Fin (n+1)) (z : Fin (n+1) → ℂ) :
    (∏ p ∈ spectrumPairs (n+1), pairDiffDivisor i z p.1 p.2) =
      ∏ j ∈ univ.erase i, (z i-z j) := by
  rw [← prod_filter_mul_prod_filter_not (spectrumPairs (n+1)) (fun p ↦ p.1=i ∨ p.2=i)]
  have hSym (j k : Fin (n+1)) : pairDiffDivisor i z j k = pairDiffDivisor i z k j := by
    by_cases hj : j=i <;> by_cases hk : k=i <;> simp [pairDiffDivisor,hj,hk]
  have hOne : (∏ p ∈ (spectrumPairs (n+1)).filter (fun p ↦ ¬(p.1=i ∨ p.2=i)),
      pairDiffDivisor i z p.1 p.2) = 1 := by
    apply prod_eq_one
    intro p hp
    have h := not_or.mp (mem_filter.mp hp).2
    simp only [pairDiffDivisor,ite_eq_right h.1,ite_eq_right h.2]
  rw [hOne,mul_one,prod_incident_spectrumPairs i _ hSym]
  exact prod_congr rfl fun j _ ↦ by simp [pairDiffDivisor]

private theorem pairGammaEnvelope_divisor {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {j k : Fin (n+1)}
    (hjk : j ≠ k) (i : Fin (n+1)) :
    BarnesProductEnvelope spectralScale (fun y : Fin (n+1) → ℝ ↦ 3*(|y j|+|y k|))
      (fun y ↦ mixedBarnesPairFactor (verticalSpectral δ y j) (verticalSpectral δ y k) /
        pairDiffDivisor i (verticalSpectral δ y) j k) := by
  by_cases hI : j=i ∨ k=i
  · obtain ⟨C,hC,c,hB⟩ := pairGammaEnvelope hδ hjk true
    refine ⟨C,hC,c,fun y ↦ ?_⟩
    let x := verticalSpectral δ y j
    let z := verticalSpectral δ y k
    let S := Complex.sin ((π:ℂ)*(x-z))/(-(π:ℂ))*(Complex.Gamma (x+z))⁻¹
    have hNorm : ‖pairDiffDivisor i (verticalSpectral δ y) j k‖ = ‖x-z‖ := by
      rcases hI with hJ|hK
      · simp [pairDiffDivisor,hJ,x,z]
      · have hn : j ≠ i := hK ▸ hjk
        simp only [pairDiffDivisor,ite_eq_right hn,hK,ite_true,x,z,norm_sub_rev]
    have hF : mixedBarnesPairFactor x z = (x-z)*S := by
      unfold mixedBarnesPairFactor S
      ring
    change ‖mixedBarnesPairFactor x z / pairDiffDivisor i (verticalSpectral δ y) j k‖ ≤ _
    rw [hF,norm_div,norm_mul,hNorm]
    have hE : ‖x-z‖*‖S‖/‖x-z‖ ≤ ‖S‖ := by
      by_cases h : ‖x-z‖ = 0
      · simp [h]
      · rw [mul_comm, mul_div_cancel_right₀ _ h]
    refine hE.trans ?_
    simpa only [ite_true,pow_zero,one_mul,S,x,z] using hB y
  · have hN := not_or.mp hI
    simpa only [mixedBarnesPairFactor,Bool.false_eq_true,ite_false,pow_one,pairDiffDivisor,
      ite_eq_right hN.1,ite_eq_right hN.2,div_one] using
      pairGammaEnvelope hδ hjk false

private theorem mixedBarnesCompanionEnvelope_cancel {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    (i : Fin (n+1)) {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    BarnesProductEnvelope spectralScale (fun y : Fin (n+1) → ℝ ↦ -4*spectralRadius y)
      (fun y ↦ mixedBarnesCompanionProduct a β (verticalSpectral δ y) /
        (∏ j ∈ univ.erase i, (verticalSpectral δ y i-verticalSpectral δ y j))) := by
  have hA := BarnesProductEnvelope.prod (B := spectralScale) univ fun j _ ↦
    coordinateGammaEnvelope a β ha hβ j
  have hG := BarnesProductEnvelope.prod (B := spectralScale) (spectrumPairs (n+1)) fun j hj ↦
    pairGammaEnvelope_divisor hδ ((mem_filter.mp hj).2.ne) i
  have h := BarnesProductEnvelope.mul spectralScale_nonneg
    (BarnesProductEnvelope.mul spectralScale_nonneg hA hG) (totalGammaEnvelope a hδ ha)
  have h' := h.rate_mono spectralScale_nonneg (s := fun y ↦ -4*spectralRadius y) fun y ↦ by
    rw [← mul_sum,← mul_sum,sum_spectrumPairs_coordinates (fun j ↦ |y j|)]
    push_cast
    ring_nf
    rfl
  convert h' using 1
  funext y
  unfold mixedBarnesCompanionProduct mixedBarnesProduct
  rw [prod_div_distrib,prod_pairDiffDivisor]
  ring

private theorem verticalSpectral_linear_envelope {n : ℕ} (c : ℂ) (δ : ℝ) (i : Fin (n+1)) :
    BarnesProductEnvelope spectralScale (fun _ ↦ 0) (fun y ↦ c+verticalSpectral δ y i) ∧
    BarnesProductEnvelope spectralScale (fun _ ↦ 0) (fun y ↦ c-verticalSpectral δ y i) := by
  have hA (y : Fin (n+1) → ℝ) : c+verticalSpectral δ y i = c+(δ:ℂ)+(↑(y i):ℂ)*Complex.I := by
    unfold verticalSpectral finiteVerticalPoint
    ring
  have hB (y : Fin (n+1) → ℝ) : c-verticalSpectral δ y i = c-(δ:ℂ)+(↑(-y i):ℂ)*Complex.I := by
    unfold verticalSpectral finiteVerticalPoint
    push_cast
    ring
  constructor
  · simp_rw [hA]
    exact BarnesProductEnvelope.linear (fun y ↦ add_le_add_right (abs_coordinate_le_radius y i) 1)
  · simp_rw [hB]
    apply BarnesProductEnvelope.linear
    intro y
    simp only [abs_neg]
    exact add_le_add_right (abs_coordinate_le_radius y i) 1

private theorem verticalSpectral_square_envelope {n : ℕ} (c : ℂ) (δ : ℝ) (i : Fin (n+1)) :
    BarnesProductEnvelope spectralScale (fun _ ↦ 0) (fun y ↦ c^2-(verticalSpectral δ y i)^2) := by
  obtain ⟨hA,hB⟩ := verticalSpectral_linear_envelope c δ i
  have h := BarnesProductEnvelope.mul spectralScale_nonneg hA hB
  simp only [add_zero] at h
  convert h using 1
  funext y
  ring

private theorem mixedBarnesCompanionUnshiftedTerm_envelope {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    (A : ℂ) (i : Fin (n+1)) {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    BarnesProductEnvelope spectralScale (fun y : Fin (n+1) → ℝ ↦ -4*spectralRadius y)
      (fun y ↦ mixedBarnesCompanionUnshiftedTerm a β A i (verticalSpectral δ y)) := by
  have hC := mixedBarnesCompanionEnvelope_cancel a β i hδ ha hβ
  have hT := BarnesProductEnvelope.prod (univ.erase i) fun j _ ↦ verticalSpectral_square_envelope A δ j
  have hA := BarnesProductEnvelope.prod univ fun j _ ↦ (verticalSpectral_linear_envelope (a j) δ i).2
  have hS : BarnesProductEnvelope spectralScale (fun _ ↦ 0)
      (fun y : Fin (n+1) → ℝ ↦ ((∑ j, a j)-(∑ j, verticalSpectral δ y j))⁻¹) := by
    simp_rw [companionTotal_eq]
    exact BarnesProductEnvelope.linear_inv ((by positivity : 0 < 2*δ).trans (companionTotal_re_gt a ha))
  have h := BarnesProductEnvelope.mul spectralScale_nonneg
    (BarnesProductEnvelope.mul spectralScale_nonneg (BarnesProductEnvelope.mul spectralScale_nonneg hT hC) hA) hS
  simp only [sum_const_zero,zero_add,add_zero] at h
  convert h using 1
  funext y
  unfold mixedBarnesCompanionUnshiftedTerm
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem mixedBarnesCompanionShiftedTerm_envelope {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    (A : ℂ) (i : Fin (n+1)) {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    BarnesProductEnvelope spectralScale (fun y : Fin (n+1) → ℝ ↦ -4*spectralRadius y)
      (fun y ↦ mixedBarnesCompanionShiftedTerm a β A i (verticalSpectral δ y)) := by
  have hC := mixedBarnesCompanionEnvelope_cancel a β i hδ ha hβ
  have hT := BarnesProductEnvelope.prod (univ.erase i) fun j _ ↦ verticalSpectral_square_envelope A δ j
  have hA : BarnesProductEnvelope spectralScale (fun _ ↦ 0)
      (fun y ↦ ∏ j, ((verticalSpectral δ y i)^2-(β j)^2)) := by
    have h := BarnesProductEnvelope.prod univ fun j _ ↦ verticalSpectral_square_envelope (β j) δ i
    simp only [sum_const_zero] at h
    obtain ⟨C,hC,k,hB⟩ := h
    refine ⟨C,hC,k,fun y ↦ ?_⟩
    convert hB y using 1
    simp only [norm_prod]
    exact prod_congr rfl fun j _ ↦ norm_sub_rev _ _
  have hS : BarnesProductEnvelope spectralScale (fun _ ↦ 0)
      (fun y ↦ (∏ j ∈ univ.erase i, (verticalSpectral δ y i+verticalSpectral δ y j))⁻¹) := by
    simp_rw [← prod_inv_distrib,verticalSpectral_add]
    have h : ∀ j ∈ univ.erase i, BarnesProductEnvelope spectralScale (fun _ ↦ 0)
        (fun y : Fin (n+1) → ℝ ↦ ((2*δ:ℝ)+(↑(y i+y j):ℂ)*Complex.I)⁻¹) :=
      fun j _ ↦ BarnesProductEnvelope.linear_inv (by simpa using mul_pos (by norm_num : (0:ℝ)<2) hδ)
    simpa only [sum_const_zero] using BarnesProductEnvelope.prod (univ.erase i) h
  have h := BarnesProductEnvelope.mul spectralScale_nonneg
    (BarnesProductEnvelope.mul spectralScale_nonneg (BarnesProductEnvelope.mul spectralScale_nonneg hT hC) hA) hS
  simp only [sum_const_zero,zero_add,add_zero] at h
  convert h using 1
  funext y
  unfold mixedBarnesCompanionShiftedTerm
  simp_rw [show ∀ j : Fin (n+1), (verticalSpectral δ y i)^2-(verticalSpectral δ y j)^2 =
    (verticalSpectral δ y i-verticalSpectral δ y j)*(verticalSpectral δ y i+verticalSpectral δ y j) by
      intro j; ring,prod_mul_distrib,div_eq_mul_inv,mul_inv]
  ring

private theorem measurable_companion_polynomial {n : ℕ} (δ : ℝ) (A : ℂ) (i : Fin (n+1)) :
    Measurable (fun y ↦ ∏ j ∈ univ.erase i, (A^2-(verticalSpectral δ y j)^2)) := by
  apply Finset.measurable_fun_prod
  intro j _
  exact (continuous_const.sub ((continuous_verticalSpectral δ j).pow 2)).measurable

/-- Both rational expressions from the one-coordinate recurrence are
absolutely integrable on the full spectral space. -/
theorem integrable_mixedBarnesCompanionTerms {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    (A : ℂ) (i : Fin (n+1)) {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re) (hβ : ∀ j, |(β j).re| < δ) :
    Integrable (fun y ↦ mixedBarnesCompanionUnshiftedTerm a β A i (finiteVerticalPoint (fun _ ↦ δ) y)) ∧
    Integrable (fun y ↦ mixedBarnesCompanionShiftedTerm a β A i (finiteVerticalPoint (fun _ ↦ δ) y)) := by
  have hm := (measurable_companion_polynomial δ A i).mul (measurable_mixedBarnesCompanionProduct a β hδ ha hβ)
  have hδi := continuous_verticalSpectral δ i
  constructor
  · apply BarnesProductEnvelope.integrable _ (by norm_num : 0 < (4:ℝ))
      (mixedBarnesCompanionUnshiftedTerm_envelope a β A i hδ ha hβ)
    apply Measurable.aestronglyMeasurable
    unfold mixedBarnesCompanionUnshiftedTerm
    apply hm.mul
    apply Measurable.div
    · exact Finset.measurable_fun_prod univ fun j _ ↦ (continuous_const.sub hδi).measurable
    · apply Measurable.mul
      · exact Finset.measurable_fun_prod _ fun j _ ↦ (hδi.sub (continuous_verticalSpectral δ j)).measurable
      · exact (continuous_const.sub (continuous_finsetSum _ fun j _ ↦ continuous_verticalSpectral δ j)).measurable
  · apply BarnesProductEnvelope.integrable _ (by norm_num : 0 < (4:ℝ))
      (mixedBarnesCompanionShiftedTerm_envelope a β A i hδ ha hβ)
    apply Measurable.aestronglyMeasurable
    unfold mixedBarnesCompanionShiftedTerm
    apply hm.mul
    apply Measurable.div
    · exact Finset.measurable_fun_prod univ fun j _ ↦ ((hδi.pow 2).sub continuous_const).measurable
    · exact Finset.measurable_fun_prod _ fun j _ ↦
        ((hδi.pow 2).sub ((continuous_verticalSpectral δ j).pow 2)).measurable

/-- The companion shape recurrence is valid throughout its full positive
strip of absolute convergence. -/
theorem mixedBarnesCompanionIntegral_increment_last_of_strip {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) {δ : ℝ} (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ) :
    mixedBarnesCompanionIntegral (Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+1)) β δ =
      ((∏ j, ((a (Fin.last (n+2)))^2-(β j)^2))/
        (∏ j : Fin (n+2), (a j.castSucc+a (Fin.last (n+2)))))*mixedBarnesCompanionIntegral a β δ := by
  refine mixedBarnesCompanionIntegral_increment_last a β hδ ha hβ
    (fun i ↦ (integrable_mixedBarnesCompanionTerms a β _ i hδ ha hβ).1)
    (fun i ↦ (integrable_mixedBarnesCompanionTerms a β _ i hδ ha hβ).2)
    (integrable_mixedBarnesCompanionProduct a β hδ ha hβ) ?_
  apply integrable_mixedBarnesCompanionProduct _ β hδ _ hβ
  intro j
  by_cases hj : j=Fin.last (n+2)
  · subst j
    simp only [Function.update_self,Complex.add_re,Complex.one_re]
    linarith [ha (Fin.last (n+2))]
  · simpa only [Function.update_of_ne hj] using ha j

end HalfSpaceKPZ.Polymer
