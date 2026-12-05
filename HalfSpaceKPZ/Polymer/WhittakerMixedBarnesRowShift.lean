module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesContour
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The regularized one-row shift of the mixed Barnes weights -/

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The contribution involving one spectral coordinate, with the other
coordinates `v` held fixed. The optional total-Gamma factor is represented
by the list of shapes `d`. -/
@[expose] noncomputable def mixedBarnesRowWeight {n k : ℕ} (a : Fin (n+2+k) → ℂ)
    (β : Fin (n+1) → ℂ) (v : Fin n → ℂ) (d : Fin k → ℂ) (z : ℂ) : ℂ :=
  ((∏ i, Complex.Gamma (a i-z))*((∏ i, Complex.Gamma (β i+z))*(∏ i, Complex.Gamma (-β i+z)))) *
    ((∏ i, (Complex.Gamma (v i+z))⁻¹)*(∏ i, (Complex.Gamma (d i-z))⁻¹)) *
      ∏ i, (z-v i)*Complex.sin ((π:ℂ)*(z-v i))/(-(π:ℂ))

/-- In the product moved across the strip, the first negative Gamma poles
and the diagonal factors of the Cauchy weights have already canceled. -/
@[expose] noncomputable def mixedBarnesRegularizedRow {n k : ℕ} (a : Fin (n+2+k) → ℂ)
    (β : Fin (n+1) → ℂ) (v : Fin n → ℂ) (d : Fin k → ℂ) (z : ℂ) : ℂ :=
  (-(π:ℂ))⁻¹^n * mixedBarnesGammaContourProduct (fun i ↦ a i+1)
    (Fin.addCases β (fun i ↦ -β i)) v (fun i ↦ d i+1) (fun i ↦ -v i) z

private theorem mixedBarnesRegularizedRow_eq {n k : ℕ} (a : Fin (n+2+k) → ℂ)
    (β : Fin (n+1) → ℂ) (v : Fin n → ℂ) (d : Fin k → ℂ) (z : ℂ) :
    mixedBarnesRegularizedRow a β v d z =
      ((∏ i, Complex.Gamma (a i+1-z))*((∏ i, Complex.Gamma (β i+z))*(∏ i, Complex.Gamma (-β i+z)))) *
        ((∏ i, (Complex.Gamma (v i+z))⁻¹)*(∏ i, (Complex.Gamma (d i+1-z))⁻¹)) *
          ∏ i, Complex.sin ((π:ℂ)*(z-v i))/(-(π:ℂ)) := by
  unfold mixedBarnesRegularizedRow mixedBarnesGammaContourProduct
  rw [Fin.prod_univ_add (fun i : Fin ((n+1)+(n+1)) ↦
    Complex.Gamma (Fin.addCases β (fun i ↦ -β i) i + z))]
  simp only [Fin.addCases_left,Fin.addCases_right]
  have hS (i : Fin n) : -v i+z = z-v i := by ring
  simp_rw [hS,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_eq_mul_inv,inv_pow]
  ring

/-- The regularized one-row contour move for both mixed Barnes integrals.
Every fixed spectral coordinate has real part `δ`, and each positive
Gamma shape stays in its strip during the unit shift. -/
theorem integral_mixedBarnesRegularizedRow_shift {n k : ℕ} (a : Fin (n+2+k) → ℂ)
    (β : Fin (n+1) → ℂ) (v : Fin n → ℂ) (d : Fin k → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ) (hv : ∀ i, (v i).re = δ)
    (hd : ∀ i, δ < (d i).re) :
    (∀ x ∈ Icc δ (δ+1), Integrable (fun y : ℝ ↦ mixedBarnesRegularizedRow a β v d ((x:ℂ)+(y:ℂ)*Complex.I))) ∧
    (∫ y : ℝ, mixedBarnesRegularizedRow a β v d (((δ+1:ℝ):ℂ)+(y:ℂ)*Complex.I)) =
      ∫ y : ℝ, mixedBarnesRegularizedRow a β v d ((δ:ℂ)+(y:ℂ)*Complex.I) := by
  have hae (i : Fin (n+2+k)) : δ+1 < (a i+1).re := by simp only [Complex.add_re,Complex.one_re]; linarith [ha i]
  let B : Fin ((n+1)+(n+1)) → ℂ := Fin.addCases β (fun j ↦ -β j)
  have hbe (i : Fin ((n+1)+(n+1))) : -δ < (B i).re := by
    refine Fin.addCases (motive := fun j ↦ -δ < (B j).re) ?_ ?_ i
    · intro j
      simp only [B,Fin.addCases_left]
      exact (abs_lt.mp (hβ j)).1
    · intro j
      simp only [B,Fin.addCases_right,Complex.neg_re]
      exact neg_lt_neg (abs_lt.mp (hβ j)).2
  have hve (i : Fin n) : -δ < (v i).re := by rw [hv]; linarith
  have hde (i : Fin k) : δ+1 < (d i+1).re := by simp only [Complex.add_re,Complex.one_re]; linarith [hd i]
  have h := integral_mixedBarnesGammaContourProduct_eq (fun i ↦ a i+1)
    B v (fun i ↦ d i+1) (fun i ↦ -v i)
    (by linarith : δ ≤ δ+1) hae hbe hve hde (by omega)
  refine ⟨fun x hx ↦ (h.1 x hx).const_mul _,?_⟩
  unfold mixedBarnesRegularizedRow
  simp only [integral_const_mul]
  exact congrArg ((-(π:ℂ))⁻¹^n * ·) h.2

/-- On the initial contour the regularized row is the mixed weight times
its negative-shape polynomial divided by the diagonal and total factors. -/
theorem mixedBarnesRegularizedRow_unshifted {n k : ℕ} (a : Fin (n+2+k) → ℂ)
    (β : Fin (n+1) → ℂ) (v : Fin n → ℂ) (d : Fin k → ℂ) {z : ℂ}
    (ha : ∀ i, z.re < (a i).re) (hd : ∀ i, z.re < (d i).re) (hv : ∀ i, z ≠ v i) :
    mixedBarnesRegularizedRow a β v d z = mixedBarnesRowWeight a β v d z *
      ((∏ i, (a i-z))/((∏ i, (z-v i))*(∏ i, (d i-z)))) := by
  have ha₀ (i : Fin (n+2+k)) : a i-z ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.zero_re] at h'
    linarith [ha i]
  have hd₀ (i : Fin k) : d i-z ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.zero_re] at h'
    linarith [hd i]
  have hA (i : Fin (n+2+k)) : Complex.Gamma (a i+1-z) = (a i-z)*Complex.Gamma (a i-z) := by
    rw [show a i+1-z = (a i-z)+1 by ring, Complex.Gamma_add_one _ (ha₀ i)]
  have hD (i : Fin k) : (Complex.Gamma (d i+1-z))⁻¹ = (d i-z)⁻¹*(Complex.Gamma (d i-z))⁻¹ := by
    rw [show d i+1-z = (d i-z)+1 by ring, Complex.Gamma_add_one _ (hd₀ i),mul_inv]
  rw [mixedBarnesRegularizedRow_eq]
  unfold mixedBarnesRowWeight
  simp_rw [hA,hD,prod_div_distrib,prod_mul_distrib,prod_inv_distrib,prod_const,card_univ,Fintype.card_fin]
  have hV : (∏ i, (z-v i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hv i)
  have hD' : (∏ i, (d i-z)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hd₀ i
  field_simp [hV,hD',Complex.ofReal_ne_zero.mpr pi_ne_zero]

/-- Recenter the translated contour on the original line. It replaces the
negative-shape polynomial by the product in the squared spectral
coordinate and leaves the optional total Gamma denominator in place. -/
theorem mixedBarnesRegularizedRow_shifted {n k : ℕ} (a : Fin (n+2+k) → ℂ)
    (β : Fin (n+1) → ℂ) (v : Fin n → ℂ) (d : Fin k → ℂ) {z : ℂ}
    (hβ : ∀ i, |(β i).re| < z.re) (hv : ∀ i, z ≠ v i ∧ 0 < (v i+z).re) :
    mixedBarnesRegularizedRow a β v d (z+1) = (-1:ℂ)^n * mixedBarnesRowWeight a β v d z *
      ((∏ i, (z^2-(β i)^2))/(∏ i, (z^2-(v i)^2))) := by
  have hA (i : Fin (n+2+k)) : a i+1-(z+1) = a i-z := by ring
  have hD (i : Fin k) : d i+1-(z+1) = d i-z := by ring
  have hPos (w : ℂ) (hw : -z.re < w.re) : Complex.Gamma (w+(z+1)) = (w+z)*Complex.Gamma (w+z) := by
    have h₀ : w+z ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re,Complex.zero_re] at h'
      linarith
    rw [← add_assoc,Complex.Gamma_add_one _ h₀]
  have hP (i : Fin (n+1)) := hPos (β i) (abs_lt.mp (hβ i)).1
  have hN (i : Fin (n+1)) := hPos (-(β i)) (by rw [Complex.neg_re]; exact neg_lt_neg (abs_lt.mp (hβ i)).2)
  have hV (i : Fin n) : (Complex.Gamma (v i+(z+1)))⁻¹ = (v i+z)⁻¹*(Complex.Gamma (v i+z))⁻¹ := by
    rw [hPos _ (by have h := (hv i).2; rw [Complex.add_re] at h; linarith),mul_inv]
  have hS (i : Fin n) : Complex.sin ((π:ℂ)*((z+1)-v i)) = -Complex.sin ((π:ℂ)*(z-v i)) := by
    rw [show (π:ℂ)*((z+1)-v i) = (π:ℂ)*(z-v i)+(π:ℂ) by ring,Complex.sin_add_pi]
  have hB : (∏ i, (z^2-(β i)^2)) = (∏ i, (β i+z))*(∏ i, (-β i+z)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ by ring
  have hW : (∏ i, (z^2-(v i)^2)) = (∏ i, (v i+z))*(∏ i, (z-v i)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ by ring
  have hV₀ : (∏ i, (v i+z)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.zero_re] at h'
    linarith [(hv i).2]
  have hW₀ : (∏ i, (z-v i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hv i).1
  rw [mixedBarnesRegularizedRow_eq]
  unfold mixedBarnesRowWeight
  simp_rw [hA,hD,hP,hN,hV,hS,prod_div_distrib,prod_mul_distrib,prod_inv_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [hB,hW,Finset.prod_neg]
  simp only [card_univ,Fintype.card_fin]
  field_simp [hV₀,hW₀,Complex.ofReal_ne_zero.mpr pi_ne_zero]

/-- With the other spectral coordinates fixed, the initial and shifted
rational row weights each have an absolutely convergent integral. Their
only relative sign is the number of other spectral coordinates. -/
theorem integral_mixedBarnesRowWeight_shifted_eq {n k : ℕ} (a : Fin (n+2+k) → ℂ)
    (β : Fin (n+1) → ℂ) (v : Fin n → ℂ) (d : Fin k → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ) (hv : ∀ i, (v i).re = δ)
    (hd : ∀ i, δ < (d i).re) :
    let z (y : ℝ) := (δ:ℂ)+(y:ℂ)*Complex.I
    let L (y : ℝ) := mixedBarnesRowWeight a β v d (z y) *
      ((∏ i, (a i-z y))/((∏ i, (z y-v i))*(∏ i, (d i-z y))))
    let R (y : ℝ) := mixedBarnesRowWeight a β v d (z y) *
      ((∏ i, ((z y)^2-(β i)^2))/(∏ i, ((z y)^2-(v i)^2)))
    Integrable L ∧ Integrable R ∧ (∫ y, L y) = (-1:ℂ)^n * ∫ y, R y := by
  intro z L R
  have hRow := integral_mixedBarnesRegularizedRow_shift a β v d hδ ha hβ hv hd
  let ε : ℂ := (-1:ℂ)^n
  have hRe (y : ℝ) : (z y).re = δ := by simp [z,Complex.mul_re]
  have hIm (y : ℝ) : (z y).im = y := by simp [z,Complex.mul_im]
  have hZ (y : ℝ) : (((δ+1:ℝ):ℂ)+(y:ℂ)*Complex.I) = z y+1 := by unfold z; push_cast; ring
  have hAE : ∀ᵐ y : ℝ, ∀ i, z y ≠ v i := by
    apply ae_all_iff.mpr
    intro i
    have hExc : ∀ᵐ y : ℝ, y ≠ (v i).im := by rw [ae_iff]; simp
    filter_upwards [hExc] with y hy
    exact fun h ↦ hy ((hIm y).symm.trans (congrArg Complex.im h))
  have hL : (fun y : ℝ ↦ mixedBarnesRegularizedRow a β v d (z y)) =ᵐ[volume] L := by
    filter_upwards [hAE] with y hy
    exact mixedBarnesRegularizedRow_unshifted a β v d (fun i ↦ by rw [hRe]; exact ha i)
      (fun i ↦ by rw [hRe]; exact hd i) hy
  have hR : (fun y : ℝ ↦ mixedBarnesRegularizedRow a β v d (((δ+1:ℝ):ℂ)+(y:ℂ)*Complex.I)) =ᵐ[volume]
      fun y ↦ ε*R y := by
    filter_upwards [hAE] with y hy
    rw [hZ]
    have h := mixedBarnesRegularizedRow_shifted a β v d (z := z y)
      (fun i ↦ by rw [hRe]; exact hβ i)
      (fun i ↦ ⟨hy i,by rw [Complex.add_re,hv,hRe]; positivity⟩)
    rw [h]
    unfold R ε
    ring
  have hI := (hRow.1 δ ⟨le_rfl,by linarith⟩).congr hL
  have hJ := (hRow.1 (δ+1) ⟨by linarith,le_rfl⟩).congr hR
  have hε : ε ≠ 0 := pow_ne_zero _ (by norm_num)
  have hJR : Integrable R := (hJ.const_mul ε⁻¹).congr (ae_of_all _ fun y ↦ by
    dsimp only
    rw [← mul_assoc,inv_mul_cancel₀ hε,one_mul])
  refine ⟨hI,hJR,?_⟩
  have hEq := hRow.2
  rw [integral_congr_ae hR,integral_congr_ae hL,integral_const_mul] at hEq
  exact hEq.symm

end HalfSpaceKPZ.Polymer
