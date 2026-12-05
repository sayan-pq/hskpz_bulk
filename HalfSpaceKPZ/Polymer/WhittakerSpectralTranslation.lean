module

public import HalfSpaceKPZ.Polymer.WhittakerDiagramReflection

/-! # A common translation of the logarithmic Whittaker coordinates -/

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private noncomputable def grskScalePattern {n : ℕ} {c : ℝ} (hc : 0 < c) (T : GRSKRectangle n n) : GRSKRectangle n n :=
  fun p ↦ ⟨c*(T p).val,mul_pos hc (T p).property⟩

private theorem grskLowerEnergy_scalePattern {n : ℕ} {c : ℝ} (hc : 0 < c) (T : GRSKRectangle n n) :
    grskLowerEnergy (grskScalePattern hc T) = grskLowerEnergy T := by
  unfold grskLowerEnergy
  apply Finset.sum_congr rfl
  intro p _
  have hN : grskLowerIncoming (grskScalePattern hc T) p.1 p.2 = c*grskLowerIncoming T p.1 p.2 := by
    simp only [grskLowerIncoming,grskScalePattern]
    split_ifs <;> ring
  rw [hN]
  change (c*grskLowerIncoming T p.1 p.2)/(c*(T p).val) = _
  exact mul_div_mul_left _ _ hc.ne'

private theorem grskColumnType_pos {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) (j : Fin (n+1)) :
    0 < grskColumnType T j := by
  unfold grskColumnType
  apply div_pos
  · exact Finset.prod_pos fun _ _ ↦ (T _).property
  · split_ifs
    · exact one_pos
    · exact Finset.prod_pos fun _ _ ↦ (T _).property

private theorem grskColumnType_scalePattern {n : ℕ} {c : ℝ} (hc : 0 < c) (T : GRSKRectangle (n+1) (n+1))
    (j : Fin (n+1)) : grskColumnType (grskScalePattern hc T) j = c*grskColumnType T j := by
  have hD (i : Fin (n+1)) (k : ℕ) :
      grskDiagonalProduct (grskScalePattern hc T) (Fin.last n) i k = c^k*grskDiagonalProduct T (Fin.last n) i k := by
    simp only [grskDiagonalProduct,grskScalePattern,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  have hmin (i : Fin (n+1)) : min n i.val = i.val := min_eq_right (Nat.le_of_lt_succ i.isLt)
  unfold grskColumnType
  simp only [hmin,hD]
  split_ifs with hj
  · simp [hj]
  · have hp : (previousIndex j).val+1 = j.val := by simp only [previousIndex]; omega
    rw [hp,pow_succ',mul_assoc,mul_div_assoc]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')]

private theorem grskComplexSpectralPatternExponent_scale {n : ℕ} {c : ℝ} (hc : 0 < c) (β : Fin (n+1) → ℂ)
    (T : GRSKRectangle (n+1) (n+1)) :
    grskComplexSpectralPatternExponent β (grskScalePattern hc T) =
      grskComplexSpectralPatternExponent β T-(log c:ℂ)*∑ j, β j := by
  simp only [grskComplexSpectralPatternExponent,grskLowerEnergy_scalePattern,grskColumnType_scalePattern]
  simp_rw [log_mul hc.ne' (grskColumnType_pos T _).ne',Complex.ofReal_add,mul_add,Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

private theorem grskExpandAnchorPattern_add {n : ℕ} (d : GRSKAnchorDiag n) (q : GRSKAnchorOff n) (a : ℝ)
    (p : Fin n × Fin n) (hp : p.2 ≤ p.1) :
    grskExpandAnchorPattern ((fun i ↦ d i+a),(fun i ↦ q i+a)) p =
      grskScalePattern (exp_pos a) (grskExpandAnchorPattern (d,q)) p := by
  apply Subtype.ext
  rcases lt_or_eq_of_le hp with h | h
  · let p' : GRSKStrictLowerIndex n := ⟨p,h⟩
    change (grskExpandAnchorPattern ((fun i ↦ d i+a),(fun i ↦ q i+a)) p'.val).val =
      exp a*(grskExpandAnchorPattern (d,q) p'.val).val
    rw [grskExpandAnchorPattern_strict,grskExpandAnchorPattern_strict]
    change exp (q p'+a) = exp a*exp (q p')
    rw [exp_add,mul_comm]
  · obtain ⟨i,j⟩ := p
    change j = i at h
    subst j
    change (grskExpandAnchorPattern ((fun k ↦ d k+a),(fun k ↦ q k+a)) (i,i)).val =
      exp a*(grskExpandAnchorPattern (d,q) (i,i)).val
    rw [grskExpandAnchorPattern_diag,grskExpandAnchorPattern_diag]
    change exp (d i+a) = exp a*exp (d i)
    rw [exp_add,mul_comm]

/-- A common translation on the shared diagonal is carried by a character
of the total spectral parameter. -/
theorem grskComplexWhittakerIntegral_translate {n : ℕ} (β : Fin (n+1) → ℂ) (a : ℝ) (d : GRSKAnchorDiag (n+1)) :
    grskComplexWhittakerIntegral β (fun i ↦ d i+a) =
      Complex.exp (-(a:ℂ)*∑ i, β i)*grskComplexWhittakerIntegral β d := by
  let c : GRSKAnchorOff (n+1) := fun _ ↦ a
  let F (q : GRSKAnchorOff (n+1)) := grskComplexSpectralAnchorWeight β ((fun i ↦ d i+a),q)
  let e := (Homeomorph.addRight c).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume c
  change (∫ q, F q) = _
  rw [← he.integral_comp' F,grskComplexWhittakerIntegral,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  change grskComplexSpectralAnchorWeight β ((fun i ↦ d i+a),(fun i ↦ q i+a)) = _
  unfold grskComplexSpectralAnchorWeight
  rw [grskComplexSpectralPatternExponent_congr β (grskExpandAnchorPattern_add d q a),
    grskComplexSpectralPatternExponent_scale (exp_pos a),log_exp]
  change _ = Complex.exp (-(a:ℂ)*∑ i, β i)*
    Complex.exp (grskComplexSpectralPatternExponent β (grskExpandAnchorPattern (d,q)))
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The southeast Bump–Stade identity at every positive Laplace argument. -/
theorem integral_grskComplexWhittaker_mul_southeast_laplace {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) {r : ℝ} (hr : 0 < r) :
    (∫ d : GRSKAnchorDiag (n+1), (exp (-r*exp (d (Fin.last n))):ℂ)*
      grskComplexWhittakerIntegral (fun j ↦ -β j) d*grskComplexWhittakerIntegral (fun j ↦ -α j) d) =
      Complex.exp (-(log r:ℂ)*((∑ i, α i)+(∑ j, β j)))*
        ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (α p.1+β p.2) := by
  let c : GRSKAnchorDiag (n+1) := fun _ ↦ -log r
  let F (d : GRSKAnchorDiag (n+1)) := (exp (-r*exp (d (Fin.last n))):ℂ)*
    grskComplexWhittakerIntegral (fun j ↦ -β j) d*grskComplexWhittakerIntegral (fun j ↦ -α j) d
  let e := (Homeomorph.addRight c).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume c
  change (∫ d, F d) = _
  rw [← he.integral_comp' F,← integral_grskComplexWhittaker_mul_southeast α β h,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro d
  change F (fun i ↦ d i+-log r) = _
  unfold F
  rw [grskComplexWhittakerIntegral_translate,grskComplexWhittakerIntegral_translate,exp_add,exp_neg,exp_log hr]
  have hE : -r*(exp (d (Fin.last n))*r⁻¹) = -exp (d (Fin.last n)) := by field_simp [hr.ne']
  rw [hE]
  simp only [Complex.ofReal_neg,neg_neg,Finset.sum_neg_distrib,mul_neg]
  rw [mul_add,Complex.exp_add]
  ring_nf

/-- The northwest Bump–Stade identity with an arbitrary positive Laplace
coefficient in the reciprocal corner. -/
theorem integral_grskComplexWhittaker_mul_northwest_laplace {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) {r : ℝ} (hr : 0 < r) :
    (∫ d : GRSKAnchorDiag (n+1), (exp (-r/exp (d 0)):ℂ)*
      grskComplexWhittakerIntegral β d*grskComplexWhittakerIntegral α d) =
      Complex.exp (-(log r:ℂ)*((∑ i, α i)+(∑ j, β j)))*
        ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (α p.1+β p.2) := by
  let c : GRSKAnchorDiag (n+1) := fun _ ↦ log r
  let F (d : GRSKAnchorDiag (n+1)) := (exp (-r/exp (d 0)):ℂ)*
    grskComplexWhittakerIntegral β d*grskComplexWhittakerIntegral α d
  let e := (Homeomorph.addRight c).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume c
  change (∫ d, F d) = _
  rw [← he.integral_comp' F,← integral_grskComplexWhittaker_mul_grskComplexWhittaker α β h,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro d
  change F (fun i ↦ d i+log r) = _
  unfold F
  rw [grskComplexWhittakerIntegral_translate,grskComplexWhittakerIntegral_translate,exp_add,exp_log hr]
  have hE : -r/(exp (d 0)*r) = -1/exp (d 0) := by
    rw [show -r = -1*r by ring,mul_div_mul_right _ _ hr.ne']
  rw [hE,mul_add,Complex.exp_add]
  ring

/-- The complex Whittaker integral respects conjugation of the spectral
parameters. -/
theorem conj_grskComplexWhittakerIntegral {n : ℕ} (β : Fin (n+1) → ℂ) (d : GRSKAnchorDiag (n+1)) :
    conj (grskComplexWhittakerIntegral β d) = grskComplexWhittakerIntegral (fun j ↦ conj (β j)) d := by
  unfold grskComplexWhittakerIntegral
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun q ↦ by
    simp only [grskComplexSpectralAnchorWeight,← Complex.exp_conj,grskComplexSpectralPatternExponent,
      map_sub,map_neg,map_sum,map_mul,Complex.conj_ofReal]

end HalfSpaceKPZ.Polymer
