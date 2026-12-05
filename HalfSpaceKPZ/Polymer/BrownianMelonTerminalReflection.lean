module

public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
public import HalfSpaceKPZ.Polymer.BrownianMelonDriverRowLink
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity
import HalfSpaceKPZ.Probability.UnitProductTestExt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Reflection of the raw Brownian melon terminal row -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem vandermonde_sq_neg_rev {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.vandermonde (fun i ↦ -x i.rev)).det^2 = (Matrix.vandermonde x).det^2 := by
  classical
  let V := (Matrix.vandermonde x).submatrix (Fin.revPerm : Fin n ≃ Fin n) id
  let d (j : Fin n) := (-1:ℝ)^j.val
  have h := Matrix.abs_det_submatrix_equiv_equiv
    (Fin.revPerm : Fin n ≃ Fin n) (Equiv.refl _) (Matrix.vandermonde x)
  have hV : V.det^2 = (Matrix.vandermonde x).det^2 := by
    rw [← sq_abs V.det,← sq_abs ((Matrix.vandermonde x).det)]
    exact congrArg (·^2) h
  have hd : (∏ j, d j)^2 = 1 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro j _
    dsimp only [d]
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  have hMat : Matrix.vandermonde (fun i ↦ -x i.rev) = V * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (-x i.rev)^j.val = x i.rev^j.val*((-1:ℝ)^j.val)
    rw [← mul_pow]
    simp
  rw [hMat,Matrix.det_mul,Matrix.det_diagonal,mul_pow,hd,mul_one,hV]

private theorem brownianDysonOrderedEntranceDensity_neg_rev {n : ℕ}
    (T : ℝ≥0) (x : Fin n → ℝ) :
    brownianDysonOrderedEntranceDensity T (fun i ↦ -x i.rev) =
      brownianDysonOrderedEntranceDensity T x := by
  have hStrict : StrictMono (fun i : Fin n ↦ -x i.rev) ↔ StrictMono x := by
    constructor
    · intro h i j hij
      have h' := h (Fin.rev_lt_rev.mpr hij)
      simpa using h'
    · intro h i j hij
      exact neg_lt_neg (h (Fin.rev_lt_rev.mpr hij))
  unfold brownianDysonOrderedEntranceDensity
  by_cases hs : StrictMono x
  · rw [ite_eq_left (hStrict.mpr hs),ite_eq_left hs]
    congr 1
    unfold brownianDysonEntranceDensity
    rw [vandermonde_sq_neg_rev]
    simp only [heatKernel_neg]
    have hProd : (∏ i : Fin n, heatKernel T (x i.rev)) = ∏ i : Fin n, heatKernel T (x i) :=
      Fintype.prod_equiv (Fin.revPerm : Fin n ≃ Fin n) _ _ (fun _ ↦ rfl)
    rw [hProd]
  · rw [ite_eq_right (fun h ↦ hs (hStrict.mp h)),ite_eq_right hs]

/-- The coalesced Dyson terminal row is invariant under negation and
reversal of its increasing order. -/
theorem map_brownianDysonOrderedEntranceLaw_neg_rev (n : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    (brownianDysonOrderedEntranceLaw (n := n) hT).toMeasure.map (fun x i ↦ -x i.rev) =
      (brownianDysonOrderedEntranceLaw (n := n) hT).toMeasure := by
  let R (x : Fin n → ℝ) (i : Fin n) := -x i.rev
  have m := (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) (Fin.revPerm : Fin n ≃ Fin n))
  have mR : MeasurePreserving R volume volume := by
    convert m using 1
    funext x i
    rw [Function.comp_apply,Pi.neg_apply]
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ)
      (Fin.revPerm : Fin n ≃ Fin n) x i.rev
    unfold R
    simpa using congrArg Neg.neg h.symm
  change (volume.withDensity (brownianDysonOrderedEntranceDensity T)).map R = _
  have hEq : brownianDysonOrderedEntranceDensity (n := n) T =
      brownianDysonOrderedEntranceDensity T ∘ R :=
    funext fun x ↦ (brownianDysonOrderedEntranceDensity_neg_rev T x).symm
  rw [hEq, map_withDensity_of_comp mR _ (measurable_brownianDysonOrderedEntranceDensity T)]
  rfl

/-- The increasing terminal row on the original Brownian array has the
coalesced Dyson entrance density at that time. -/
theorem map_brownianMelonDriverLaw_terminal_eq_dyson (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    brownianMelonDriverLaw.map
      (fun w ↦ tropicalBrownianVisibleTerminalRow (brownianMelonDriverCompactVisible d T w)) =
      (brownianDysonOrderedEntranceLaw (n := d+1) hT).toMeasure := by
  let t (_ : Fin 1) := T
  let G (w : ℕ → C(ℝ≥0,ℝ)) := tropicalBrownianVisibleTerminalRow (brownianMelonDriverCompactVisible d T w)
  let J (w : ℕ → C(ℝ≥0,ℝ)) (_ : Fin 1) := G w
  let E (z : Fin 1 → Fin (d+1) → ℝ) := z 0
  let I (z : Fin (d+1) → ℝ) (_ : Fin 1) := z
  have hT' : StrictMono t := fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim
  have hTR : StrictMono (fun j ↦ (t j:ℝ)) := fun _ _ hij ↦ NNReal.coe_lt_coe.mpr (hT' hij)
  have hLaw : brownianMelonDriverLaw.map J =
      brownianDysonPositiveGridMeasure (fun j ↦ (t j:ℝ)) := by
    exact brownianMelonDysonGridIdentity d 0 (fun j ↦ (t j:ℝ)) hTR
      (fun _ ↦ NNReal.coe_pos.mpr hT)
  have mJ : Measurable J := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    exact ((((continuous_eval_const (T:ℝ)).comp (continuous_apply i.rev.val)).comp
      (continuous_lineEnsembleTropicalMelon 0 0 d)).measurable).comp measurable_brownianMelonDriverLines
  have mE : Measurable E := measurable_pi_apply 0
  have mI : Measurable I := Measurable.of_eval fun _ ↦ measurable_id
  change brownianMelonDriverLaw.map (E ∘ J) = _
  rw [← Measure.map_map mE mJ,hLaw]
  let ρ := brownianDysonPositiveGridMeasure (m := d+1) (fun j ↦ (t j:ℝ))
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_brownianDysonPositiveGridMeasure d _ hTR
    (fun _ ↦ NNReal.coe_pos.mpr hT)
  change ρ.map E = _
  let ν := (brownianDysonOrderedEntranceLaw (n := d+1) hT).toMeasure
  have hGrid : ρ = ν.map I := by
    apply HalfSpaceKPZ.measure_eq_of_integral_unit_productTests
    intro F hF
    have hMeas : Measurable (fun x : Fin 1 → Fin (d+1) → ℝ ↦ ∏ j, F j (x j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (F j).measurable.comp (measurable_pi_apply j)
    rw [integral_map mI.aemeasurable hMeas.aestronglyMeasurable]
    have ht := integral_brownianDysonPositiveGridMeasure_productTest t hT' hT F hF
    simpa [ρ,I,t,ν,brownianDysonVisibleGridTest] using ht
  rw [hGrid,Measure.map_map mE mI]
  exact Measure.map_id

/-- The top native melon value and the negated bottom value have the
same law at any deterministic positive terminal time. -/
theorem map_brownianMelonDriverLaw_top_eq_neg_bottom (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    brownianMelonDriverLaw.map (fun w ↦
      lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 0 (T:ℝ)) =
    brownianMelonDriverLaw.map (fun w ↦
      -lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 d (T:ℝ)) := by
  let G (w : ℕ → C(ℝ≥0,ℝ)) := tropicalBrownianVisibleTerminalRow (brownianMelonDriverCompactVisible d T w)
  let P (x : Fin (d+1) → ℝ) := x (Fin.last d)
  let Q (x : Fin (d+1) → ℝ) := -x 0
  let R (x : Fin (d+1) → ℝ) (i : Fin (d+1)) := -x i.rev
  let ν := (brownianDysonOrderedEntranceLaw (n := d+1) hT).toMeasure
  have mG : Measurable G := by
    apply Measurable.of_eval
    intro i
    exact ((((continuous_eval_const (T:ℝ)).comp (continuous_apply i.rev.val)).comp
      (continuous_lineEnsembleTropicalMelon 0 0 d)).measurable).comp measurable_brownianMelonDriverLines
  have mP : Measurable P := measurable_pi_apply _
  have mQ : Measurable Q := (measurable_pi_apply _).neg
  have mR : Measurable R := Measurable.of_eval fun _ ↦ (measurable_pi_apply _).neg
  have hP : (fun w ↦ lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 0 (T:ℝ)) = P ∘ G := by
    funext w
    change _ = lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 (Fin.last d).rev.val (T:ℝ)
    simp
  have hQ : (fun w ↦ -lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 d (T:ℝ)) = Q ∘ G := by
    funext w
    change _ = -lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 (0 : Fin (d+1)).rev.val (T:ℝ)
    simp
  rw [hP,hQ,← Measure.map_map mP mG,← Measure.map_map mQ mG,
    map_brownianMelonDriverLaw_terminal_eq_dyson d hT]
  have hQR : Q = P ∘ R := by funext x; simp [P,Q,R]
  rw [hQR,← Measure.map_map mP mR,map_brownianDysonOrderedEntranceLaw_neg_rev _ hT]

end HalfSpaceKPZ.Polymer
