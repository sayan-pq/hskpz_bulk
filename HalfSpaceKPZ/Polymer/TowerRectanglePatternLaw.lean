module

public import HalfSpaceKPZ.Polymer.TowerPatternIndependence
public import HalfSpaceKPZ.Polymer.TowerRectangleCoordinates
public import HalfSpaceKPZ.Polymer.WhittakerRectangularDensity

/-! # Conditional independence at a rectangular gRSK separator -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private def lowerIncoming {m n : ℕ} (T : GRSKRectangle (m+1) (n+1))
    (i : Fin (m+1)) (j : Fin (n+1)) : ℝ :=
  (if i.val = 0 ∧ j.val = 0 ∧ m ≤ n then 1 else 0) +
  (if m+j.val < n+i.val ∧ i.val ≠ 0 then (T (previousIndex i,j)).val else 0) +
  (if m+j.val ≤ n+i.val ∧ j.val ≠ 0 then (T (i,previousIndex j)).val else 0)

private def upperIncoming {m n : ℕ} (T : GRSKRectangle (m+1) (n+1))
    (i : Fin (m+1)) (j : Fin (n+1)) : ℝ :=
  (if i.val = 0 ∧ j.val = 0 ∧ n < m then 1 else 0) +
  (if n+i.val ≤ m+j.val ∧ i.val ≠ 0 then (T (previousIndex i,j)).val else 0) +
  (if n+i.val < m+j.val ∧ j.val ≠ 0 then (T (i,previousIndex j)).val else 0)

private def lowerEnergy {m n : ℕ} (T : GRSKRectangle (m+1) (n+1)) : ℝ :=
  ∑ p : TowerRectangleIndex m n, lowerIncoming T p.1 p.2 / (T p).val

private def upperEnergy {m n : ℕ} (T : GRSKRectangle (m+1) (n+1)) : ℝ :=
  ∑ p : TowerRectangleIndex m n, upperIncoming T p.1 p.2 / (T p).val

private theorem incoming_split {m n : ℕ} (T : GRSKRectangle (m+1) (n+1))
    (i : Fin (m+1)) (j : Fin (n+1)) :
    grskIncoming T i j = lowerIncoming T i j + upperIncoming T i j := by
  have ho : (if i.val = 0 ∧ j.val = 0 ∧ m ≤ n then (1:ℝ) else 0) +
      (if i.val = 0 ∧ j.val = 0 ∧ n < m then (1:ℝ) else 0) =
        if i.val = 0 ∧ j.val = 0 then 1 else 0 := by
    by_cases hh : m ≤ n
    · simp only [hh, not_lt.mpr hh, and_true, and_false, ite_false, add_zero]
    · simp only [hh, lt_of_not_ge hh, and_true, and_false, ite_false, zero_add]
  have hn : (if m+j.val < n+i.val ∧ i.val ≠ 0 then (T (previousIndex i,j)).val else 0) +
      (if n+i.val ≤ m+j.val ∧ i.val ≠ 0 then (T (previousIndex i,j)).val else 0) =
        if i.val ≠ 0 then (T (previousIndex i,j)).val else 0 := by
    by_cases hh : m+j.val < n+i.val
    · simp only [hh, not_le.mpr hh, true_and, false_and, ite_false, add_zero]
    · simp only [hh, le_of_not_gt hh, true_and, false_and, ite_false, zero_add]
  have hw : (if m+j.val ≤ n+i.val ∧ j.val ≠ 0 then (T (i,previousIndex j)).val else 0) +
      (if n+i.val < m+j.val ∧ j.val ≠ 0 then (T (i,previousIndex j)).val else 0) =
        if j.val ≠ 0 then (T (i,previousIndex j)).val else 0 := by
    by_cases hh : m+j.val ≤ n+i.val
    · simp only [hh, not_lt.mpr hh, true_and, false_and, ite_false, add_zero]
    · simp only [hh, lt_of_not_ge hh, true_and, false_and, ite_false, zero_add]
  have he : grskIncoming T i j = (if i.val = 0 ∧ j.val = 0 then 1 else 0) +
      (if i.val ≠ 0 then (T (previousIndex i,j)).val else 0) +
      (if j.val ≠ 0 then (T (i,previousIndex j)).val else 0) := by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [grskIncoming, hi, hj]
  rw [he]
  unfold lowerIncoming upperIncoming
  linear_combination -ho-hn-hw

private theorem energy_split {m n : ℕ} (T : GRSKRectangle (m+1) (n+1)) :
    grskReciprocalEnergy T = lowerEnergy T + upperEnergy T := by
  unfold grskReciprocalEnergy grskEnergyOn lowerEnergy upperEnergy
  simp_rw [incoming_split, add_div, sum_add_distrib]

private theorem lowerEnergy_congr {m n : ℕ} {T U : GRSKRectangle (m+1) (n+1)}
    (h : ∀ p : TowerRectangleIndex m n, m+p.2.val ≤ n+p.1.val → T p = U p) :
    lowerEnergy T = lowerEnergy U := by
  unfold lowerEnergy
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases hp : m+j.val ≤ n+i.val
  · have self : T (i,j) = U (i,j) := h (i,j) hp
    have hN : (if m+j.val < n+i.val ∧ i.val ≠ 0 then (T (previousIndex i,j)).val else 0) =
        if m+j.val < n+i.val ∧ i.val ≠ 0 then (U (previousIndex i,j)).val else 0 := by
      split_ifs with hs
      · rw [h (previousIndex i,j) (by dsimp [previousIndex]; omega)]
      · rfl
    have hW : (if m+j.val ≤ n+i.val ∧ j.val ≠ 0 then (T (i,previousIndex j)).val else 0) =
        if m+j.val ≤ n+i.val ∧ j.val ≠ 0 then (U (i,previousIndex j)).val else 0 := by
      split_ifs with hs
      · rw [h (i,previousIndex j) (by dsimp [previousIndex]; omega)]
      · rfl
    simp only [lowerIncoming, self, hN, hW]
  · have hO : ¬(i.val = 0 ∧ j.val = 0 ∧ m ≤ n) := fun ho ↦ hp (by omega)
    simp only [lowerIncoming, hO, hp, show ¬m+j.val < n+i.val by omega, ite_false, false_and,
      zero_add, zero_div]

private theorem upperEnergy_congr {m n : ℕ} {T U : GRSKRectangle (m+1) (n+1)}
    (h : ∀ p : TowerRectangleIndex m n, n+p.1.val ≤ m+p.2.val → T p = U p) :
    upperEnergy T = upperEnergy U := by
  unfold upperEnergy
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases hp : n+i.val ≤ m+j.val
  · have self : T (i,j) = U (i,j) := h (i,j) hp
    have hN : (if n+i.val ≤ m+j.val ∧ i.val ≠ 0 then (T (previousIndex i,j)).val else 0) =
        if n+i.val ≤ m+j.val ∧ i.val ≠ 0 then (U (previousIndex i,j)).val else 0 := by
      split_ifs with hs
      · rw [h (previousIndex i,j) (by dsimp [previousIndex]; omega)]
      · rfl
    have hW : (if n+i.val < m+j.val ∧ j.val ≠ 0 then (T (i,previousIndex j)).val else 0) =
        if n+i.val < m+j.val ∧ j.val ≠ 0 then (U (i,previousIndex j)).val else 0 := by
      split_ifs with hs
      · rw [h (i,previousIndex j) (by dsimp [previousIndex]; omega)]
      · rfl
    simp only [upperIncoming, self, hN, hW]
  · have hO : ¬(i.val = 0 ∧ j.val = 0 ∧ n < m) := fun ho ↦ hp (by omega)
    simp only [upperIncoming, hO, hp, show ¬n+i.val < m+j.val by omega, ite_false, false_and,
      zero_add, zero_div]

private theorem columnType_congr {m n : ℕ} {T U : GRSKRectangle (m+1) (n+1)}
    (h : ∀ p : TowerRectangleIndex m n, m+p.2.val ≤ n+p.1.val → T p = U p) (j : Fin (n+1)) :
    grskRectangularColumnType T j = grskRectangularColumnType U j := by
  have hD (j' : Fin (n+1)) : grskDiagonalProduct T (Fin.last m) j' (min m j'.val+1) =
      grskDiagonalProduct U (Fin.last m) j' (min m j'.val+1) := by
    unfold grskDiagonalProduct
    apply prod_congr rfl
    intro r hr
    have hh := mem_range.mp hr
    rw [h _ (by simp only [grskDiagonalCell, Fin.val_last]; omega)]
  simp only [grskRectangularColumnType, hD]

private theorem rowType_congr {m n : ℕ} {T U : GRSKRectangle (m+1) (n+1)}
    (h : ∀ p : TowerRectangleIndex m n, n+p.1.val ≤ m+p.2.val → T p = U p) (i : Fin (m+1)) :
    grskRectangularRowType T i = grskRectangularRowType U i := by
  have hD (i' : Fin (m+1)) : grskDiagonalProduct T i' (Fin.last n) (min i'.val n+1) =
      grskDiagonalProduct U i' (Fin.last n) (min i'.val n+1) := by
    unfold grskDiagonalProduct
    apply prod_congr rfl
    intro r hr
    have hh := mem_range.mp hr
    rw [h _ (by simp only [grskDiagonalCell, Fin.val_last]; omega)]
  simp only [grskRectangularRowType, hD]

private theorem lowerEnergy_measurable (m n : ℕ) : Measurable (fun x : TowerRectangleIndex m n → ℝ ↦
    lowerEnergy (expArray x)) := by
  unfold lowerEnergy
  apply Finset.measurable_sum
  intro p _
  unfold lowerIncoming
  split_ifs <;> simp only [expArray] <;> fun_prop

private theorem upperEnergy_measurable (m n : ℕ) : Measurable (fun x : TowerRectangleIndex m n → ℝ ↦
    upperEnergy (expArray x)) := by
  unfold upperEnergy
  apply Finset.measurable_sum
  intro p _
  unfold upperIncoming
  split_ifs <;> simp only [expArray] <;> fun_prop

private theorem diagonalProd_measurable {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+1)) (k : ℕ) :
    Measurable (fun x : TowerRectangleIndex m n → ℝ ↦ grskDiagonalProduct (expArray x) i j k) := by
  unfold grskDiagonalProduct
  exact Finset.measurable_prod _ fun _ _ ↦ Real.measurable_exp.comp (measurable_pi_apply _)

private theorem rowType_measurable {m n : ℕ} (i : Fin (m+1)) :
    Measurable (fun x : TowerRectangleIndex m n → ℝ ↦ grskRectangularRowType (expArray x) i) := by
  unfold grskRectangularRowType
  split_ifs
  · exact (diagonalProd_measurable _ _ _).div measurable_const
  · exact (diagonalProd_measurable _ _ _).div (diagonalProd_measurable _ _ _)

private theorem columnType_measurable {m n : ℕ} (j : Fin (n+1)) :
    Measurable (fun x : TowerRectangleIndex m n → ℝ ↦ grskRectangularColumnType (expArray x) j) := by
  unfold grskRectangularColumnType
  split_ifs
  · exact (diagonalProd_measurable _ _ _).div measurable_const
  · exact (diagonalProd_measurable _ _ _).div (diagonalProd_measurable _ _ _)

private def lowerLogWeight {m n : ℕ} (β : Fin (n+1) → ℝ) (T : GRSKRectangle (m+1) (n+1)) : ℝ :=
  -lowerEnergy T - ∑ j, β j * Real.log (grskRectangularColumnType T j)

private def upperLogWeight {m n : ℕ} (α : Fin (m+1) → ℝ) (T : GRSKRectangle (m+1) (n+1)) : ℝ :=
  -upperEnergy T - ∑ i, α i * Real.log (grskRectangularRowType T i)

private abbrev LowerPattern (m n : ℕ) :=
  (TowerRectangleDiagonal m n → ℝ) × (TowerRectangleLower m n → ℝ)

private abbrev UpperPattern (m n : ℕ) :=
  (TowerRectangleDiagonal m n → ℝ) × (TowerRectangleUpper m n → ℝ)

private def lowerArray {m n : ℕ} (z : LowerPattern m n) :=
  expArray ((towerRectangleCoordinates m n).symm (z.1,z.2,0))

private def upperArray {m n : ℕ} (z : UpperPattern m n) :=
  expArray ((towerRectangleCoordinates m n).symm (z.1,0,z.2))

private def lowerFactor {m n : ℕ} (β : Fin (n+1) → ℝ) (z : LowerPattern m n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (lowerLogWeight β (lowerArray z)))

private def upperFactor {m n : ℕ} (α : Fin (m+1) → ℝ) (z : UpperPattern m n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (upperLogWeight α (upperArray z)))

private theorem lowerFactor_measurable {m n : ℕ} (β : Fin (n+1) → ℝ) :
    Measurable (lowerFactor (m := m) β) := by
  have hm : Measurable (fun x : TowerRectangleIndex m n → ℝ ↦ lowerLogWeight β (expArray x)) :=
    (lowerEnergy_measurable m n).neg.sub
      (Finset.measurable_sum _ fun j _ ↦ (columnType_measurable (m := m) j).log.const_mul (β j))
  exact hm.exp.ennreal_ofReal.comp ((towerRectangleCoordinates m n).symm.measurable.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

private theorem upperFactor_measurable {m n : ℕ} (α : Fin (m+1) → ℝ) :
    Measurable (upperFactor (n := n) α) := by
  have hm : Measurable (fun x : TowerRectangleIndex m n → ℝ ↦ upperLogWeight α (expArray x)) :=
    (upperEnergy_measurable m n).neg.sub
      (Finset.measurable_sum _ fun i _ ↦ (rowType_measurable (n := n) i).log.const_mul (α i))
  exact hm.exp.ennreal_ofReal.comp ((towerRectangleCoordinates m n).symm.measurable.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

private theorem lowerArray_eq {m n : ℕ} (x : TowerRectangleIndex m n → ℝ)
    (p : TowerRectangleIndex m n) (hp : m+p.2.val ≤ n+p.1.val) :
    lowerArray ((towerRectangleCoordinates m n x).1,(towerRectangleCoordinates m n x).2.1) p = expArray x p := by
  let z := towerRectangleCoordinates m n x
  let y := (towerRectangleCoordinates m n).symm (z.1,z.2.1,0)
  have hy : towerRectangleCoordinates m n y = (z.1,z.2.1,0) :=
    (towerRectangleCoordinates m n).apply_symm_apply _
  apply Subtype.ext
  change Real.exp (y p) = Real.exp (x p)
  congr 1
  rcases hp.lt_or_eq with h | h
  · let q : TowerRectangleLower m n := ⟨p,h⟩
    rw [← towerRectangleCoordinates_lower y q, ← towerRectangleCoordinates_lower x q, hy]
  · let q : TowerRectangleDiagonal m n := ⟨p,h.symm⟩
    rw [← towerRectangleCoordinates_diagonal y q, ← towerRectangleCoordinates_diagonal x q, hy]

private theorem upperArray_eq {m n : ℕ} (x : TowerRectangleIndex m n → ℝ)
    (p : TowerRectangleIndex m n) (hp : n+p.1.val ≤ m+p.2.val) :
    upperArray ((towerRectangleCoordinates m n x).1,(towerRectangleCoordinates m n x).2.2) p = expArray x p := by
  let z := towerRectangleCoordinates m n x
  let y := (towerRectangleCoordinates m n).symm (z.1,0,z.2.2)
  have hy : towerRectangleCoordinates m n y = (z.1,0,z.2.2) :=
    (towerRectangleCoordinates m n).apply_symm_apply _
  apply Subtype.ext
  change Real.exp (y p) = Real.exp (x p)
  congr 1
  rcases hp.lt_or_eq with h | h
  · let q : TowerRectangleUpper m n := ⟨p,h⟩
    rw [← towerRectangleCoordinates_upper y q, ← towerRectangleCoordinates_upper x q, hy]
  · let q : TowerRectangleDiagonal m n := ⟨p,h⟩
    rw [← towerRectangleCoordinates_diagonal y q, ← towerRectangleCoordinates_diagonal x q, hy]

private def rectangleNormalization {m n : ℕ} (α : Fin (m+1) → ℝ) (β : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ p : TowerRectangleIndex m n, (Real.Gamma (α p.1+β p.2))⁻¹)

private theorem rectangleNormalization_pos {m n : ℕ} (α : Fin (m+1) → ℝ) (β : Fin (n+1) → ℝ)
    (h : ∀ i j, 0 < α i+β j) : 0 < rectangleNormalization α β :=
  ENNReal.ofReal_pos.mpr (prod_pos fun p _ ↦ inv_pos.mpr (Real.Gamma_pos_of_pos (h p.1 p.2)))

private theorem split_density {m n : ℕ} (α : Fin (m+1) → ℝ) (β : Fin (n+1) → ℝ)
    (h : ∀ i j, 0 < α i+β j) (x : TowerRectangleIndex m n → ℝ) :
    let z := towerRectangleCoordinates m n x
    grskRectangularSpectralDensity α β (expArray x) =
      rectangleNormalization α β * (lowerFactor β (z.1,z.2.1) * upperFactor α (z.1,z.2.2)) := by
  intro z
  have hL : lowerLogWeight β (lowerArray (z.1,z.2.1)) = lowerLogWeight β (expArray x) := by
    dsimp only [z,lowerLogWeight]
    simp only [lowerEnergy_congr (lowerArray_eq x), columnType_congr (lowerArray_eq x)]
  have hU : upperLogWeight α (upperArray (z.1,z.2.2)) = upperLogWeight α (expArray x) := by
    dsimp only [z,upperLogWeight]
    simp only [upperEnergy_congr (upperArray_eq x), rowType_congr (upperArray_eq x)]
  have hP : 0 ≤ ∏ p : TowerRectangleIndex m n, (Real.Gamma (α p.1+β p.2))⁻¹ :=
    prod_nonneg fun p _ ↦ inv_nonneg.mpr (Real.Gamma_pos_of_pos (h p.1 p.2)).le
  unfold lowerFactor upperFactor
  rw [grskRectangularSpectralDensity, rectangleNormalization, hL, hU,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hP, ← Real.exp_add]
  congr 3
  rw [grskRectangularSpectralLogWeight, energy_split, lowerLogWeight, upperLogWeight]
  ring

/-- The two log patterns of an independent rectangular log-gamma array
are conditionally independent given the output diagonal. -/
theorem rectanglePatternLaw_compProd {m n : ℕ} (α : Fin (m+1) → ℝ) (β : Fin (n+1) → ℝ)
    (h : ∀ i j, 0 < α i+β j) :
    let ρ := ((((Measure.pi (fun p : TowerRectangleIndex m n => inverseGammaMeasure (α p.1+β p.2))).map
      (fun x p => Real.log (x p))).map (grskLogged (geometricRSKRectangle (m+1) (n+1)))).map
      (towerRectangleCoordinates m n))
    ∃ κ : Kernel (TowerRectangleDiagonal m n → ℝ) (TowerRectangleLower m n → ℝ),
      ∃ η : Kernel (TowerRectangleDiagonal m n → ℝ) (TowerRectangleUpper m n → ℝ),
        IsMarkovKernel κ ∧ IsMarkovKernel η ∧ ρ = ρ.fst.compProd (κ.prod η) := by
  intro ρ
  let f (z : TowerRectanglePatterns m n) :=
    rectangleNormalization α β * (lowerFactor β (z.1,z.2.1) * upperFactor α (z.1,z.2.2))
  have mF : Measurable f := measurable_const.mul
    (((lowerFactor_measurable β).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((upperFactor_measurable α).comp (measurable_fst.prodMk measurable_snd.snd)))
  have hρ : ρ = (volume.prod (volume.prod volume)).withDensity f := by
    dsimp only [ρ]
    rw [map_geometricRSK_rectangular_spectral_logGamma_density α β h]
    rw [show (fun x : TowerRectangleIndex m n → ℝ ↦ grskRectangularSpectralDensity α β (expArray x)) =
      f ∘ towerRectangleCoordinates m n from funext (split_density α β h)]
    exact map_withDensity_of_comp (measurePreserving_towerRectangleCoordinates m n) f mF
  let hΓ (p : TowerRectangleIndex m n) := isProbabilityMeasure_inverseGammaMeasure (h p.1 p.2)
  have hμ : IsProbabilityMeasure ρ := by dsimp only [ρ]; infer_instance
  have : IsFiniteMeasure ((volume.prod (volume.prod volume)).withDensity f) := hρ ▸ inferInstanceAs (IsFiniteMeasure ρ)
  let κ := anchorPatternKernel (volume : Measure (TowerRectangleLower m n → ℝ))
    (lowerFactor β) (lowerFactor_measurable β) 0
  let η := anchorPatternKernel (volume : Measure (TowerRectangleUpper m n → ℝ))
    (upperFactor α) (upperFactor_measurable α) 0
  refine ⟨κ,η,inferInstanceAs (IsMarkovKernel κ),inferInstanceAs (IsMarkovKernel η),?_⟩
  have hf : IsFiniteMeasure ((volume.prod (volume.prod volume)).withDensity
      (fun p : TowerRectanglePatterns m n ↦ rectangleNormalization α β *
        (lowerFactor β (p.1,p.2.1) * upperFactor α (p.1,p.2.2)))) := inferInstance
  calc
    ρ = (volume.prod (volume.prod volume)).withDensity f := hρ
    _ = ((volume.prod (volume.prod volume)).withDensity f).fst.compProd (κ.prod η) :=
      withDensity_eq_compProd_independentPatterns (volume : Measure (TowerRectangleDiagonal m n → ℝ))
        (volume : Measure (TowerRectangleLower m n → ℝ)) (volume : Measure (TowerRectangleUpper m n → ℝ))
        (fun _ ↦ rectangleNormalization α β) measurable_const (fun _ ↦ rectangleNormalization_pos α β h)
        (lowerFactor β) (lowerFactor_measurable β) (fun _ ↦ ENNReal.ofReal_pos.mpr (Real.exp_pos _))
        (upperFactor α) (upperFactor_measurable α) (fun _ ↦ ENNReal.ofReal_pos.mpr (Real.exp_pos _)) 0 0
    _ = _ := by rw [← hρ]

end HalfSpaceKPZ.Polymer
