module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity

/-! # Spectral log-gamma densities in rectangular gRSK coordinates -/

noncomputable section

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The type of row `i`, read from the right edge of the rectangular output. -/
@[expose] def grskRectangularRowType {m n : ℕ} (T : GRSKRectangle (m+1) (n+1))
    (i : Fin (m+1)) : ℝ :=
  grskDiagonalProduct T i (Fin.last n) (min i.val n+1) /
    if i.val = 0 then 1 else
      grskDiagonalProduct T (previousIndex i) (Fin.last n) (min (previousIndex i).val n+1)

/-- The type of column `j`, read from the bottom edge of the rectangular output. -/
@[expose] def grskRectangularColumnType {m n : ℕ} (T : GRSKRectangle (m+1) (n+1))
    (j : Fin (n+1)) : ℝ :=
  grskDiagonalProduct T (Fin.last m) j (min m j.val+1) /
    if j.val = 0 then 1 else
      grskDiagonalProduct T (Fin.last m) (previousIndex j) (min m (previousIndex j).val+1)

/-- The logarithm of the unnormalized rectangular output density. -/
@[expose] def grskRectangularSpectralLogWeight {m n : ℕ} (α : Fin (m+1) → ℝ)
    (β : Fin (n+1) → ℝ) (T : GRSKRectangle (m+1) (n+1)) : ℝ :=
  -grskReciprocalEnergy T - (∑ i, α i * Real.log (grskRectangularRowType T i)) -
    ∑ j, β j * Real.log (grskRectangularColumnType T j)

/-- The rectangular output density in independent log coordinates, including the Gamma factors. -/
@[expose] def grskRectangularSpectralDensity {m n : ℕ} (α : Fin (m+1) → ℝ)
    (β : Fin (n+1) → ℝ) (T : GRSKRectangle (m+1) (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ p : Fin (m+1) × Fin (n+1), (Real.Gamma (α p.1+β p.2))⁻¹) *
    Real.exp (grskRectangularSpectralLogWeight α β T))

private theorem measurable_grskDiagonalProduct_expArray {m n : ℕ} (i : Fin m) (j : Fin n) (k : ℕ) :
    Measurable (fun x : (Fin m × Fin n) → ℝ => grskDiagonalProduct (expArray x) i j k) := by
  unfold grskDiagonalProduct
  exact Finset.measurable_prod _ fun _ _ => Real.measurable_exp.comp (measurable_pi_apply _)

private theorem measurable_grskRectangularRowType_expArray {m n : ℕ} (i : Fin (m+1)) :
    Measurable (fun x : (Fin (m+1) × Fin (n+1)) → ℝ => grskRectangularRowType (expArray x) i) := by
  unfold grskRectangularRowType
  split_ifs
  · exact (measurable_grskDiagonalProduct_expArray _ _ _).div measurable_const
  · exact (measurable_grskDiagonalProduct_expArray _ _ _).div (measurable_grskDiagonalProduct_expArray _ _ _)

private theorem measurable_grskRectangularColumnType_expArray {m n : ℕ} (j : Fin (n+1)) :
    Measurable (fun x : (Fin (m+1) × Fin (n+1)) → ℝ => grskRectangularColumnType (expArray x) j) := by
  unfold grskRectangularColumnType
  split_ifs
  · exact (measurable_grskDiagonalProduct_expArray _ _ _).div measurable_const
  · exact (measurable_grskDiagonalProduct_expArray _ _ _).div (measurable_grskDiagonalProduct_expArray _ _ _)

private theorem measurable_grskReciprocalEnergy_expArray (m n : ℕ) :
    Measurable (fun x : (Fin m × Fin n) → ℝ => grskReciprocalEnergy (expArray x)) := by
  unfold grskReciprocalEnergy grskEnergyOn
  apply Finset.measurable_sum
  intro p _
  unfold grskIncoming
  split_ifs <;> simp only [expArray] <;> fun_prop

theorem measurable_grskRectangularSpectralDensity_expArray {m n : ℕ} (α : Fin (m+1) → ℝ)
    (β : Fin (n+1) → ℝ) :
    Measurable (fun x : (Fin (m+1) × Fin (n+1)) → ℝ => grskRectangularSpectralDensity α β (expArray x)) := by
  unfold grskRectangularSpectralDensity grskRectangularSpectralLogWeight
  have hR := Finset.measurable_sum (Finset.univ : Finset (Fin (m+1))) (fun i _ =>
    (measurable_grskRectangularRowType_expArray (n := n) i).log.const_mul (α i))
  have hC := Finset.measurable_sum (Finset.univ : Finset (Fin (n+1))) (fun j _ =>
    (measurable_grskRectangularColumnType_expArray (m := m) j).log.const_mul (β j))
  exact (measurable_const.mul (((measurable_grskReciprocalEnergy_expArray (m+1) (n+1)).neg.sub hR).sub hC).exp).ennreal_ofReal

private theorem grskRectangularSpectralLogWeight_input {m n : ℕ} (α : Fin (m+1) → ℝ)
    (β : Fin (n+1) → ℝ) (w : GRSKRectangle (m+1) (n+1)) :
    grskRectangularSpectralLogWeight α β (geometricRSKRectangle (m+1) (n+1) w) =
      ∑ p, (-(α p.1+β p.2)*Real.log (w p).val - (w p).val⁻¹) := by
  have hr (i : Fin (m+1)) : grskRectangularRowType (geometricRSKRectangle (m+1) (n+1) w) i =
      ∏ j, (w (i,j)).val := geometricRSKRectangle_row_type w i
  have hc (j : Fin (n+1)) : grskRectangularColumnType (geometricRSKRectangle (m+1) (n+1) w) j =
      ∏ i, (w (i,j)).val := geometricRSKRectangle_col_type w j
  have hR : (∑ i, α i * Real.log (grskRectangularRowType (geometricRSKRectangle (m+1) (n+1) w) i)) =
      ∑ p : Fin (m+1) × Fin (n+1), α p.1 * Real.log (w p).val := by
    simp_rw [hr, Real.log_prod (fun j _ => (w _).property.ne'), Finset.mul_sum]
    rw [Fintype.sum_prod_type]
  have hC : (∑ j, β j * Real.log (grskRectangularColumnType (geometricRSKRectangle (m+1) (n+1) w) j)) =
      ∑ p : Fin (m+1) × Fin (n+1), β p.2 * Real.log (w p).val := by
    simp_rw [hc, Real.log_prod (fun i _ => (w _).property.ne'), Finset.mul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [grskRectangularSpectralLogWeight, hR, hC, grskReciprocalEnergy_geometricRSKRectangle]
  simp only [one_div, neg_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  ring

private theorem grskRectangularSpectral_input_density_eq {m n : ℕ} (α : Fin (m+1) → ℝ)
    (β : Fin (n+1) → ℝ) (h : ∀ i j, 0 < α i+β j) (w : GRSKRectangle (m+1) (n+1)) :
    (∏ p, logInverseGammaDensity (α p.1+β p.2) 1 (logArray w p)) =
      grskRectangularSpectralDensity α β (geometricRSKRectangle (m+1) (n+1) w) := by
  rw [logInverseGammaDensity_prod (fun p => α p.1+β p.2) (fun _ => 1) (logArray w)
    (fun p => h p.1 p.2) (fun _ => one_pos)]
  rw [grskRectangularSpectralDensity, grskRectangularSpectralLogWeight_input]
  simp only [Real.one_rpow, one_div, one_mul, logArray, Real.exp_neg, Real.exp_log (w _).property]

/-- For independent inverse-gamma vertices of shapes `α i + β j`, the exact
rectangular gRSK pushforward of the log weights has the spectral output density. -/
theorem map_geometricRSK_rectangular_spectral_logGamma_density {m n : ℕ}
    (α : Fin (m+1) → ℝ) (β : Fin (n+1) → ℝ) (h : ∀ i j, 0 < α i+β j) :
    ((Measure.pi (fun p : Fin (m+1) × Fin (n+1) => inverseGammaMeasure (α p.1+β p.2))).map
        (fun x p => Real.log (x p))).map (grskLogged (geometricRSKRectangle (m+1) (n+1))) =
      volume.withDensity (fun x => grskRectangularSpectralDensity α β (expArray x)) := by
  have hLog := map_log_scale_inverseGammaPi (I := Fin (m+1) × Fin (n+1)) (fun p => α p.1+β p.2)
    (fun _ => 1) (fun p => h p.1 p.2) (fun _ => one_pos)
  simp only [one_mul] at hLog
  rw [hLog]
  let g := grskLogged (geometricRSKRectangle (m+1) (n+1))
  let f (x : (Fin (m+1) × Fin (n+1)) → ℝ) := grskRectangularSpectralDensity α β (expArray x)
  have he : (fun y : (Fin (m+1) × Fin (n+1)) → ℝ =>
      ∏ p, logInverseGammaDensity (α p.1+β p.2) 1 (y p)) = f ∘ g := by
    funext y
    change _ = grskRectangularSpectralDensity α β
      (expArray (logArray (geometricRSKRectangle (m+1) (n+1) (expArray y))))
    rw [expArray_logArray]
    simpa only [logArray, expArray, Real.log_exp] using
      grskRectangularSpectral_input_density_eq α β h (expArray y)
  rw [he]
  exact map_withDensity_of_comp (measurePreserving_log_geometricRSKRectangle (m+1) (n+1))
    f (measurable_grskRectangularSpectralDensity_expArray α β)

end HalfSpaceKPZ.Polymer
