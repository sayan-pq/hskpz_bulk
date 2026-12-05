module

public import HalfSpaceKPZ.Polymer.BarraquandWangInputPolynomial

/-! # Polynomial reciprocal-energy domination in the trapezoid output law -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- The half reciprocal energy in independent output log coordinates. -/
@[expose] def bwTrapezoidHalfEnergy {T m : ℕ}
    (y : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) : ℝ :=
  grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) (bwTrapezoidPaddedOutput y)/2

theorem measurable_bwTrapezoidHalfEnergy {T m : ℕ} :
    Measurable (bwTrapezoidHalfEnergy (T := T) (m := m)) := by
  unfold bwTrapezoidHalfEnergy grskEnergyOn
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro p _
  have hp := measurable_bwTrapezoidPaddedOutput_val (T := T) (m := m) p
  have hn := measurable_bwTrapezoidPaddedOutput_val (T := T) (m := m) (previousIndex p.1,p.2)
  have hw := measurable_bwTrapezoidPaddedOutput_val (T := T) (m := m) (p.1,previousIndex p.2)
  unfold grskIncoming
  split_ifs <;> fun_prop

/-- At every output the northwest reciprocal is part of the half energy. -/
theorem bwTrapezoid_nw_le_halfEnergy {T m : ℕ} (hm : m ≤ T)
    (y : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) :
    let z := (bwTrapezoidStripCoordinates T m hm y).1
    1/(2*exp (bwStripDiagonal z 0 0)) ≤ bwTrapezoidHalfEnergy y := by
  intro z
  let X := bwTrapezoidPaddedOutput y
  unfold bwTrapezoidHalfEnergy
  have hX : grskTranspose X = X := grskTranspose_reflectLower _
  have hE := grskEnergyOn_bwTrapezoid_split hm X hX
  have hN : bwStripDiagonal z 0 0 = log (bwTrapezoidValue X 0 0) :=
    bwTrapezoidStripCoordinates_strip T m hm y 0 0
  have hP : 0 < bwTrapezoidValue X 0 0 := (X _).property
  change _ ≤ grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) X/2
  rw [hN,exp_log hP,hE]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro e _
  unfold bwTrapezoidSliceEnergy bwTrapezoidValue
  exact add_nonneg (sum_nonneg fun _ _ ↦ div_nonneg (X _).property.le (X _).property.le)
    (sum_nonneg fun _ _ ↦ div_nonneg (X _).property.le (X _).property.le)

private theorem bwTrapezoidIncomingEnergy_congr {T m : ℕ} {X Y : BWTrapezoidArray T}
    (h : ∀ p ∈ grskReflectedTrapezoid (m:ℤ), X p = Y p) :
    grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) X =
      grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) Y := by
  unfold grskEnergyOn
  apply sum_congr rfl
  intro p hp
  have hn := h (previousIndex p.1,p.2) (grskReflectedTrapezoid_downward hp ⟨Nat.sub_le ..,le_rfl⟩)
  have hw := h (p.1,previousIndex p.2) (grskReflectedTrapezoid_downward hp ⟨le_rfl,Nat.sub_le ..⟩)
  simp only [grskIncoming,h p hp,hn,hw]

/-- The output half energy is the sum of reciprocals of the independently
rescaled input weights, all with the original Gamma scale. -/
theorem bwTrapezoidHalfEnergy_logSweep {T m : ℕ}
    (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) :
    bwTrapezoidHalfEnergy (grskTrapezoidLogSweep (T:ℤ) (m:ℤ) x) =
      ∑ p : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ), grskSymmetricScale p.val * exp (-x p) := by
  let W := bwTrapezoidPaddedOutput x
  let X := grskSweep (grskReflectedTrapezoidOrder (T:ℤ) (m:ℤ)) W
  have hW : grskTranspose W = W := grskTranspose_reflectLower _
  have hX : grskTranspose X = X := grskReflectedTrapezoidSweep_symmetric (T:ℤ) (m:ℤ) W hW
  have hP (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1))
      (hp : p ∈ grskReflectedTrapezoid (m:ℤ)) :
      bwTrapezoidPaddedOutput (grskTrapezoidLogSweep (T:ℤ) (m:ℤ) x) p = X p :=
    grskReflectLower_expArray_pad_log_eqOn hX hp
  unfold bwTrapezoidHalfEnergy
  rw [bwTrapezoidIncomingEnergy_congr hP]
  have hE := grskEnergyOn_reflectedTrapezoidSweep (T:ℤ) (m:ℤ) W
  change grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) X = _ at hE
  rw [hE,← sum_lower_ideal_scale (grskReflectedTrapezoid (m:ℤ))
    mem_grskReflectedTrapezoid_swap (fun p ↦ 1/(W p).val)
    (fun p ↦ congrArg (fun v : PositiveWeight ↦ 1/v.val) (congrFun hW p))]
  apply sum_congr rfl
  intro p _
  congr 1
  have hRep : grskLowerRepresentative p.val.val = p.val := by
    unfold grskLowerRepresentative
    rw [dite_eq_left p.val.property]
  change 1/exp (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x (grskLowerRepresentative p.val.val)) =
    exp (-x p)
  rw [hRep,grskTrapezoidPadLogCoordinates,dite_eq_left p.property,exp_neg,one_div]

/-- The correction at the output half energy is integrable for some
polynomial power, by the conserved energy and the actual input law. -/
theorem exists_integrable_bwTrapezoidHalfEnergy_correction {T m : ℕ}
    (hm : m ≤ T) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) :
    ∃ r : ℕ, Integrable (fun y ↦ bwPolynomialCorrection r (bwTrapezoidHalfEnergy y))
      (volume.withDensity (grskTrapezoidLogOutputDensity (T := (T:ℤ)) (m := (m:ℤ))
        (Int.natCast_nonneg m) (by exact_mod_cast hm) θ α)) := by
  let I := GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ)
  let a (p : I) := grskSymmetricShape θ α p.val
  let c (p : I) := grskSymmetricScale p.val
  obtain ⟨r,hr⟩ := exists_nat_gt (max (θ+α) (2*θ))
  refine ⟨r*Fintype.card I,?_⟩
  have hA (i : I) : a i < r := by
    unfold a grskSymmetricShape
    split_ifs
    · exact (le_max_left ..).trans_lt hr
    · exact (le_max_right ..).trans_lt hr
  have hi := integrable_logGammaArrayLaw_polynomialCorrection a c
    (fun i ↦ grskSymmetricShape_pos hθ hα i.val) (fun i ↦ grskSymmetricScale_pos i.val) r hA
  have hLaw := map_grskTrapezoidLogSweep_density (T := (T:ℤ)) (m := (m:ℤ))
    (Int.natCast_nonneg m) (by exact_mod_cast hm) hθ hα
  have mG := (measurePreserving_log_grskReflectedTrapezoid (T:ℤ) (m:ℤ)).measurable
  have mE := measurable_bwTrapezoidHalfEnergy (T := T) (m := m)
  let F (y : I → ℝ) := bwPolynomialCorrection (r*Fintype.card I) (bwTrapezoidHalfEnergy y)
  have mF : Measurable F := by unfold F bwPolynomialCorrection; fun_prop
  rw [← hLaw,integrable_map_measure mF.aestronglyMeasurable mG.aemeasurable]
  have he : F ∘ grskTrapezoidLogSweep (T:ℤ) (m:ℤ) = fun x ↦ bwPolynomialCorrection (r*Fintype.card I)
      (∑ i, c i*exp (-x i)) := by
    funext x
    exact congrArg (bwPolynomialCorrection (r*Fintype.card I)) (bwTrapezoidHalfEnergy_logSweep x)
  rwa [he]

end HalfSpaceKPZ.Polymer
