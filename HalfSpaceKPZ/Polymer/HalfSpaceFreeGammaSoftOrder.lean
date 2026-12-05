module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaAssociation
public import HalfSpaceKPZ.Probability.PositiveAssociationTilt

/-! # Order comparison for the finite soft log-gamma bridge -/

public section

open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Extending the interior heights by their two fixed endpoints. -/
@[expose] def zigzagPinnedHeights (a b : ℝ) (m : ℕ) (x : Fin m → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then a else if hj : 0 < j ∧ j ≤ m then x ⟨j-1,by omega⟩ else b

theorem zigzagPinnedHeights_zero (a b : ℝ) (m : ℕ) (x : Fin m → ℝ) :
    zigzagPinnedHeights a b m x 0 = a := by simp [zigzagPinnedHeights]

theorem zigzagPinnedHeights_last (a b : ℝ) (m : ℕ) (x : Fin m → ℝ) :
    zigzagPinnedHeights a b m x (m+1) = b := by simp [zigzagPinnedHeights]

theorem zigzagPinnedHeights_at (a b : ℝ) (m : ℕ) (x : Fin m → ℝ) (j : Fin m) :
    zigzagPinnedHeights a b m x (j.val+1) = x j := by
  rw [zigzagPinnedHeights,ite_eq_right (Nat.succ_ne_zero _),dite_eq_left ⟨Nat.zero_lt_succ _,j.isLt⟩]
  rfl

theorem zigzagPinnedHeights_prefixLast (a b : ℝ) (m : ℕ) (x : Fin m → ℝ) :
    zigzagPinnedHeights a b m x m = zigzagPrefixLast a m x := by
  cases m with
  | zero => simp [zigzagPinnedHeights,zigzagPrefixLast]
  | succ m => exact zigzagPinnedHeights_at a b _ x (Fin.last m)

private theorem zigzagPinnedHeights_init (a b : ℝ) (m : ℕ) (x : Fin (m+1) → ℝ) {j : ℕ} (hj : j ≤ m) :
    zigzagPinnedHeights a b m (Fin.init x) j = zigzagPinnedHeights a b (m+1) x j := by
  by_cases hz : j = 0
  · simp [hz,zigzagPinnedHeights]
  · have h₁ : 0 < j ∧ j ≤ m := ⟨Nat.pos_of_ne_zero hz,hj⟩
    have h₂ : 0 < j ∧ j ≤ m+1 := ⟨Nat.pos_of_ne_zero hz,hj.trans (Nat.le_succ _)⟩
    simp only [zigzagPinnedHeights,hz,ite_false,dite_eq_left h₁,dite_eq_left h₂,Fin.init]
    rfl

theorem zigzagPrefixWeight_eq_prod {θ : ℝ} (a b : ℝ) (i m : ℕ) (x : Fin m → ℝ) :
    zigzagPrefixWeight θ a i m x = ∏ j ∈ Finset.range m,
      zigzagLogGammaTransition θ (i+j) (zigzagPinnedHeights a b m x j) (zigzagPinnedHeights a b m x (j+1)) := by
  induction m with
  | zero => simp [zigzagPrefixWeight]
  | succ m ih =>
    rw [Finset.prod_range_succ,zigzagPrefixWeight,ih]
    have hLast : zigzagPinnedHeights a b (m+1) x m = zigzagPrefixLast a m (Fin.init x) :=
      (zigzagPinnedHeights_init a b m x le_rfl).symm.trans (zigzagPinnedHeights_prefixLast a b m (Fin.init x))
    have hAt : zigzagPinnedHeights a b (m+1) x (m+1) = x (Fin.last m) :=
      zigzagPinnedHeights_at a b (m+1) x (Fin.last m)
    rw [hLast,hAt]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [zigzagPinnedHeights_init a b m x hj'.le,zigzagPinnedHeights_init a b m x hj']

/-- The complete unnormalized product of the fixed-endpoint edge laws. -/
@[expose] noncomputable def zigzagPinnedEdgeDensity (θ a b : ℝ) (i m : ℕ) (x : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range (m+1), logInverseGammaDensity θ 1
    (-(zigzagSign (i+j)*(zigzagPinnedHeights a b m x (j+1)-zigzagPinnedHeights a b m x j)))

theorem zigzagPinnedEdgeDensity_eq {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m : ℕ) (x : Fin m → ℝ) :
    zigzagPinnedEdgeDensity θ a b i m x = ENNReal.ofReal
      (zigzagPrefixWeight θ a i m x*zigzagEndpointMass θ b 0 (i+m) (zigzagPrefixLast a m x)) := by
  let d (j : ℕ) := zigzagLogGammaTransition θ (i+j) (zigzagPinnedHeights a b m x j) (zigzagPinnedHeights a b m x (j+1))
  have hF (j : ℕ) : logInverseGammaDensity θ 1
      (-(zigzagSign (i+j)*(zigzagPinnedHeights a b m x (j+1)-zigzagPinnedHeights a b m x j))) = ENNReal.ofReal (d j) := by
    unfold d zigzagLogGammaTransition logInverseGammaDensity
    rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  unfold zigzagPinnedEdgeDensity
  simp only [hF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (zigzagLogGammaTransition_pos hθ _ _ _).le),Finset.prod_range_succ]
  have hProd : (∏ j ∈ Finset.range m, d j) = zigzagPrefixWeight θ a i m x := (zigzagPrefixWeight_eq_prod a b i m x).symm
  rw [hProd]
  congr 2
  rw [zigzagPinnedHeights_last,zigzagPinnedHeights_prefixLast]
  rfl

theorem measurable_zigzagPinnedEdgeDensity {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m : ℕ) :
    Measurable (zigzagPinnedEdgeDensity θ a b i m) := by
  change Measurable (fun x : Fin m → ℝ ↦ zigzagPinnedEdgeDensity θ a b i m x)
  simp_rw [zigzagPinnedEdgeDensity_eq hθ]
  exact ((measurable_zigzagPrefixWeight hθ a i m).mul
    ((measurable_zigzagEndpointMass hθ b 0 (i+m)).comp (measurable_zigzagPrefixLast a m))).ennreal_ofReal

theorem zigzagPinnedEdgeDensity_pos {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m : ℕ) (x : Fin m → ℝ) :
    0 < zigzagPinnedEdgeDensity θ a b i m x := by
  rw [zigzagPinnedEdgeDensity_eq hθ]
  exact ENNReal.ofReal_pos.mpr (mul_pos (zigzagPrefixWeight_pos hθ a i m x)
    (zigzagEndpointMass_bounds hθ b 0 (i+m) (zigzagPrefixLast a m x)).1)

theorem zigzagPinnedEdgeDensity_ne_top {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m : ℕ) (x : Fin m → ℝ) :
    zigzagPinnedEdgeDensity θ a b i m x ≠ ∞ := by
  rw [zigzagPinnedEdgeDensity_eq hθ]
  exact ENNReal.ofReal_ne_top

/-- In the one-line Gibbs tilt each interior height enters its lower
neighbor energy with a nonnegative coefficient. -/
@[expose] noncomputable def zigzagLowerTilt {m : ℕ} (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j) : (Fin m → ℝ) →ᵇ ℝ := by
  let w (x : Fin m → ℝ) := exp (-∑ j, c j*exp (-x j))
  have hW : Continuous w := continuous_exp.comp <| Continuous.neg <|
    continuous_finsetSum _ fun j _ ↦ (continuous_exp.comp (continuous_apply j).neg).const_mul _
  have hI (x : Fin m → ℝ) : w x ∈ Ioc 0 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (exp_nonneg _)))⟩
  exact BoundedContinuousFunction.mkOfBound ⟨w,hW⟩ 1 fun x y ↦ by
    have hx := hI x
    have hy := hI y
    change dist (w x) (w y) ≤ 1
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem zigzagLowerTilt_apply {m : ℕ} (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j) (x : Fin m → ℝ) :
    zigzagLowerTilt c hc x = exp (-∑ j, c j*exp (-x j)) := rfl

theorem monotone_zigzagLowerTilt {m : ℕ} (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j) : Monotone (zigzagLowerTilt c hc) := by
  intro x y hxy
  change exp (-∑ j, c j*exp (-x j)) ≤ exp (-∑ j, c j*exp (-y j))
  exact exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (hxy j))) (hc j)))

/-- The normalized finite log-gamma bridge with lower-neighbor energy. -/
@[expose] noncomputable def zigzagPinnedSoftLaw {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m : ℕ)
    (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j) : ProbabilityMeasure (Fin m → ℝ) :=
  probabilityTilt ⟨zigzagPinnedPrefixLaw θ a b i m 0,(zigzagPinnedPrefixLaw_probability_and_association hθ a b i m 0).1⟩
    (zigzagLowerTilt c hc) (fun _ ↦ exp_pos _)

theorem coe_zigzagPinnedSoftLaw_eq_normalizedDensity {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m : ℕ)
    (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j) :
    let d (x : Fin m → ℝ) := zigzagPinnedEdgeDensity θ a b i m x*ENNReal.ofReal (zigzagLowerTilt c hc x)
    (zigzagPinnedSoftLaw hθ a b i m c hc : Measure (Fin m → ℝ)) =
      volume.withDensity (fun x ↦ (∫⁻ y, d y)⁻¹*d x) := by
  intro d
  let ν := (volume : Measure (Fin m → ℝ))
  let μ : ProbabilityMeasure (Fin m → ℝ) :=
    ⟨zigzagPinnedPrefixLaw θ a b i m 0,(zigzagPinnedPrefixLaw_probability_and_association hθ a b i m 0).1⟩
  let Z := zigzagEndpointMass θ b m i a
  let E (x : Fin m → ℝ) := zigzagPrefixWeight θ a i m x*zigzagEndpointMass θ b 0 (i+m) (zigzagPrefixLast a m x)
  let f (x : Fin m → ℝ) := ENNReal.ofReal (E x/Z)
  let w := zigzagLowerTilt c hc
  have hZ : 0 < Z := (zigzagEndpointMass_bounds hθ b m i a).1
  have mf : Measurable f := ((measurable_zigzagPrefixWeight hθ a i m).mul
    ((measurable_zigzagEndpointMass hθ b 0 (i+m)).comp (measurable_zigzagPrefixLast a m)) |>.div_const Z).ennreal_ofReal
  have hμ : (μ : Measure (Fin m → ℝ)) = ν.withDensity f := by
    change zigzagPinnedPrefixLaw θ a b i m 0 = _
    simp only [zigzagPinnedPrefixLaw,Nat.add_zero,ν,f,E,Z]
  change (probabilityTilt μ w (fun _ ↦ exp_pos _) : Measure (Fin m → ℝ)) = _
  rw [coe_probabilityTilt_eq_withDensity_normalized μ w (fun _ ↦ exp_pos _) ν mf hμ]
  refine withDensity_normalized_eq_of_proportional ν
    (c := (ENNReal.ofReal Z)⁻¹) (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne') fun x ↦ ?_
  change ENNReal.ofReal (E x/Z)*ENNReal.ofReal (w x) = (ENNReal.ofReal Z)⁻¹*d x
  rw [ENNReal.ofReal_div_of_pos hZ,div_eq_mul_inv]
  unfold d
  rw [zigzagPinnedEdgeDensity_eq hθ]
  change ENNReal.ofReal (E x)*(ENNReal.ofReal Z)⁻¹*ENNReal.ofReal (w x) =
    (ENNReal.ofReal Z)⁻¹*(ENNReal.ofReal (E x)*ENNReal.ofReal (w x))
  ac_rfl

/-- Lower-neighbor weights can only increase the probability of a
measurable upper event of the pinned log-gamma path. -/
theorem zigzagPinnedPrefixLaw_le_softLaw {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m : ℕ)
    (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j) {A : Set (Fin m → ℝ)}
    (mA : MeasurableSet A) (hA : IsUpperSet A) :
    zigzagPinnedPrefixLaw θ a b i m 0 A ≤ (zigzagPinnedSoftLaw hθ a b i m c hc : Measure _) A := by
  let μ : ProbabilityMeasure (Fin m → ℝ) :=
    ⟨zigzagPinnedPrefixLaw θ a b i m 0,(zigzagPinnedPrefixLaw_probability_and_association hθ a b i m 0).1⟩
  have h : IsPositivelyAssociated (μ : Measure (Fin m → ℝ)) :=
    (zigzagPinnedPrefixLaw_probability_and_association hθ a b i m 0).2
  exact h.measure_le_probabilityTilt (zigzagLowerTilt c hc) (fun _ ↦ exp_pos _)
    (fun x ↦ exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (exp_nonneg (-x j)))))
    (monotone_zigzagLowerTilt c hc) mA hA

end HalfSpaceKPZ.Polymer
