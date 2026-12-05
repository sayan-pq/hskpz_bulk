module

public import HalfSpaceKPZ.Polymer.GeometricRSKType
public import HalfSpaceKPZ.Polymer.GeometricRSKEnergy
public import HalfSpaceKPZ.Polymer.GeometricRSKSymmetricType
public import HalfSpaceKPZ.Polymer.GeometricRSKSymmetricVolume
public import HalfSpaceKPZ.Polymer.LogGammaProductDensity

/-! # Log-coordinate densities for the square log-gamma anchor -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace HalfSpaceKPZ.Polymer

/-- Contributions of incoming edges in the lower triangle. A north edge
belongs to it when its ending row exceeds the ending column. A west edge
belongs to it when the ending row is at least the ending column. -/
@[expose] def grskLowerIncoming {n : ℕ} (T : GRSKRectangle n n) (i j : Fin n) : ℝ :=
  (if j < i then (T (previousIndex i,j)).val else 0) +
    (if j ≤ i ∧ j.val ≠ 0 then (T (i,previousIndex j)).val else 0)

/-- The reciprocal energy of the lower pattern, including its edges to and
from the shared diagonal. -/
@[expose] noncomputable def grskLowerEnergy {n : ℕ} (T : GRSKRectangle n n) : ℝ :=
  ∑ p : Fin n × Fin n, grskLowerIncoming T p.1 p.2 / (T p).val

private theorem grskIncoming_split {n : ℕ} (T : GRSKRectangle (n+1) (n+1))
    (i j : Fin (n+1)) :
    grskIncoming T i j =
      (if (i,j) = (0,0) then 1 else 0) +
        grskLowerIncoming T i j + grskLowerIncoming (grskTranspose T) j i := by
  unfold grskLowerIncoming grskIncoming
  simp only [grskTranspose, Prod.swap_prod_mk]
  have hpair : (i,j) = (0,0) ↔ i.val = 0 ∧ j.val = 0 := by
    rw [Prod.mk.injEq]
    constructor
    · exact fun ⟨hi,hj⟩ ↦ ⟨congrArg Fin.val hi, congrArg Fin.val hj⟩
    · exact fun ⟨hi,hj⟩ ↦ ⟨Fin.ext hi, Fin.ext hj⟩
  simp only [hpair]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · have hn : ¬ j < i := by omega
    have hw : ¬ i < j := by omega
    simp [hi, hj, hn, hw]
  · have hn : ¬ j < i := by omega
    have hw : i < j := by omega
    simp [hi, hj, hn, hw, hw.not_ge]
  · have hn : j < i := by omega
    have hw : ¬ i < j := by omega
    simp [hi, hj, hn, hw, hn.not_ge]
  · rcases lt_trichotomy j i with h | h | h
    · simp [hi, hj, h, h.le, h.not_ge, h.asymm]
    · simp [hi, h, add_comm]
    · simp [hi, hj, h, h.le, h.not_ge, h.asymm, add_comm]

/-- The full reciprocal energy separates into the two triangular patterns
and the northwest diagonal entry. -/
theorem grskReciprocalEnergy_split {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) :
    grskReciprocalEnergy T = 1 / (T (0,0)).val + grskLowerEnergy T + grskLowerEnergy (grskTranspose T) := by
  classical
  unfold grskReciprocalEnergy grskEnergyOn grskLowerEnergy
  simp_rw [grskIncoming_split, add_div, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_eq_single (0,0)]
    · simp
    · intro p _ hp
      have he : (p.1,p.2) ≠ (0,0) := hp
      rw [ite_eq_right he, zero_div]
    · simp
  · apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro p
    rfl

/-- The type ratio read from the lower pattern at a bottom-edge column. -/
@[expose] noncomputable def grskColumnType {n : ℕ}
    (T : GRSKRectangle (n+1) (n+1)) (j : Fin (n+1)) : ℝ :=
  grskDiagonalProduct T (Fin.last n) j (min n j.val + 1) /
    if j.val = 0 then 1 else
      grskDiagonalProduct T (Fin.last n) (previousIndex j) (min n (previousIndex j).val + 1)

@[expose] noncomputable def grskColumnLogType {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) : ℝ :=
  ∑ j, Real.log (grskColumnType T j)

theorem grskColumnLogType_geometricRSKRectangle {n : ℕ} (w : GRSKRectangle (n+1) (n+1)) :
    grskColumnLogType (geometricRSKRectangle (n+1) (n+1) w) =
      ∑ p : Fin (n+1) × Fin (n+1), Real.log (w p).val := by
  unfold grskColumnLogType
  have ht (j : Fin (n+1)) :
      grskColumnType (geometricRSKRectangle (n+1) (n+1) w) j =
        ∏ i, (w (i,j)).val := geometricRSKRectangle_col_type w j
  simp_rw [ht, Real.log_prod (fun i _ ↦ (w _).property.ne')]
  calc
    (∑ j : Fin (n+1), ∑ i : Fin (n+1), Real.log (w (i,j)).val) =
        ∑ i : Fin (n+1), ∑ j : Fin (n+1), Real.log (w (i,j)).val := Finset.sum_comm
    _ = _ := (Fintype.sum_prod_type (fun p : Fin (n+1) × Fin (n+1) ↦ Real.log (w p).val)).symm

theorem grskColumnLogType_transpose_geometricRSKRectangle {n : ℕ} (w : GRSKRectangle (n+1) (n+1)) :
    grskColumnLogType (grskTranspose (geometricRSKRectangle (n+1) (n+1) w)) =
      ∑ p : Fin (n+1) × Fin (n+1), Real.log (w p).val := by
  rw [geometricRSKRectangle_transpose, grskColumnLogType_geometricRSKRectangle]
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro p
  rfl

/-- The exponent that depends on a single triangular log-gamma pattern. -/
@[expose] noncomputable def grskPatternLogDensity {n : ℕ} (θ : ℝ) (T : GRSKRectangle (n+1) (n+1)) : ℝ :=
  -grskLowerEnergy T - θ * grskColumnLogType T

theorem map_withDensity_of_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} (hg : MeasurePreserving g μ ν)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = ν.withDensity f := by
  apply Measure.ext
  intro s hs
  let G : Y → ℝ≥0∞ := s.indicator 1
  have hG : Measurable G := measurable_const.indicator hs
  have h := hg.lintegral_comp (hf.mul hG)
  rw [← lintegral_indicator_one hs, lintegral_map hG hg.measurable]
  change (∫⁻ x, (G ∘ g) x ∂μ.withDensity (f ∘ g)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp hg.measurable) (hG.comp hg.measurable)]
  rw [← lintegral_indicator_one hs, lintegral_withDensity_eq_lintegral_mul _ hf hG]
  exact h

theorem logInverseGammaDensity_prod {I : Type*} [Fintype I] (a c x : I → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    (∏ i, logInverseGammaDensity (a i) (c i) (x i)) =
      ENNReal.ofReal ((∏ i, c i ^ a i / Real.Gamma (a i)) *
        Real.exp (∑ i, (-a i * x i - c i * Real.exp (-x i)))) := by
  unfold logInverseGammaDensity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
    (mul_pos (div_pos (Real.rpow_pos_of_pos (hc i) _) (Real.Gamma_pos_of_pos (ha i)))
      (Real.exp_pos _)).le), Finset.prod_mul_distrib, Real.exp_sum]

theorem expArray_logArray {I : Type*} (w : I → PositiveWeight) : expArray (logArray w) = w := by
  funext p
  exact Subtype.ext (Real.exp_log (w p).property)

theorem measurable_grskLowerEnergy_expArray (n : ℕ) :
    Measurable (fun x : (Fin n × Fin n) → ℝ ↦ grskLowerEnergy (expArray x)) := by
  unfold grskLowerEnergy
  apply Finset.measurable_sum
  intro p _
  unfold grskLowerIncoming
  split_ifs <;> simp only [expArray] <;> fun_prop

theorem measurable_grskColumnType_expArray (n : ℕ) (j : Fin (n+1)) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskColumnType (expArray x) j) := by
  unfold grskColumnType
  by_cases h : j.val = 0
  · simp only [h, ite_true, div_one, grskDiagonalProduct, expArray]
    exact Finset.measurable_prod _ fun _ _ ↦ Real.measurable_exp.comp (measurable_pi_apply _)
  · simp only [h, ite_false, grskDiagonalProduct, expArray]
    exact (Finset.measurable_prod _ fun _ _ ↦ Real.measurable_exp.comp (measurable_pi_apply _)).div
      (Finset.measurable_prod _ fun _ _ ↦ Real.measurable_exp.comp (measurable_pi_apply _))

private theorem measurable_grskColumnLogType_expArray (n : ℕ) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskColumnLogType (expArray x)) := by
  unfold grskColumnLogType
  exact Finset.measurable_sum _ (fun j _ ↦ (measurable_grskColumnType_expArray n j).log)

theorem measurable_grskPatternLogDensity_expArray (n : ℕ) (θ : ℝ) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskPatternLogDensity θ (expArray x)) :=
  (measurable_grskLowerEnergy_expArray (n+1)).neg.sub
    (measurable_const.mul (measurable_grskColumnLogType_expArray n))

/-- The full square pushforward density, including its normalizing constant. -/
@[expose] noncomputable def grskFullOutputDensity {n : ℕ} (θ : ℝ)
    (T : GRSKRectangle (n+1) (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ _ : Fin (n+1) × Fin (n+1), (Real.Gamma (2 * θ))⁻¹) *
    Real.exp (-1 / (T (0,0)).val + grskPatternLogDensity θ T +
      grskPatternLogDensity θ (grskTranspose T)))

theorem measurable_grskFullOutputDensity_expArray (n : ℕ) (θ : ℝ) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskFullOutputDensity θ (expArray x)) := by
  unfold grskFullOutputDensity
  have hperm : Measurable (fun (x : (Fin (n+1) × Fin (n+1)) → ℝ)
      (p : Fin (n+1) × Fin (n+1)) ↦ x p.swap) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hθ := measurable_grskPatternLogDensity_expArray n θ
  have hU : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦
      grskPatternLogDensity θ (grskTranspose (expArray x))) := hθ.comp hperm
  have hbase : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ -1 / (expArray x (0,0)).val) := by
    simp only [expArray]
    fun_prop
  exact (measurable_const.mul ((hbase.add hθ).add hU).exp).ennreal_ofReal

private theorem full_input_density_eq {n : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (w : GRSKRectangle (n+1) (n+1)) :
    (∏ p, logInverseGammaDensity (2 * θ) 1 (logArray w p)) =
      grskFullOutputDensity θ (geometricRSKRectangle (n+1) (n+1) w) := by
  let T := geometricRSKRectangle (n+1) (n+1) w
  rw [logInverseGammaDensity_prod (fun _ ↦ 2 * θ) (fun _ ↦ 1) (logArray w)
    (fun _ ↦ mul_pos two_pos hθ) (fun _ ↦ one_pos)]
  unfold grskFullOutputDensity grskPatternLogDensity
  simp only [Real.one_rpow, one_div, one_mul, logArray, Real.exp_neg, Real.exp_log (w _).property]
  congr 2
  congr 1
  have hE := grskReciprocalEnergy_split T
  change grskReciprocalEnergy (geometricRSKRectangle (n+1) (n+1) w) = _ at hE
  rw [grskReciprocalEnergy_geometricRSKRectangle] at hE
  have hL := grskColumnLogType_geometricRSKRectangle w
  have hU := grskColumnLogType_transpose_geometricRSKRectangle w
  change _ = -1 / (T (0,0)).val + (-grskLowerEnergy T - θ * grskColumnLogType T) +
    (-grskLowerEnergy (grskTranspose T) - θ * grskColumnLogType (grskTranspose T))
  rw [hL, hU]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
  have hE' : (∑ p, (w p).val⁻¹) =
      (T (0,0)).val⁻¹ + grskLowerEnergy T + grskLowerEnergy (grskTranspose T) := by
    simpa only [one_div] using hE
  rw [hE']
  ring

/-- The law of the full-space log-gamma output has the two-pattern density. -/
theorem map_geometricRSK_full_logGamma_density {n : ℕ} (θ : ℝ) (hθ : 0 < θ) :
    ((Measure.pi (fun _ : Fin (n+1) × Fin (n+1) ↦ inverseGammaMeasure (2 * θ))).map
        (fun x p ↦ Real.log (1 * x p))).map
        (grskLogged (geometricRSKRectangle (n+1) (n+1))) =
      volume.withDensity (fun x ↦ grskFullOutputDensity θ (expArray x)) := by
  rw [map_log_scale_inverseGammaPi (fun _ ↦ 2 * θ) (fun _ ↦ 1)
    (fun _ ↦ mul_pos two_pos hθ) (fun _ ↦ one_pos)]
  let g := grskLogged (geometricRSKRectangle (n+1) (n+1))
  let f := fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskFullOutputDensity θ (expArray x)
  have he : (fun y : (Fin (n+1) × Fin (n+1)) → ℝ ↦
      ∏ p, logInverseGammaDensity (2 * θ) 1 (y p)) = f ∘ g := by
    funext y
    change _ = grskFullOutputDensity θ
      (expArray (logArray (geometricRSKRectangle (n+1) (n+1) (expArray y))))
    rw [expArray_logArray]
    simpa only [logArray, expArray, Real.log_exp] using full_input_density_eq θ hθ (expArray y)
  rw [he]
  exact map_withDensity_of_comp (measurePreserving_log_geometricRSKRectangle (n+1) (n+1))
    f (measurable_grskFullOutputDensity_expArray n θ)

/-- The exponent of a triangular Whittaker pattern with a real parameter for
each column of the input weights. -/
@[expose] noncomputable def grskSpectralPatternLogDensity {n : ℕ} (β : Fin (n+1) → ℝ)
    (T : GRSKRectangle (n+1) (n+1)) : ℝ :=
  -grskLowerEnergy T - ∑ j, β j * Real.log (grskColumnType T j)

theorem measurable_grskSpectralPatternLogDensity_expArray {n : ℕ} (β : Fin (n+1) → ℝ) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskSpectralPatternLogDensity β (expArray x)) :=
  (measurable_grskLowerEnergy_expArray (n+1)).neg.sub
    (Finset.measurable_sum _ (fun j _ ↦ ((measurable_grskColumnType_expArray n j).log).const_mul (β j)))

/-- The unnormalized product of two triangular Whittaker weights and the
northwest factor, in square gRSK output coordinates. -/
@[expose] noncomputable def grskSpectralFullOutputWeight {n : ℕ} (α β : Fin (n+1) → ℝ)
    (T : GRSKRectangle (n+1) (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-1 / (T (0,0)).val + grskSpectralPatternLogDensity β T +
    grskSpectralPatternLogDensity α (grskTranspose T)))

theorem measurable_grskSpectralFullOutputWeight_expArray {n : ℕ} (α β : Fin (n+1) → ℝ) :
    Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ grskSpectralFullOutputWeight α β (expArray x)) := by
  unfold grskSpectralFullOutputWeight
  have hperm : Measurable (fun (x : (Fin (n+1) × Fin (n+1)) → ℝ) p ↦ x (Prod.swap p)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hU : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦
      grskSpectralPatternLogDensity α (grskTranspose (expArray x))) :=
    (measurable_grskSpectralPatternLogDensity_expArray α).comp hperm
  have hbase : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ -1 / (expArray x (0,0)).val) := by
    simp only [expArray]
    fun_prop
  exact (((hbase.add (measurable_grskSpectralPatternLogDensity_expArray β)).add hU).exp).ennreal_ofReal

theorem grskSpectralPatternLogType_input {n : ℕ} (β : Fin (n+1) → ℝ)
    (w : GRSKRectangle (n+1) (n+1)) :
    (∑ j, β j * Real.log (grskColumnType (geometricRSKRectangle (n+1) (n+1) w) j)) =
      ∑ p : Fin (n+1) × Fin (n+1), β p.2 * Real.log (w p).val := by
  have ht (j : Fin (n+1)) : grskColumnType (geometricRSKRectangle (n+1) (n+1) w) j =
      ∏ i, (w (i,j)).val := geometricRSKRectangle_col_type w j
  simp_rw [ht,Real.log_prod (fun i _ ↦ (w _).property.ne'),Finset.mul_sum]
  rw [Fintype.sum_prod_type,Finset.sum_comm]

private theorem spectral_input_density_eq {n : ℕ} (α β : Fin (n+1) → ℝ)
    (h : ∀ i j, 0 < α i + β j) (w : GRSKRectangle (n+1) (n+1)) :
    (∏ p, logInverseGammaDensity (α p.1 + β p.2) 1 (logArray w p)) =
      ENNReal.ofReal (∏ p : Fin (n+1) × Fin (n+1), (Real.Gamma (α p.1 + β p.2))⁻¹) *
        grskSpectralFullOutputWeight α β (geometricRSKRectangle (n+1) (n+1) w) := by
  let T := geometricRSKRectangle (n+1) (n+1) w
  rw [logInverseGammaDensity_prod (fun p ↦ α p.1 + β p.2) (fun _ ↦ 1) (logArray w)
    (fun p ↦ h p.1 p.2) (fun _ ↦ one_pos)]
  unfold grskSpectralFullOutputWeight grskSpectralPatternLogDensity
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun p _ ↦ inv_nonneg.mpr (Real.Gamma_pos_of_pos (h p.1 p.2)).le)]
  simp only [Real.one_rpow,one_div,one_mul,logArray,Real.exp_neg,Real.exp_log (w _).property]
  congr 2
  congr 1
  have hE := grskReciprocalEnergy_split T
  change grskReciprocalEnergy (geometricRSKRectangle (n+1) (n+1) w) = _ at hE
  rw [grskReciprocalEnergy_geometricRSKRectangle] at hE
  have hU : (∑ p : Fin (n+1) × Fin (n+1), α p.2 * Real.log (grskTranspose w p).val) =
      ∑ p : Fin (n+1) × Fin (n+1), α p.1 * Real.log (w p).val := by
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro p
    rfl
  rw [geometricRSKRectangle_transpose,grskSpectralPatternLogType_input,grskSpectralPatternLogType_input,hU]
  simp only [sub_eq_add_neg,neg_mul,add_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  have hE' : (∑ p, (w p).val⁻¹) = (T (0,0)).val⁻¹ + grskLowerEnergy T + grskLowerEnergy (grskTranspose T) := by
    simpa only [one_div] using hE
  rw [hE']
  rw [← geometricRSKRectangle_transpose]
  dsimp only [T]
  ring

/-- The exact square output density for independent inverse-gamma vertex
weights of shapes `α i + β j`. -/
theorem map_geometricRSK_spectral_logGamma_density {n : ℕ} (α β : Fin (n+1) → ℝ)
    (h : ∀ i j, 0 < α i + β j) :
    ((Measure.pi (fun p : Fin (n+1) × Fin (n+1) ↦ inverseGammaMeasure (α p.1 + β p.2))).map
        (fun x p ↦ Real.log (1 * x p))).map
        (grskLogged (geometricRSKRectangle (n+1) (n+1))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (∏ p : Fin (n+1) × Fin (n+1),
        (Real.Gamma (α p.1 + β p.2))⁻¹) * grskSpectralFullOutputWeight α β (expArray x)) := by
  rw [map_log_scale_inverseGammaPi (I := Fin (n+1) × Fin (n+1)) (fun p ↦ α p.1 + β p.2) (fun _ ↦ 1)
    (fun p ↦ h p.1 p.2) (fun _ ↦ one_pos)]
  let g := grskLogged (geometricRSKRectangle (n+1) (n+1))
  let f (x : (Fin (n+1) × Fin (n+1)) → ℝ) := ENNReal.ofReal
    (∏ p : Fin (n+1) × Fin (n+1), (Real.Gamma (α p.1 + β p.2))⁻¹) *
      grskSpectralFullOutputWeight α β (expArray x)
  have he : (fun y : (Fin (n+1) × Fin (n+1)) → ℝ ↦
      ∏ p, logInverseGammaDensity (α p.1 + β p.2) 1 (y p)) = f ∘ g := by
    funext y
    change _ = ENNReal.ofReal (∏ p : Fin (n+1) × Fin (n+1), (Real.Gamma (α p.1 + β p.2))⁻¹) *
      grskSpectralFullOutputWeight α β (expArray (logArray (geometricRSKRectangle (n+1) (n+1) (expArray y))))
    rw [expArray_logArray]
    simpa only [logArray,expArray,Real.log_exp] using spectral_input_density_eq α β h (expArray y)
  rw [he]
  exact map_withDensity_of_comp (measurePreserving_log_geometricRSKRectangle (n+1) (n+1))
    f (measurable_const.mul (measurable_grskSpectralFullOutputWeight_expArray α β))

/-- The real-parameter square Bump–Stade normalization, expressed as an
integral over the shared diagonal and the two triangular output patterns
before marginalizing the strict triangles. -/
theorem lintegral_grskSpectralFullOutputWeight {n : ℕ} (α β : Fin (n+1) → ℝ)
    (h : ∀ i j, 0 < α i + β j) :
    (∫⁻ x : (Fin (n+1) × Fin (n+1)) → ℝ, grskSpectralFullOutputWeight α β (expArray x)) =
      ENNReal.ofReal (∏ p : Fin (n+1) × Fin (n+1), Real.Gamma (α p.1 + β p.2)) := by
  let X := (Fin (n+1) × Fin (n+1)) → ℝ
  let c : ℝ := ∏ p : Fin (n+1) × Fin (n+1), Real.Gamma (α p.1 + β p.2)
  let f (x : X) := grskSpectralFullOutputWeight α β (expArray x)
  have hc : 0 < c := Finset.prod_pos fun p _ ↦ Real.Gamma_pos_of_pos (h p.1 p.2)
  have hf : Measurable f := measurable_grskSpectralFullOutputWeight_expArray α β
  let _ (p : Fin (n+1) × Fin (n+1)) := isProbabilityMeasure_inverseGammaMeasure (h p.1 p.2)
  let μ := Measure.pi (fun p : Fin (n+1) × Fin (n+1) ↦ inverseGammaMeasure (α p.1 + β p.2))
  let g (x : X) (p : Fin (n+1) × Fin (n+1)) := Real.log (1*x p)
  let G := grskLogged (geometricRSKRectangle (n+1) (n+1))
  have mg : Measurable g := Measurable.of_eval fun p ↦ ((measurable_pi_apply p).const_mul 1).log
  have mG := (measurePreserving_log_geometricRSKRectangle (n+1) (n+1)).measurable
  let _ : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((μ.map g).map G) := (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).mpr inferInstance
  have hU : ((μ.map g).map G) Set.univ = 1 := measure_univ
  change (((Measure.pi _).map _).map _) Set.univ = 1 at hU
  rw [map_geometricRSK_spectral_logGamma_density α β h,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,lintegral_const_mul _ hf,Finset.prod_inv_distrib] at hU
  change ENNReal.ofReal c⁻¹ * (∫⁻ x, f x) = 1 at hU
  rw [ENNReal.ofReal_inv_of_pos hc] at hU
  calc
    _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * ∫⁻ x, f x := by
      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,one_mul]
    _ = _ := by rw [mul_assoc,hU,mul_one]

theorem sum_symmetric_lower {n : ℕ} (f : Fin n × Fin n → ℝ)
    (hf : ∀ p, f p.swap = f p) :
    (∑ p : GRSKLowerIndex n, if p.val.1 = p.val.2 then f p.val else 2 * f p.val) =
      ∑ p, f p := by
  classical
  have hl := Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin n × Fin n ↦ p.2 ≤ p.1) f
  rw [← hl]
  have hu :
      (∑ p : {p : Fin n × Fin n // ¬ p.2 ≤ p.1}, f p.val) =
        ∑ p : GRSKLowerIndex n, if p.val.1 ≠ p.val.2 then f p.val else 0 := by
    let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 ≤ p.1)
    let U := Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.2 ≤ p.1)
    rw [← Finset.sum_subtype U (by intro p; simp [U]) f,
      ← Finset.sum_subtype S (by intro p; simp [S]) (fun p ↦ if p.1 ≠ p.2 then f p else 0)]
    simp only [S, U, Finset.sum_filter]
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro p
    change (if ¬ p.2 ≤ p.1 then f p else 0) =
      (if p.1 ≤ p.2 then if p.2 ≠ p.1 then f p.swap else 0 else 0)
    rw [hf]
    rcases lt_trichotomy p.1 p.2 with hp | hp | hp
    · simp [hp.le, hp.not_ge, hp.ne.symm]
    · simp [hp]
    · simp [hp.le, hp.not_ge]
  rw [hu, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.val.1 = p.val.2 <;> simp [hp, two_mul]

theorem sum_lower_diagonal {n : ℕ} (f : Fin n × Fin n → ℝ) :
    (∑ p : GRSKLowerIndex n, if p.val.1 = p.val.2 then f p.val else 0) = ∑ i, f (i,i) := by
  classical
  let e : Fin n ↪ GRSKLowerIndex n :=
    ⟨fun i ↦ ⟨(i,i), le_rfl⟩, fun _ _ h ↦ congrArg (fun p : GRSKLowerIndex n ↦ p.val.1) h⟩
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun p : GRSKLowerIndex n ↦ p.val.1 = p.val.2) =
      Finset.univ.map e := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hp ↦ ⟨p.val.1, ?_⟩, ?_⟩
    · apply Subtype.ext
      exact Prod.ext rfl hp
    · rintro ⟨i, rfl⟩
      rfl
  rw [he, Finset.sum_map]
  rfl

/-- The independent shape parameter at each coordinate of the symmetric input. -/
@[expose] def grskSymmetricShape {n : ℕ} (θ α : ℝ) (p : GRSKLowerIndex n) : ℝ :=
  if p.val.1 = p.val.2 then θ + α else 2 * θ

/-- The independent scale at each coordinate of the symmetric input. -/
@[expose] noncomputable def grskSymmetricScale {n : ℕ} (p : GRSKLowerIndex n) : ℝ :=
  if p.val.1 = p.val.2 then 1 / 2 else 1

theorem grskSymmetricShape_pos {n : ℕ} {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α)
    (p : GRSKLowerIndex n) : 0 < grskSymmetricShape θ α p := by
  unfold grskSymmetricShape
  split_ifs
  · exact hα
  · exact mul_pos two_pos hθ

theorem grskSymmetricScale_pos {n : ℕ} (p : GRSKLowerIndex n) :
    0 < grskSymmetricScale p := by
  unfold grskSymmetricScale
  split_ifs <;> norm_num

private theorem sum_grskSymmetricShape_mul {n : ℕ} (θ α : ℝ) (f : Fin n × Fin n → ℝ)
    (hf : ∀ p, f p.swap = f p) :
    (∑ p : GRSKLowerIndex n, grskSymmetricShape θ α p * f p.val) =
      θ * (∑ p, f p) + α * ∑ i, f (i,i) := by
  calc
    _ = ∑ p : GRSKLowerIndex n,
        (θ * (if p.val.1 = p.val.2 then f p.val else 2 * f p.val) +
          α * (if p.val.1 = p.val.2 then f p.val else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      unfold grskSymmetricShape
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_symmetric_lower f hf,
        sum_lower_diagonal f]

theorem sum_grskSymmetricScale_mul {n : ℕ} (f : Fin n × Fin n → ℝ)
    (hf : ∀ p, f p.swap = f p) :
    (∑ p : GRSKLowerIndex n, grskSymmetricScale p * f p.val) = (∑ p, f p) / 2 := by
  have he (p : GRSKLowerIndex n) : grskSymmetricScale p * f p.val =
      (1 / 2) * (if p.val.1 = p.val.2 then f p.val else 2 * f p.val) := by
    unfold grskSymmetricScale
    split_ifs <;> ring
  simp_rw [he, ← Finset.mul_sum, sum_symmetric_lower f hf]
  ring

/-- The symmetric square pushforward density shares the full-space one-pattern
factor. Its other factors depend only on the output diagonal. -/
@[expose] noncomputable def grskSymmetricOutputDensity {n : ℕ} (θ α : ℝ)
    (T : GRSKRectangle (n+1) (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ p : GRSKLowerIndex (n+1),
      grskSymmetricScale p ^ grskSymmetricShape θ α p / Real.Gamma (grskSymmetricShape θ α p)) *
    Real.exp (-1 / (2 * (T (0,0)).val) + grskPatternLogDensity θ T -
      α * (grskAlternatingLog T (Fin.last n) - 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)))

private theorem symmetric_input_density_eq {n : ℕ} (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < θ + α)
    (w : {w : GRSKRectangle (n+1) (n+1) // grskTranspose w = w}) :
    (∏ p, logInverseGammaDensity (grskSymmetricShape θ α p) (grskSymmetricScale p)
        (logArray (grskRestrictLower w.val) p)) =
      grskSymmetricOutputDensity θ α (geometricRSKSymmetric (n+1) w).val := by
  let T := (geometricRSKSymmetric (n+1) w).val
  let L (p : Fin (n+1) × Fin (n+1)) := Real.log (w.val p).val
  let V (p : Fin (n+1) × Fin (n+1)) := (w.val p).val⁻¹
  have hco (p : Fin (n+1) × Fin (n+1)) : w.val p.swap = w.val p := congrFun w.property p
  have hL (p : Fin (n+1) × Fin (n+1)) : L p.swap = L p := congrArg (fun a : PositiveWeight ↦ Real.log a.val) (hco p)
  have hV (p : Fin (n+1) × Fin (n+1)) : V p.swap = V p := congrArg (fun a : PositiveWeight ↦ a.val⁻¹) (hco p)
  have hlog (p : GRSKLowerIndex (n+1)) : logArray (grskRestrictLower w.val) p = L p.val := rfl
  have hinv (p : GRSKLowerIndex (n+1)) : Real.exp (-L p.val) = V p.val := by
    simp only [L, V, Real.exp_neg, Real.exp_log (w.val p.val).property]
  rw [logInverseGammaDensity_prod _ _ _ (grskSymmetricShape_pos hθ hα) grskSymmetricScale_pos]
  unfold grskSymmetricOutputDensity
  congr 2
  congr 1
  simp_rw [hlog, hinv, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    sum_grskSymmetricShape_mul θ α L hL, sum_grskSymmetricScale_mul V hV]
  have hType : grskColumnLogType T = ∑ p, L p :=
    grskColumnLogType_geometricRSKRectangle w.val
  have hDiag := geometricRSKSymmetric_alternating_log w
  change grskAlternatingLog T (Fin.last n) = (∑ i, L (i,i)) + _ at hDiag
  have hE := grskReciprocalEnergy_split T
  rw [(geometricRSKSymmetric (n+1) w).property] at hE
  have hInput : grskReciprocalEnergy T = ∑ p, V p := by
    change grskReciprocalEnergy (geometricRSKRectangle (n+1) (n+1) w.val) = _
    rw [grskReciprocalEnergy_geometricRSKRectangle]
    simp only [V, one_div]
  change -(θ * (∑ p, L p) + α * ∑ i, L (i,i)) - (∑ p, V p) / 2 =
    -1 / (2 * (T (0,0)).val) + grskPatternLogDensity θ T -
      α * (grskAlternatingLog T (Fin.last n) - 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)
  unfold grskPatternLogDensity
  rw [hDiag, hType, ← hInput, hE]
  ring

/-- The symmetric gRSK map in the independent log coordinates. -/
@[expose] noncomputable def grskSymmetricLogged (n : ℕ) (x : GRSKLowerIndex n → ℝ) :
    GRSKLowerIndex n → ℝ :=
  logArray (grskRestrictLower ((geometricRSKSymmetric n
    ⟨grskReflectLower (expArray x), grskTranspose_reflectLower (expArray x)⟩).val))

theorem measurable_grskAlternatingLog_expArray (n : ℕ) (i : Fin n) :
    Measurable (fun x : (Fin n × Fin n) → ℝ ↦ grskAlternatingLog (expArray x) i) := by
  unfold grskAlternatingLog
  apply Finset.measurable_sum
  intro r _
  simp only [expArray, Real.log_exp]
  fun_prop

theorem measurable_grskSymmetricOutputDensity_expArray (n : ℕ) (θ α : ℝ) :
    Measurable (fun x : GRSKLowerIndex (n+1) → ℝ ↦
      grskSymmetricOutputDensity θ α (grskReflectLower (expArray x))) := by
  let F (x : (Fin (n+1) × Fin (n+1)) → ℝ) := grskSymmetricOutputDensity θ α (expArray x)
  have hF : Measurable F := by
    unfold F grskSymmetricOutputDensity
    have hPattern := measurable_grskPatternLogDensity_expArray n θ
    have hDiag := measurable_grskAlternatingLog_expArray (n+1) (Fin.last n)
    have hNW : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦
        -1 / (2 * (expArray x (0,0)).val)) :=
      (measurable_const (a := (-1 : ℝ))).div
        ((measurable_const (a := (2 : ℝ))).mul (Real.measurable_exp.comp (measurable_pi_apply (0,0))))
    have hα := (measurable_const (a := α)).mul
      (hDiag.sub (measurable_const (a := 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)))
    have hc : Measurable (fun _ : (Fin (n+1) × Fin (n+1)) → ℝ ↦ ∏ p : GRSKLowerIndex (n+1),
        grskSymmetricScale p ^ grskSymmetricShape θ α p / Real.Gamma (grskSymmetricShape θ α p)) :=
      measurable_const
    exact (hc.mul ((hNW.add hPattern).sub hα).exp).ennreal_ofReal
  let g (x : GRSKLowerIndex (n+1) → ℝ) (p : Fin (n+1) × Fin (n+1)) := x (grskLowerRepresentative p)
  have hg : Measurable g := Measurable.of_eval fun p ↦ measurable_pi_apply (grskLowerRepresentative p)
  change Measurable (F ∘ g)
  exact hF.comp hg

/-- The law of the symmetric log-gamma output in its independent coordinates,
including the half-scale on the input diagonal. -/
theorem map_geometricRSK_symmetric_logGamma_density {n : ℕ}
    (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < θ + α) :
    ((Measure.pi (fun p : GRSKLowerIndex (n+1) ↦ inverseGammaMeasure (grskSymmetricShape θ α p))).map
        (fun x p ↦ Real.log (grskSymmetricScale p * x p))).map (grskSymmetricLogged (n+1)) =
      volume.withDensity (fun x ↦ grskSymmetricOutputDensity θ α (grskReflectLower (expArray x))) := by
  rw [map_log_scale_inverseGammaPi _ _ (grskSymmetricShape_pos hθ hα) grskSymmetricScale_pos]
  let g := grskSymmetricLogged (n+1)
  let f := fun x : GRSKLowerIndex (n+1) → ℝ ↦ grskSymmetricOutputDensity θ α (grskReflectLower (expArray x))
  have he : (fun y : GRSKLowerIndex (n+1) → ℝ ↦
      ∏ p, logInverseGammaDensity (grskSymmetricShape θ α p) (grskSymmetricScale p) (y p)) = f ∘ g := by
    funext y
    let w : {w : GRSKRectangle (n+1) (n+1) // grskTranspose w = w} :=
      ⟨grskReflectLower (expArray y), grskTranspose_reflectLower _⟩
    let T := geometricRSKSymmetric (n+1) w
    change _ = grskSymmetricOutputDensity θ α (grskReflectLower
      (expArray (logArray (grskRestrictLower T.val))))
    rw [expArray_logArray, grskReflectLower_restrict_of_symmetric T.property]
    have h := symmetric_input_density_eq θ α hθ hα w
    change (∏ p, logInverseGammaDensity (grskSymmetricShape θ α p) (grskSymmetricScale p)
      (logArray (grskRestrictLower (grskReflectLower (expArray y))) p)) = _ at h
    rw [grskRestrictLower_reflect] at h
    simpa only [logArray, expArray, Real.log_exp] using h
  rw [he]
  exact map_withDensity_of_comp (measurePreserving_log_geometricRSKSymmetric (n+1))
    f (measurable_grskSymmetricOutputDensity_expArray n θ α)

end HalfSpaceKPZ.Polymer
