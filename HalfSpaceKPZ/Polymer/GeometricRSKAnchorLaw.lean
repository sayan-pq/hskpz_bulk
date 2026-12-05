module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorCoordinates
public import HalfSpaceKPZ.Polymer.AnchorConditionalDensity
public import HalfSpaceKPZ.Polymer.PolymerAnchorExterior

/-! # The shared triangular conditional law of geometric RSK anchors -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace HalfSpaceKPZ.Polymer

theorem grskLowerEnergy_congr {n : ℕ} {T U : GRSKRectangle n n}
    (h : ∀ p : Fin n × Fin n, p.2 ≤ p.1 → T p = U p) :
    grskLowerEnergy T = grskLowerEnergy U := by
  unfold grskLowerEnergy
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.2 ≤ p.1
  · rw [h p hp]
    congr 1
    unfold grskLowerIncoming
    by_cases hn : p.2 < p.1 <;> by_cases hw : p.2.val = 0
    · have hN : p.2 ≤ previousIndex p.1 := show p.2.val ≤ p.1.val - 1 by omega
      rw [ite_eq_left hn, h (previousIndex p.1,p.2) hN]
      simp [hw, hn]
    · have hN : p.2 ≤ previousIndex p.1 := show p.2.val ≤ p.1.val - 1 by omega
      have hW : previousIndex p.2 ≤ p.1 :=
        show p.2.val - 1 ≤ p.1.val by omega
      rw [ite_eq_left hn, ite_eq_left ⟨hp,hw⟩, h (previousIndex p.1,p.2) hN, h (p.1,previousIndex p.2) hW]
      rw [ite_eq_left hn, ite_eq_left ⟨hp,hw⟩]
    · simp [hn, hw]
    · have hW : previousIndex p.2 ≤ p.1 :=
        show p.2.val - 1 ≤ p.1.val by omega
      rw [ite_eq_right hn, ite_eq_left ⟨hp,hw⟩, h (p.1,previousIndex p.2) hW]
      rw [ite_eq_right hn, ite_eq_left ⟨hp,hw⟩]
  · have hn : ¬ p.2 < p.1 := fun hlt ↦ hp hlt.le
    simp [grskLowerIncoming, hp, hn]

theorem grskColumnType_congr {n : ℕ} {T U : GRSKRectangle (n+1) (n+1)}
    (h : ∀ p : Fin (n+1) × Fin (n+1), p.2 ≤ p.1 → T p = U p) :
    ∀ j, grskColumnType T j = grskColumnType U j := by
  have hd (j : Fin (n+1)) (k : ℕ) :
      grskDiagonalProduct T (Fin.last n) j k = grskDiagonalProduct U (Fin.last n) j k := by
    unfold grskDiagonalProduct
    apply Finset.prod_congr rfl
    intro r _
    apply congrArg Subtype.val
    apply h
    change j.val - r ≤ n - r
    have hj := j.isLt
    omega
  intro j
  simp only [grskColumnType, hd]

theorem grskPatternLogDensity_congr {n : ℕ} (θ : ℝ) {T U : GRSKRectangle (n+1) (n+1)}
    (h : ∀ p : Fin (n+1) × Fin (n+1), p.2 ≤ p.1 → T p = U p) :
    grskPatternLogDensity θ T = grskPatternLogDensity θ U := by
  simp only [grskPatternLogDensity,grskLowerEnergy_congr h,grskColumnLogType,grskColumnType_congr h]

private theorem grskSpectralPatternLogDensity_congr {n : ℕ} (β : Fin (n+1) → ℝ)
    {T U : GRSKRectangle (n+1) (n+1)}
    (h : ∀ p : Fin (n+1) × Fin (n+1), p.2 ≤ p.1 → T p = U p) :
    grskSpectralPatternLogDensity β T = grskSpectralPatternLogDensity β U := by
  simp only [grskSpectralPatternLogDensity,grskLowerEnergy_congr h,grskColumnType_congr h]

theorem grskAlternatingLog_congr {n : ℕ} {T U : GRSKRectangle n n}
    (h : ∀ i, T (i,i) = U (i,i)) (i : Fin n) :
    grskAlternatingLog T i = grskAlternatingLog U i := by
  unfold grskAlternatingLog
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (fun z : PositiveWeight ↦ (-1 : ℝ) ^ r * Real.log z.val) (h _)

/-- Extend the diagonal and strict lower data to a full symmetric square. -/
@[expose] noncomputable def grskExpandAnchorPattern {n : ℕ} (z : GRSKAnchorPattern n) : GRSKRectangle n n :=
  grskReflectLower (expArray ((grskSymmetricAnchorCoordinates n).symm z))

theorem grskExpandAnchorPattern_diag {n : ℕ} (z : GRSKAnchorPattern n) (i : Fin n) :
    (grskExpandAnchorPattern z (i,i)).val = Real.exp (z.1 i) := by
  let x := (grskSymmetricAnchorCoordinates n).symm z
  have h := grskSymmetricAnchorCoordinates_diagonal x i
  rw [MeasurableEquiv.apply_symm_apply] at h
  change Real.exp (x (grskLowerRepresentative (i,i))) = _
  rw [grskLowerRepresentative, dite_eq_left le_rfl, ← h]

theorem grskExpandAnchorPattern_strict {n : ℕ} (z : GRSKAnchorPattern n) (p : GRSKStrictLowerIndex n) :
    (grskExpandAnchorPattern z p.val).val = Real.exp (z.2 p) := by
  let x := (grskSymmetricAnchorCoordinates n).symm z
  have h := grskSymmetricAnchorCoordinates_lower x p
  rw [MeasurableEquiv.apply_symm_apply] at h
  change Real.exp (x (grskLowerRepresentative p.val)) = _
  rw [grskLowerRepresentative, dite_eq_left p.property.le, ← h]

theorem grskExpandAnchorPattern_full_lower {n : ℕ} (x : (Fin n × Fin n) → ℝ)
    (p : Fin n × Fin n) (hp : p.2 ≤ p.1) :
    grskExpandAnchorPattern (grskFullAnchorCoordinates n x).1 p = expArray x p := by
  apply Subtype.ext
  rcases lt_or_eq_of_le hp with h | h
  · rw [grskExpandAnchorPattern_strict _ ⟨p,h⟩, grskFullAnchorCoordinates_lower]
    rfl
  · obtain ⟨i,j⟩ := p
    change j = i at h
    subst j
    rw [grskExpandAnchorPattern_diag, grskFullAnchorCoordinates_diagonal]
    rfl

theorem grskExpandAnchorPattern_full_upper {n : ℕ} (x : (Fin n × Fin n) → ℝ)
    (p : Fin n × Fin n) (hp : p.2 ≤ p.1) :
    grskExpandAnchorPattern ((grskFullAnchorCoordinates n x).1.1, (grskFullAnchorCoordinates n x).2) p =
      grskTranspose (expArray x) p := by
  apply Subtype.ext
  rcases lt_or_eq_of_le hp with h | h
  · rw [grskExpandAnchorPattern_strict _ ⟨p,h⟩]
    change Real.exp ((grskFullAnchorCoordinates n x).2 ⟨p,h⟩) = _
    rw [grskFullAnchorCoordinates_upper]
    rfl
  · obtain ⟨i,j⟩ := p
    change j = i at h
    subst j
    rw [grskExpandAnchorPattern_diag]
    change Real.exp ((grskFullAnchorCoordinates n x).1.1 i) = _
    rw [grskFullAnchorCoordinates_diagonal]
    rfl

theorem grskExpandAnchorPattern_of_symmetric {n : ℕ} (x : GRSKLowerIndex n → ℝ) :
    grskExpandAnchorPattern (grskSymmetricAnchorCoordinates n x) = grskReflectLower (expArray x) := by
  unfold grskExpandAnchorPattern
  rw [MeasurableEquiv.symm_apply_apply]

/-- The common unnormalized density of the strict triangular pattern at a
given output diagonal. -/
@[expose] noncomputable def grskAnchorPatternFactor {n : ℕ} (θ : ℝ) (z : GRSKAnchorPattern (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (grskPatternLogDensity θ (grskExpandAnchorPattern z)))

theorem measurable_grskAnchorPatternFactor (n : ℕ) (θ : ℝ) :
    Measurable (grskAnchorPatternFactor (n := n) θ) := by
  let h (z : GRSKAnchorPattern (n+1)) (p : Fin (n+1) × Fin (n+1)) :=
    (grskSymmetricAnchorCoordinates (n+1)).symm z (grskLowerRepresentative p)
  have hh : Measurable h := Measurable.of_eval fun p ↦
    (measurable_pi_apply _).comp (grskSymmetricAnchorCoordinates (n+1)).symm.measurable
  exact (((measurable_grskPatternLogDensity_expArray n θ).comp hh).exp).ennreal_ofReal

theorem grskAnchorPatternFactor_pos {n : ℕ} (θ : ℝ) (z : GRSKAnchorPattern (n+1)) :
    0 < grskAnchorPatternFactor θ z :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

@[expose] noncomputable def grskSpectralAnchorPatternFactor {n : ℕ} (β : Fin (n+1) → ℝ)
    (z : GRSKAnchorPattern (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (grskSpectralPatternLogDensity β (grskExpandAnchorPattern z)))

theorem measurable_grskSpectralAnchorPatternFactor {n : ℕ} (β : Fin (n+1) → ℝ) :
    Measurable (grskSpectralAnchorPatternFactor β) := by
  let h (z : GRSKAnchorPattern (n+1)) (p : Fin (n+1) × Fin (n+1)) :=
    (grskSymmetricAnchorCoordinates (n+1)).symm z (grskLowerRepresentative p)
  have hh : Measurable h := Measurable.of_eval fun p ↦
    (measurable_pi_apply _).comp (grskSymmetricAnchorCoordinates (n+1)).symm.measurable
  exact (((measurable_grskSpectralPatternLogDensity_expArray β).comp hh).exp).ennreal_ofReal

/-- The real Whittaker integral of a triangular pattern with fixed bottom
log diagonal, in gRSK's order of diagonal coordinates. -/
@[expose] noncomputable def grskWhittakerIntegral {n : ℕ} (β : Fin (n+1) → ℝ)
    (d : GRSKAnchorDiag (n+1)) : ℝ≥0∞ :=
  ∫⁻ q : GRSKAnchorOff (n+1), grskSpectralAnchorPatternFactor β (d,q)

theorem measurable_grskWhittakerIntegral {n : ℕ} (β : Fin (n+1) → ℝ) :
    Measurable (grskWhittakerIntegral β) :=
  measurable_anchorFiberMass volume (measurable_grskSpectralAnchorPatternFactor β)

/-- Bump–Stade for real parameter vectors whose pairwise sums are positive.
Both Whittaker factors use the exact gRSK triangular integral. -/
theorem lintegral_grskWhittaker_mul_grskWhittaker {n : ℕ} (α β : Fin (n+1) → ℝ)
    (h : ∀ i j, 0 < α i + β j) :
    (∫⁻ d : GRSKAnchorDiag (n+1), ENNReal.ofReal (Real.exp (-1 / Real.exp (d 0))) *
      grskWhittakerIntegral β d * grskWhittakerIntegral α d) =
      ENNReal.ofReal (∏ p : Fin (n+1) × Fin (n+1), Real.Gamma (α p.1 + β p.2)) := by
  let X := GRSKAnchorDiag (n+1)
  let Y := GRSKAnchorOff (n+1)
  let A (d : X) := ENNReal.ofReal (Real.exp (-1 / Real.exp (d 0)))
  let φ := grskSpectralAnchorPatternFactor β
  let ψ := grskSpectralAnchorPatternFactor α
  let G (z : (X × Y) × Y) := A z.1.1 * φ z.1 * ψ (z.1.1,z.2)
  let e := grskFullAnchorCoordinates (n+1)
  have mA : Measurable A := by unfold A; fun_prop
  have mφ : Measurable φ := measurable_grskSpectralAnchorPatternFactor β
  have mψ : Measurable ψ := measurable_grskSpectralAnchorPatternFactor α
  have mG : Measurable G := ((mA.comp measurable_fst.fst).mul (mφ.comp measurable_fst)).mul
    (mψ.comp (measurable_fst.fst.prodMk measurable_snd))
  have hG (x : (Fin (n+1) × Fin (n+1)) → ℝ) : G (e x) = grskSpectralFullOutputWeight α β (expArray x) := by
    have hL := grskSpectralPatternLogDensity_congr β (grskExpandAnchorPattern_full_lower x)
    have hU := grskSpectralPatternLogDensity_congr α (grskExpandAnchorPattern_full_upper x)
    have hd : (e x).1.1 0 = x (0,0) := grskFullAnchorCoordinates_diagonal x 0
    unfold G A φ ψ grskSpectralAnchorPatternFactor grskSpectralFullOutputWeight
    rw [hd,hL,hU,Real.exp_add,Real.exp_add,← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    rfl
  have hI : (∫⁻ z, G z ∂((volume.prod volume).prod volume)) =
      ENNReal.ofReal (∏ p : Fin (n+1) × Fin (n+1), Real.Gamma (α p.1 + β p.2)) := by
    rw [← (measurePreserving_grskFullAnchorCoordinates (n+1)).map_eq,
      lintegral_map mG e.measurable]
    simp_rw [hG]
    exact lintegral_grskSpectralFullOutputWeight α β h
  rw [lintegral_prod G mG.aemeasurable] at hI
  have hFiber (z : X × Y) : (∫⁻ p : Y, G (z,p)) = A z.1 * φ z * grskWhittakerIntegral α z.1 := by
    unfold G grskWhittakerIntegral
    exact lintegral_const_mul (A z.1 * φ z) (show Measurable (fun p : Y ↦ ψ (z.1,p)) from
      mψ.comp measurable_prodMk_left)
  simp_rw [hFiber] at hI
  have mFiber : Measurable (fun z : X × Y ↦ A z.1 * φ z * grskWhittakerIntegral α z.1) :=
    ((mA.comp measurable_fst).mul mφ).mul ((measurable_grskWhittakerIntegral α).comp measurable_fst)
  rw [lintegral_prod _ mFiber.aemeasurable] at hI
  have hFiber' (d : X) : (∫⁻ q : Y, A d * φ (d,q) * grskWhittakerIntegral α d) =
      A d * grskWhittakerIntegral β d * grskWhittakerIntegral α d := by
    have hm : Measurable (fun q : Y ↦ φ (d,q)) := mφ.comp measurable_prodMk_left
    calc
      _ = (∫⁻ q : Y, A d * φ (d,q)) * grskWhittakerIntegral α d :=
        lintegral_mul_const _ (measurable_const.mul hm)
      _ = _ := by rw [lintegral_const_mul _ hm]; rfl
  simpa only [Prod.fst,hFiber'] using hI

/-- The diagonal factor of the full-space density in split coordinates. -/
@[expose] noncomputable def grskFullAnchorFactor {n : ℕ} (θ : ℝ) (d : GRSKAnchorDiag (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ _ : Fin (n+1) × Fin (n+1), (Real.Gamma (2 * θ))⁻¹) *
    Real.exp (-1 / Real.exp (d 0)))

@[expose] noncomputable def grskAnchorDiagArray {n : ℕ} (d : GRSKAnchorDiag n) :
    GRSKRectangle n n := expArray (fun p ↦ d p.1)

/-- The diagonal factor of the symmetric density in split coordinates. -/
noncomputable def grskSymmetricAnchorFactor {n : ℕ} (θ α : ℝ)
    (d : GRSKAnchorDiag (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ p : GRSKLowerIndex (n+1),
      grskSymmetricScale p ^ grskSymmetricShape θ α p / Real.Gamma (grskSymmetricShape θ α p)) *
    Real.exp (-1 / (2 * Real.exp (d 0)) -
      α * (grskAlternatingLog (grskAnchorDiagArray d) (Fin.last n) -
        2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)))

private theorem measurable_grskFullAnchorFactor (n : ℕ) (θ : ℝ) :
    Measurable (grskFullAnchorFactor (n := n) θ) := by
  unfold grskFullAnchorFactor
  fun_prop

private theorem measurable_grskSymmetricAnchorFactor (n : ℕ) (θ α : ℝ) :
    Measurable (grskSymmetricAnchorFactor (n := n) θ α) := by
  let e (d : GRSKAnchorDiag (n+1)) (p : Fin (n+1) × Fin (n+1)) := d p.1
  have he : Measurable e := Measurable.of_eval fun p ↦ measurable_pi_apply p.1
  have hD : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ grskAlternatingLog
      (grskAnchorDiagArray d) (Fin.last n)) :=
    (measurable_grskAlternatingLog_expArray (n+1) (Fin.last n)).comp he
  unfold grskSymmetricAnchorFactor
  have hZ : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ -1 / (2 * Real.exp (d 0))) :=
    (measurable_const (a := (-1 : ℝ))).div
      ((measurable_const (a := (2 : ℝ))).mul (Real.measurable_exp.comp (measurable_pi_apply 0)))
  have hc : Measurable (fun _ : GRSKAnchorDiag (n+1) ↦ ∏ p : GRSKLowerIndex (n+1),
    grskSymmetricScale p ^ grskSymmetricShape θ α p / Real.Gamma (grskSymmetricShape θ α p)) := measurable_const
  have hα := (measurable_const (a := α)).mul
    (hD.sub (measurable_const (a := 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)))
  exact (hc.mul (hZ.sub hα).exp).ennreal_ofReal

private theorem grskSymmetricAnchorFactor_pos {n : ℕ} {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α)
    (d : GRSKAnchorDiag (n+1)) :
    0 < grskSymmetricAnchorFactor θ α d := by
  unfold grskSymmetricAnchorFactor
  exact ENNReal.ofReal_pos.mpr (mul_pos (Finset.prod_pos fun p _ ↦ div_pos
    (Real.rpow_pos_of_pos (grskSymmetricScale_pos p) _)
    (Real.Gamma_pos_of_pos (grskSymmetricShape_pos hθ hα p))) (Real.exp_pos _))

private theorem grskFullOutputDensity_coordinates {n : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (x : (Fin (n+1) × Fin (n+1)) → ℝ) :
    let z := grskFullAnchorCoordinates (n+1) x
    grskFullOutputDensity θ (expArray x) =
      grskFullAnchorFactor θ z.1.1 * grskAnchorPatternFactor θ z.1 *
        grskAnchorPatternFactor θ (z.1.1,z.2) := by
  let z := grskFullAnchorCoordinates (n+1) x
  have hL := grskPatternLogDensity_congr θ (grskExpandAnchorPattern_full_lower x)
  have hU := grskPatternLogDensity_congr θ (grskExpandAnchorPattern_full_upper x)
  have hd : z.1.1 0 = x (0,0) := grskFullAnchorCoordinates_diagonal x 0
  have hc : 0 ≤ ∏ _ : Fin (n+1) × Fin (n+1), (Real.Gamma (2 * θ))⁻¹ :=
    Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.Gamma_pos_of_pos (mul_pos two_pos hθ)).le
  change grskFullOutputDensity θ (expArray x) =
    grskFullAnchorFactor θ z.1.1 * grskAnchorPatternFactor θ z.1 * grskAnchorPatternFactor θ (z.1.1,z.2)
  unfold grskFullOutputDensity grskFullAnchorFactor grskAnchorPatternFactor
  change _ = ENNReal.ofReal (_ * Real.exp (-1 / Real.exp (z.1.1 0))) *
    ENNReal.ofReal (Real.exp (grskPatternLogDensity θ (grskExpandAnchorPattern z.1))) *
    ENNReal.ofReal (Real.exp (grskPatternLogDensity θ (grskExpandAnchorPattern (z.1.1,z.2))))
  rw [hd, hL, hU, Real.exp_add, Real.exp_add,
    ← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (Real.exp_pos _).le)]
  congr 1
  simp only [expArray]
  ring

private theorem grskSymmetricOutputDensity_coordinates {n : ℕ} (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < θ + α)
    (x : GRSKLowerIndex (n+1) → ℝ) :
    let z := grskSymmetricAnchorCoordinates (n+1) x
    grskSymmetricOutputDensity θ α (grskReflectLower (expArray x)) =
      grskSymmetricAnchorFactor θ α z.1 * grskAnchorPatternFactor θ z := by
  let z := grskSymmetricAnchorCoordinates (n+1) x
  let T := grskExpandAnchorPattern z
  have hT : T = grskReflectLower (expArray x) := grskExpandAnchorPattern_of_symmetric x
  have hDiag (i : Fin (n+1)) : T (i,i) = grskAnchorDiagArray z.1 (i,i) := by
    apply Subtype.ext
    exact grskExpandAnchorPattern_diag z i
  have hA := grskAlternatingLog_congr hDiag (Fin.last n)
  have h₀ : (T (0,0)).val = Real.exp (z.1 0) := grskExpandAnchorPattern_diag z 0
  have hc : 0 ≤ ∏ p : GRSKLowerIndex (n+1),
      grskSymmetricScale p ^ grskSymmetricShape θ α p / Real.Gamma (grskSymmetricShape θ α p) :=
    Finset.prod_nonneg fun p _ ↦ (div_pos
      (Real.rpow_pos_of_pos (grskSymmetricScale_pos p) _)
      (Real.Gamma_pos_of_pos (grskSymmetricShape_pos hθ hα p))).le
  change grskSymmetricOutputDensity θ α (grskReflectLower (expArray x)) =
    grskSymmetricAnchorFactor θ α z.1 * grskAnchorPatternFactor θ z
  rw [← hT]
  unfold grskSymmetricOutputDensity grskSymmetricAnchorFactor grskAnchorPatternFactor
  change ENNReal.ofReal (_ * Real.exp (-1 / (2 * (T (0,0)).val) + grskPatternLogDensity θ T -
      α * (grskAlternatingLog T (Fin.last n) - 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2))) = _
  rw [h₀, hA, ← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le)]
  congr 1
  let C := ∏ p : GRSKLowerIndex (n+1),
    grskSymmetricScale p ^ grskSymmetricShape θ α p / Real.Gamma (grskSymmetricShape θ α p)
  let a := -1 / (2 * Real.exp (z.1 0))
  let b := grskPatternLogDensity θ T
  let c := α * (grskAlternatingLog (grskAnchorDiagArray z.1) (Fin.last n) -
    2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)
  change C * Real.exp (a + b - c) = C * Real.exp (a - c) * Real.exp b
  rw [mul_assoc C, ← Real.exp_add]
  congr 2
  ring

/-- The full log-gamma anchor in its diagonal and two strict triangular patterns. -/
@[expose] noncomputable def grskFullAnchorLaw (n : ℕ) (θ : ℝ) :
    Measure (GRSKAnchorPattern (n+1) × GRSKAnchorOff (n+1)) :=
  ((logGammaArrayLaw (fun _ : Fin (n+1) × Fin (n+1) ↦ 2 * θ) (fun _ ↦ 1)).map
    (grskLogged (geometricRSKRectangle (n+1) (n+1)))).map (grskFullAnchorCoordinates (n+1))

/-- The symmetric log-gamma anchor in its diagonal and strict lower pattern. -/
@[expose] noncomputable def grskSymmetricAnchorLaw (n : ℕ) (θ α : ℝ) :
    Measure (GRSKAnchorPattern (n+1)) :=
  ((logGammaArrayLaw (fun p : GRSKLowerIndex (n+1) ↦ grskSymmetricShape θ α p) grskSymmetricScale).map
    (grskSymmetricLogged (n+1))).map (grskSymmetricAnchorCoordinates (n+1))

theorem logGammaArrayLaw_isProbability {I : Type*} [Fintype I] (a c : I → ℝ)
    (h : ∀ i, 0 < a i) : IsProbabilityMeasure (logGammaArrayLaw a c) := by
  let hs (i : I) := isProbabilityMeasure_inverseGammaMeasure (h i)
  unfold logGammaArrayLaw
  infer_instance

theorem grskFullAnchorLaw_isProbability (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (grskFullAnchorLaw n θ) := by
  let h := logGammaArrayLaw_isProbability (fun _ : Fin (n+1) × Fin (n+1) ↦ 2 * θ) (fun _ ↦ 1)
    (fun _ ↦ mul_pos two_pos hθ)
  unfold grskFullAnchorLaw
  infer_instance

theorem grskSymmetricAnchorLaw_isProbability (n : ℕ) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α) :
    IsProbabilityMeasure (grskSymmetricAnchorLaw n θ α) := by
  let h := logGammaArrayLaw_isProbability (fun p : GRSKLowerIndex (n+1) ↦ grskSymmetricShape θ α p)
    grskSymmetricScale (grskSymmetricShape_pos hθ hα)
  unfold grskSymmetricAnchorLaw
  infer_instance

theorem grskFullAnchorLaw_density (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    grskFullAnchorLaw n θ =
      ((volume.prod volume).prod volume : Measure (GRSKAnchorPattern (n+1) × GRSKAnchorOff (n+1))).withDensity
        (fun z ↦ grskFullAnchorFactor θ z.1.1 * grskAnchorPatternFactor θ z.1 *
          grskAnchorPatternFactor θ (z.1.1,z.2)) := by
  unfold grskFullAnchorLaw logGammaArrayLaw
  rw [map_geometricRSK_full_logGamma_density θ hθ]
  let F (z : GRSKAnchorPattern (n+1) × GRSKAnchorOff (n+1)) :=
    grskFullAnchorFactor θ z.1.1 * grskAnchorPatternFactor θ z.1 * grskAnchorPatternFactor θ (z.1.1,z.2)
  have hD := measurable_grskFullAnchorFactor n θ
  have hP := measurable_grskAnchorPatternFactor n θ
  have hF : Measurable F := ((hD.comp measurable_fst.fst).mul (hP.comp measurable_fst)).mul
    (hP.comp (measurable_fst.fst.prodMk measurable_snd))
  have he : (fun x ↦ grskFullOutputDensity θ (expArray x)) = F ∘ grskFullAnchorCoordinates (n+1) :=
    funext (grskFullOutputDensity_coordinates θ hθ)
  rw [he]
  exact map_withDensity_of_comp (measurePreserving_grskFullAnchorCoordinates (n+1)) F hF

theorem grskSymmetricAnchorLaw_density (n : ℕ) (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < θ + α) :
    grskSymmetricAnchorLaw n θ α =
      (volume.prod volume : Measure (GRSKAnchorPattern (n+1))).withDensity
        (fun z ↦ grskSymmetricAnchorFactor θ α z.1 * grskAnchorPatternFactor θ z) := by
  unfold grskSymmetricAnchorLaw logGammaArrayLaw
  rw [map_geometricRSK_symmetric_logGamma_density θ α hθ hα]
  let F (z : GRSKAnchorPattern (n+1)) :=
    grskSymmetricAnchorFactor θ α z.1 * grskAnchorPatternFactor θ z
  have hF : Measurable F := ((measurable_grskSymmetricAnchorFactor n θ α).comp measurable_fst).mul
    (measurable_grskAnchorPatternFactor n θ)
  have he : (fun x ↦ grskSymmetricOutputDensity θ α (grskReflectLower (expArray x))) =
      F ∘ grskSymmetricAnchorCoordinates (n+1) :=
    funext (grskSymmetricOutputDensity_coordinates θ α hθ hα)
  rw [he]
  exact map_withDensity_of_comp (measurePreserving_grskSymmetricAnchorCoordinates (n+1)) F hF

/-- The full-space and symmetric log-gamma anchors share a Markov kernel for
the lower pattern, conditional on the full output diagonal. -/
theorem exists_same_grskAnchor_conditional_pattern (n : ℕ) (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < θ + α) :
    ∃ κ : Kernel (GRSKAnchorDiag (n+1)) (GRSKAnchorOff (n+1)), IsMarkovKernel κ ∧
      (grskFullAnchorLaw n θ).fst = (grskFullAnchorLaw n θ).fst.fst.compProd κ ∧
      grskSymmetricAnchorLaw n θ α = (grskSymmetricAnchorLaw n θ α).fst.compProd κ := by
  let μ := (volume : Measure (GRSKAnchorDiag (n+1)))
  let ν := (volume : Measure (GRSKAnchorOff (n+1)))
  let φ := grskAnchorPatternFactor (n := n) θ
  let a := grskFullAnchorFactor (n := n) θ
  let b := grskSymmetricAnchorFactor (n := n) θ α
  have hφ : Measurable φ := measurable_grskAnchorPatternFactor n θ
  let hFull := grskFullAnchorLaw_isProbability n hθ
  let hSym := grskSymmetricAnchorLaw_isProbability n hθ hα
  have hfull : grskFullAnchorLaw n θ =
      ((μ.prod ν).prod ν).withDensity (fun z ↦ a z.1.1 * φ z.1 * φ (z.1.1,z.2)) :=
    grskFullAnchorLaw_density n θ hθ
  have hsym : grskSymmetricAnchorLaw n θ α =
      (μ.prod ν).withDensity (fun z ↦ b z.1 * φ z) := grskSymmetricAnchorLaw_density n θ α hθ hα
  have hfinF : IsFiniteMeasure (((μ.prod ν).prod ν).withDensity
      (fun z ↦ a z.1.1 * φ z.1 * φ (z.1.1,z.2))) := by rw [← hfull]; infer_instance
  have hfinS : IsFiniteMeasure ((μ.prod ν).withDensity (fun z ↦ b z.1 * φ z)) := by
    rw [← hsym]
    infer_instance
  refine ⟨anchorPatternKernel ν φ hφ (fun _ ↦ 0), inferInstance, ?_⟩
  rw [hfull, hsym]
  exact same_anchorPattern_conditional ν μ φ hφ (grskAnchorPatternFactor_pos θ)
    (fun _ ↦ 0) a b (measurable_grskFullAnchorFactor n θ)
    (measurable_grskSymmetricAnchorFactor n θ α) (grskSymmetricAnchorFactor_pos hθ hα)

/-- The symmetric anchor diagonal law is absolutely continuous with respect
to the full-space diagonal law. This permits transfer of conditional
identities that hold almost everywhere under the full-space anchor. -/
theorem grskAnchorDiagonal_absolutelyContinuous (n : ℕ) (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < θ + α) :
    (grskSymmetricAnchorLaw n θ α).fst ≪ (grskFullAnchorLaw n θ).fst.fst := by
  let μ := (volume : Measure (GRSKAnchorDiag (n+1)))
  let ν := (volume : Measure (GRSKAnchorOff (n+1)))
  let φ := grskAnchorPatternFactor (n := n) θ
  let a := grskFullAnchorFactor (n := n) θ
  let b := grskSymmetricAnchorFactor (n := n) θ α
  let Z := anchorFiberMass ν φ
  have ha : Measurable a := measurable_grskFullAnchorFactor n θ
  have hb : Measurable b := measurable_grskSymmetricAnchorFactor n θ α
  have hφ : Measurable φ := measurable_grskAnchorPatternFactor n θ
  have hZ : Measurable Z := measurable_anchorFiberMass ν hφ
  let hSym := grskSymmetricAnchorLaw_isProbability n hθ hα
  have hsym : grskSymmetricAnchorLaw n θ α =
      (μ.prod ν).withDensity (fun z ↦ b z.1 * φ z) := grskSymmetricAnchorLaw_density n θ α hθ hα
  have hfin : IsFiniteMeasure ((μ.prod ν).withDensity (fun z ↦ b z.1 * φ z)) := by
    rw [← hsym]
    infer_instance
  have hZpos : ∀ᵐ x ∂μ, 0 < Z x := (ae_anchorFiberMass_good ν μ hφ
    (grskAnchorPatternFactor_pos θ) hb (grskSymmetricAnchorFactor_pos hθ hα)).mono fun _ h ↦ h.1
  have hapos (d : GRSKAnchorDiag (n+1)) : 0 < a d := ENNReal.ofReal_pos.mpr
    (mul_pos (Finset.prod_pos fun _ _ ↦ inv_pos.mpr (Real.Gamma_pos_of_pos (mul_pos two_pos hθ)))
      (Real.exp_pos _))
  have hfull : grskFullAnchorLaw n θ =
      ((μ.prod ν).prod ν).withDensity (fun z ↦ a z.1.1 * φ z.1 * φ (z.1.1,z.2)) :=
    grskFullAnchorLaw_density n θ hθ
  rw [hsym, fst_withDensity_anchorFiber ν μ φ hφ b hb,
    hfull, fst_withDensity_two_anchorPatterns ν μ φ hφ a ha,
    fst_withDensity_anchorFiber ν μ φ hφ (fun x ↦ a x * Z x) (ha.mul hZ)]
  apply (withDensity_absolutelyContinuous _ _).trans
  apply withDensity_absolutelyContinuous' ((ha.mul hZ).mul hZ).aemeasurable
  filter_upwards [hZpos] with x hx
  exact mul_ne_zero (mul_ne_zero (hapos x).ne' hx.ne') hx.ne'

end HalfSpaceKPZ.Polymer
