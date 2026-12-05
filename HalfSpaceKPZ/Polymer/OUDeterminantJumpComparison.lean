module

public import HalfSpaceKPZ.Polymer.OUWeightedGaussianIncrementLimit
public import HalfSpaceKPZ.Polymer.HermiteOUFinitePathLaw

/-! # Comparing the OU determinant with independent Gaussian transitions -/

noncomputable section

public section

open Filter MeasureTheory Matrix Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

local notation "V" => ouVandermondeDet

/-- The determinant of the scalar OU transitions is bounded by its permanent. -/
theorem abs_det_ornsteinUhlenbeckKernel_le_permanent {n : ℕ} (r : ℝ)
    (x y : Fin n → ℝ) :
    |(Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det| ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ i, ornsteinUhlenbeckKernel r (x i) (y (σ i)) := by
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)
  change |P.det| ≤ _
  rw [← Matrix.det_transpose P, Matrix.det_apply']
  simp only [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  simp only [Real.norm_eq_abs]
  apply Finset.sum_le_sum
  intro σ _
  rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    exact abs_nonneg _
  · intro i _
    change |ornsteinUhlenbeckKernel r (x i) (y (σ i))| ≤ _
    unfold ornsteinUhlenbeckKernel
    rw [abs_of_nonneg (heatKernel_nonneg _ _)]

private theorem abs_ouVandermondeDet_perm {n : ℕ} (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    |V (y ∘ σ)| = |V y| := by
  have he : Matrix.vandermonde (y ∘ σ) = (Matrix.vandermonde y).submatrix σ (Equiv.refl _) := by
    ext i j
    rfl
  rw [ouVandermondeDet,he,Matrix.abs_det_submatrix_equiv_equiv]
  rfl

/-- The label permutations can be integrated out from the absolute
OU determinant without losing a rank-dependent factorial in the bound. -/
theorem lintegral_abs_det_ornsteinUhlenbeckKernel_le {n : ℕ} (r : ℝ)
    (x : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ≥0∞) (mf : Measurable f)
    (hPerm : ∀ y (σ : Equiv.Perm (Fin n)), f (y ∘ σ) = f y) :
    (∫⁻ y, f y * ENNReal.ofReal |(Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det|
        ∂(Measure.pi fun _ ↦ volume)) ≤
      (n.factorial : ℝ≥0∞) *
        ∫⁻ y, f y * ENNReal.ofReal (∏ i, ornsteinUhlenbeckKernel r (x i) (y i))
          ∂(Measure.pi fun _ ↦ volume) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ volume
  let W (y : Fin n → ℝ) : ℝ := ∏ i, ornsteinUhlenbeckKernel r (x i) (y i)
  let F (y : Fin n → ℝ) := f y * ENNReal.ofReal (W y)
  have hW (y : Fin n → ℝ) : 0 ≤ W y := Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
  have mW : Measurable W := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    unfold ornsteinUhlenbeckKernel
    have h : Measurable (fun y : Fin n → ℝ ↦ y i-r*x i) :=
      (measurable_pi_apply i).sub_const _
    exact (continuous_heatKernel (1-r^2).toNNReal).measurable.comp h
  have mF : Measurable F := mf.mul mW.ennreal_ofReal
  have hPt (y : Fin n → ℝ) :
      f y * ENNReal.ofReal |(Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det| ≤
      ∑ σ : Equiv.Perm (Fin n), F (y ∘ σ) := by
    refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (abs_det_ornsteinUhlenbeckKernel_le_permanent r x y)) (zero_le : 0 ≤ f y)).trans_eq ?_
    change f y * ENNReal.ofReal (∑ σ : Equiv.Perm (Fin n), W (y ∘ σ)) = _
    have hSum : ENNReal.ofReal (∑ σ : Equiv.Perm (Fin n), W (y ∘ σ)) =
        ∑ σ : Equiv.Perm (Fin n), ENNReal.ofReal (W (y ∘ σ)) :=
      ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hW (y ∘ σ))
    rw [hSum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun σ _ ↦ by simp only [F,hPerm])
  refine (lintegral_mono hPt).trans_eq ?_
  change (∫⁻ a, ∑ σ : Equiv.Perm (Fin n), F (a ∘ σ) ∂ν) =
    (n.factorial : ℝ≥0∞) * ∫⁻ y, F y ∂ν
  have hLin : (∫⁻ y, ∑ σ : Equiv.Perm (Fin n), F (y ∘ σ) ∂ν) =
      ∑ σ : Equiv.Perm (Fin n), ∫⁻ y, F (y ∘ σ) ∂ν :=
    lintegral_finsetSum _ (fun σ _ ↦ mF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)))
  rw [hLin]
  have hI (σ : Equiv.Perm (Fin n)) : (∫⁻ y, F (y ∘ σ) ∂ν) = ∫⁻ y, F y ∂ν := by
    have hp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure ℝ)) σ.symm
    have he (y : Fin n → ℝ) : MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm y = y ∘ σ := by
      funext i
      simpa only [Equiv.symm_apply_apply,Function.comp_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) σ.symm y (σ i))
    simpa only [he] using hp.lintegral_comp mF
  simp_rw [hI]
  simp [F,W,Fintype.card_perm,nsmul_eq_mul]

/-- The physical one-step pair density before normalization by the
stationary integral and the one-step Vandermonde normalization. -/
@[expose] def ouPairNumerator {n : ℕ} (r : ℝ) (x y : Fin n → ℝ) : ℝ :=
  ((∏ i, heatKernel 1 (x i)) * (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det) *
    (V x*V y)

/-- The stationary weight cancels the first Vandermonde denominator
against the finite OU transition. -/
theorem noncollidingOUStationaryWeight_mul_transition_eq_pairNumerator {n : ℕ} {r : ℝ}
    (hr : 0 < r) (x y : Fin n → ℝ) :
    noncollidingOUStationaryWeight x * noncollidingOUTransitionDensity r x y =
      ouPairNumerator r x y / ouTransitionNormalizer n r := by
  have hp : 0 < ∏ j : Fin n, r^j.val := Finset.prod_pos fun _ _ ↦ pow_pos hr _
  have hn : 0 < (n.factorial:ℝ) := by positivity
  by_cases h : Function.Injective x
  · have hV := Matrix.det_vandermonde_ne_zero_iff.mpr h
    unfold noncollidingOUStationaryWeight noncollidingOUTransitionDensity ouPairNumerator
      ouTransitionNormalizer ouVandermondeDet
    field_simp
  · have hV := not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp h)
    simp [noncollidingOUStationaryWeight,ouPairNumerator,ouVandermondeDet,hV]

/-- The positive Gaussian majorant for the unnormalized two-time density. -/
@[expose] def ouIndependentPairMajorant {n : ℕ} (r : ℝ) (x y : Fin n → ℝ) : ℝ :=
  |V x*V y| * (∏ i, heatKernel 1 (x i)) *
    ∏ i, ornsteinUhlenbeckKernel r (x i) (y i)

/-- For a test invariant under label permutations in its second argument,
the absolute determinant bound integrates to the independent pair majorant. -/
theorem lintegral_ouPairNumerator_le_majorant {n : ℕ} (r : ℝ)
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (mf : Measurable f)
    (hPerm : ∀ x y (σ : Equiv.Perm (Fin n)), f (x,y ∘ σ) = f (x,y)) :
    (∫⁻ x, ∫⁻ y, f (x,y)*ENNReal.ofReal (ouPairNumerator r x y)
      ∂(Measure.pi fun _ ↦ volume) ∂(Measure.pi fun _ ↦ volume)) ≤
      (n.factorial:ℝ≥0∞) * ∫⁻ x, ∫⁻ y, f (x,y)*ENNReal.ofReal (ouIndependentPairMajorant r x y)
        ∂(Measure.pi fun _ ↦ volume) ∂(Measure.pi fun _ ↦ volume) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi (fun _ ↦ volume)
  let w (x y : Fin n → ℝ) := |V x*V y| * (∏ i, heatKernel 1 (x i))
  let G (x y : Fin n → ℝ) := f (x,y)*ENNReal.ofReal (w x y)
  have hw (x y : Fin n → ℝ) : 0 ≤ w x y := mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)
  have mV : Measurable (V : (Fin n → ℝ) → ℝ) := by
    apply Continuous.measurable
    unfold ouVandermondeDet
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x : Fin n → ℝ ↦ (x i)^j.val)
    exact (continuous_apply i).pow _
  have mw (x : Fin n → ℝ) : Measurable (w x) := by
    change Measurable (fun y ↦ ‖V x*V y‖*(∏ i, heatKernel 1 (x i)))
    exact ((mV.const_mul (V x)).norm).mul_const _
  have mG (x : Fin n → ℝ) : Measurable (G x) :=
    (mf.comp measurable_prodMk_left).mul (mw x).ennreal_ofReal
  have hG (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : G x (y ∘ σ) = G x y := by
    unfold G w
    simp only [hPerm,abs_mul,abs_ouVandermondeDet_perm]
  let F (x y : Fin n → ℝ) := f (x,y)*ENNReal.ofReal (ouIndependentPairMajorant r x y)
  have mF : Measurable (Function.uncurry F) := by
    have mP : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∏ i, ornsteinUhlenbeckKernel r (p.1 i) (p.2 i)) := by
      refine Finset.measurable_prod _ fun i _ ↦ ?_
      have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 i-r*p.1 i) :=
        ((measurable_pi_apply i).comp measurable_snd).sub
          (((measurable_pi_apply i).comp measurable_fst).const_mul _)
      exact (continuous_heatKernel (1-r^2).toNNReal).measurable.comp hm
    have mW : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ w p.1 p.2) :=
      (((mV.comp measurable_fst).mul (mV.comp measurable_snd)).norm).mul
        (Finset.measurable_prod _ fun i _ ↦ (continuous_heatKernel 1).measurable.comp
          ((measurable_pi_apply i).comp measurable_fst))
    exact mf.mul (mW.mul mP).ennreal_ofReal
  have hAbs (x y : Fin n → ℝ) : ENNReal.ofReal (ouPairNumerator r x y) ≤
      ENNReal.ofReal (w x y)*ENNReal.ofReal
        |(Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det| := by
    rw [← ENNReal.ofReal_mul (hw x y)]
    apply ENNReal.ofReal_le_ofReal
    refine (le_abs_self _).trans_eq ?_
    unfold ouPairNumerator w
    rw [abs_mul,abs_mul,abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)]
    ring
  have hRow (x : Fin n → ℝ) :
      (∫⁻ y, f (x,y)*ENNReal.ofReal (ouPairNumerator r x y) ∂ν) ≤
        (n.factorial:ℝ≥0∞)*(∫⁻ y, F x y ∂ν) := by
    refine (lintegral_mono fun y ↦ ?_).trans
      (lintegral_abs_det_ornsteinUhlenbeckKernel_le r x (G x) (mG x) (hG x) |>.trans_eq ?_)
    · change _ ≤ G x y * _
      change _ ≤ (f (x,y)*ENNReal.ofReal (w x y))*_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hAbs x y) (zero_le : 0 ≤ f (x,y))
    · congr 1
      apply lintegral_congr
      intro y
      unfold F G ouIndependentPairMajorant w
      rw [ENNReal.ofReal_mul (hw x y),mul_assoc]
  refine (lintegral_mono hRow).trans_eq ?_
  rw [lintegral_const_mul _ mF.lintegral_prod_right]

end HalfSpaceKPZ.Polymer
