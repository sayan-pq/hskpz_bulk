module

public import HalfSpaceKPZ.Polymer.OUDeterminantJumpComparison
public import HalfSpaceKPZ.Polymer.OUIndependentGaussianMeasure

/-! # The Gaussian majorant for the actual one-step noncolliding OU law -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

local notation "V" => ouVandermondeDet

/-- The normalizer of the stationary Vandermonde density. -/
@[expose] def ouStationaryNormalizer (n : ℕ) : ℝ :=
  ∫ x, noncollidingOUStationaryWeight (n := n) x ∂(Measure.pi fun _ ↦ volume)

theorem ouStationaryNormalizer_pos (n : ℕ) : 0 < ouStationaryNormalizer n :=
  integral_noncollidingOUStationaryWeight_pos n

theorem ouStationaryNormalizer_eq_integral_vandermonde (n : ℕ) :
    ouStationaryNormalizer n = ∫ x, (V x)^2 ∂ouStandardGaussianConfig n := by
  let ρ (x : Fin n → ℝ) := ∏ i, heatKernel 1 (x i)
  have hρ (x : Fin n → ℝ) : 0 ≤ ρ x := Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
  have mρ : Measurable ρ := Finset.measurable_prod _ fun i _ ↦
    (continuous_heatKernel 1).measurable.comp (measurable_pi_apply i)
  rw [ouStandardGaussianConfig_eq_withDensity, integral_withDensity_eq_integral_toReal_smul mρ.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ (V x)^2)]
  unfold ouStationaryNormalizer
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    change noncollidingOUStationaryWeight x = (ENNReal.ofReal (ρ x)).toReal • (V x)^2
    rw [ENNReal.toReal_ofReal (hρ x),smul_eq_mul]
    exact mul_comm _ _

/-- Test integrals against the first pair of the actual OU chain can be
evaluated using its Lebesgue pair density. -/
theorem lintegral_noncollidingOUChain_initialPair {n : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ ω, f (ω 0,ω 1) ∂noncollidingOUChain n r) =
      ENNReal.ofReal ((ouStationaryNormalizer n*ouTransitionNormalizer n (r 0))⁻¹) *
        ∫⁻ x, ∫⁻ y, f (x,y)*ENNReal.ofReal (ouPairNumerator (r 0) x y)
          ∂(Measure.pi fun _ ↦ volume) ∂(Measure.pi fun _ ↦ volume) := by
  let X := Fin n → ℝ
  let ν : Measure X := Measure.pi fun _ ↦ volume
  let e : (Fin 2 → X) ≃ᵐ X × X := MeasurableEquiv.finTwoArrow
  let W := (ouStationaryNormalizer n*ouTransitionNormalizer n (r 0))⁻¹
  have hW : 0 ≤ W := inv_nonneg.mpr
    (mul_nonneg (ouStationaryNormalizer_pos n).le (ouTransitionNormalizer_pos n (r 0).2.1).le)
  have hNum (z : Fin 2 → X) : noncollidingOUPathDensity r z =
      W*ouPairNumerator (r 0) (z 0) (z 1) := by
    simp only [noncollidingOUPathDensity,Fin.prod_univ_one,Fin.val_zero,Fin.castSucc_zero,Fin.succ_zero_eq_one]
    rw [← noncollidingOUStationaryWeight_div_integral_eq_hermiteDet_sq]
    change (noncollidingOUStationaryWeight (z 0)/ouStationaryNormalizer n) *
      noncollidingOUTransitionDensity (r 0) (z 0) (z 1) = _
    rw [div_mul_eq_mul_div, noncollidingOUStationaryWeight_mul_transition_eq_pairNumerator (r 0).2.1]
    unfold W
    ring
  have hPres : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ ν) (ν.prod ν) :=
    measurePreserving_finTwoArrow ν
  let F (p : X × X) := f p * ENNReal.ofReal (ouPairNumerator (r 0) p.1 p.2)
  have mF : Measurable F := by
    have cP : Continuous (fun p : X × X ↦ ouPairNumerator (r 0) p.1 p.2) := by
      have cA : Continuous (fun p : X × X ↦
          (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel (r 0) (p.1 i) (p.2 j)).det) := by
        apply Continuous.matrix_det
        apply continuous_pi
        intro i
        apply continuous_pi
        intro j
        change Continuous (fun p : X × X ↦ ornsteinUhlenbeckKernel (r 0) (p.1 i) (p.2 j))
        unfold ornsteinUhlenbeckKernel
        fun_prop
      have cGauss : Continuous (fun p : X × X ↦ ∏ i, heatKernel 1 (p.1 i)) :=
        continuous_finsetProd _ fun i _ ↦ (continuous_heatKernel 1).comp
          ((continuous_apply i).comp continuous_fst)
      have cV : Continuous (V : X → ℝ) := by
        unfold ouVandermondeDet
        apply Continuous.matrix_det
        apply continuous_pi
        intro i
        apply continuous_pi
        intro j
        exact (continuous_apply i).pow _
      exact (cGauss.mul cA).mul ((cV.comp continuous_fst).mul (cV.comp continuous_snd))
    exact mf.mul cP.measurable.ennreal_ofReal
  have h := lintegral_noncollidingOUChain_prefix n 1 r (f ∘ e) (mf.comp e.measurable)
  change (∫⁻ ω, f (ω 0,ω 1) ∂noncollidingOUChain n r) =
    ENNReal.ofReal W * ∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂ν
  change (∫⁻ ω, f (ω 0,ω 1) ∂noncollidingOUChain n r) =
    ∫⁻ z : Fin 2 → X, ENNReal.ofReal (noncollidingOUPathDensity r z)*(f ∘ e) z
      ∂(Measure.pi fun _ ↦ ν) at h
  rw [h]
  simp_rw [hNum,ENNReal.ofReal_mul hW]
  have he (z : Fin 2 → X) :
      ENNReal.ofReal W*ENNReal.ofReal (ouPairNumerator (r 0) (z 0) (z 1))*(f ∘ e) z =
        ENNReal.ofReal W * F (e z) := by
    unfold F
    change _ = ENNReal.ofReal W * (f (e z)*ENNReal.ofReal (ouPairNumerator (r 0) (z 0) (z 1)))
    rw [Function.comp_apply]
    ac_rfl
  simp_rw [he]
  calc
    _ = ENNReal.ofReal W * (∫⁻ z : Fin 2 → X, F (e z) ∂(Measure.pi fun _ ↦ ν)) :=
      lintegral_const_mul _ (mF.comp e.measurable)
    _ = _ := by rw [hPres.lintegral_comp mF,lintegral_prod _ mF.aemeasurable]

/-- A nonnegative symmetric test of the first noncolliding OU pair is
bounded by its independent Gaussian expectation with a Vandermonde weight. -/
theorem lintegral_noncollidingOUChain_initialPair_le_gaussian {n : ℕ}
    (r : ℕ → Ioo (0:ℝ) 1) (v : ℝ) (hv : 0 < v) (hv₂ : (r 0 : ℝ)^2+v^2=1)
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (mf : Measurable f)
    (hPerm : ∀ x y (σ : Equiv.Perm (Fin n)), f (x,y ∘ σ) = f (x,y)) :
    (∫⁻ ω, f (ω 0,ω 1) ∂noncollidingOUChain n r) ≤
      ENNReal.ofReal ((ouStationaryNormalizer n*(∏ i : Fin n, (r 0:ℝ)^i.val))⁻¹) *
        ∫⁻ x, ∫⁻ z, f (x,fun i ↦ (r 0:ℝ)*x i+v*z i) *
          ENNReal.ofReal |V x*V (fun i ↦ (r 0:ℝ)*x i+v*z i)|
          ∂ouStandardGaussianConfig n ∂ouStandardGaussianConfig n := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ volume
  let γ := ouStandardGaussianConfig n
  let ρ (x : Fin n → ℝ) := ∏ i, heatKernel 1 (x i)
  let χ (x z : Fin n → ℝ) (i : Fin n) := (r 0:ℝ)*x i+v*z i
  let G (x y : Fin n → ℝ) := f (x,y)*ENNReal.ofReal |V x*V y|
  let R := ∏ i : Fin n, (r 0:ℝ)^i.val
  have hZ := ouStationaryNormalizer_pos n
  have hR : 0 < R := Finset.prod_pos fun _ _ ↦ pow_pos (r 0).2.1 _
  have hN : 0 < (n.factorial:ℝ) := by positivity
  have mV : Measurable (V : (Fin n → ℝ) → ℝ) := by
    apply Continuous.measurable
    unfold ouVandermondeDet
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).pow _
  have mG : Measurable (Function.uncurry G) := mf.mul
    ((((mV.comp measurable_fst).mul (mV.comp measurable_snd)).norm).ennreal_ofReal)
  have hρ (x : Fin n → ℝ) : 0 ≤ ρ x := Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
  have mρ : Measurable ρ := Finset.measurable_prod _ fun i _ ↦
    (continuous_heatKernel 1).measurable.comp (measurable_pi_apply i)
  have mχ : Measurable (Function.uncurry χ) := by
    apply Measurable.of_eval
    intro i
    exact (((measurable_pi_apply i).comp measurable_fst).const_mul _).add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _)
  have hRow (x : Fin n → ℝ) :
      (∫⁻ y, f (x,y)*ENNReal.ofReal (ouIndependentPairMajorant (r 0) x y) ∂ν) =
        ENNReal.ofReal (ρ x)*(∫⁻ z, G x (χ x z) ∂γ) := by
    have hν : γ.map (χ x) = ν.withDensity (fun y ↦
        ENNReal.ofReal (∏ i, ornsteinUhlenbeckKernel (r 0) (x i) (y i))) :=
      ouIndependentGaussianConfig_map (r 0) v hv hv₂ x
    have mW : Measurable (fun y : Fin n → ℝ ↦ ENNReal.ofReal
          (∏ i, ornsteinUhlenbeckKernel (r 0) (x i) (y i))) := by
      apply Measurable.ennreal_ofReal
      refine Finset.measurable_prod _ fun i _ ↦ ?_
      have hA : Measurable (fun y : Fin n → ℝ ↦ y i-(r 0:ℝ)*x i) :=
        (measurable_pi_apply i).sub_const _
      exact (continuous_heatKernel (1-(r 0:ℝ)^2).toNNReal).measurable.comp hA
    have mGx : Measurable (G x) := mG.comp measurable_prodMk_left
    have mχx : Measurable (χ x) := mχ.comp measurable_prodMk_left
    rw [← lintegral_map mGx mχx,hν,lintegral_withDensity_eq_lintegral_mul ν mW mGx,
      ← lintegral_const_mul _ (mW.mul mGx)]
    apply lintegral_congr
    intro y
    unfold ouIndependentPairMajorant G ρ
    rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hρ x)), ENNReal.ofReal_mul (abs_nonneg _)]
    simp only [ρ,Pi.mul_apply]
    ac_rfl
  rw [lintegral_noncollidingOUChain_initialPair r f mf]
  refine (mul_le_mul_of_nonneg_left (lintegral_ouPairNumerator_le_majorant (r 0) f mf hPerm)
    (zero_le : (0:ℝ≥0∞) ≤ _)).trans_eq ?_
  change ENNReal.ofReal ((ouStationaryNormalizer n*ouTransitionNormalizer n (r 0))⁻¹) *
      ((n.factorial:ℝ≥0∞) * ∫⁻ x, ∫⁻ y, f (x,y)*ENNReal.ofReal (ouIndependentPairMajorant (r 0) x y) ∂ν ∂ν) =
    ENNReal.ofReal ((ouStationaryNormalizer n*R)⁻¹) * ∫⁻ x, ∫⁻ z, G x (χ x z) ∂γ ∂γ
  simp_rw [hRow]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul]
  · have hN' : ((ouStationaryNormalizer n*ouTransitionNormalizer n (r 0))⁻¹)*(n.factorial:ℝ) =
        (ouStationaryNormalizer n*R)⁻¹ := by
      unfold ouTransitionNormalizer
      change (ouStationaryNormalizer n*((n.factorial:ℝ)*R))⁻¹*(n.factorial:ℝ) =
        (ouStationaryNormalizer n*R)⁻¹
      field_simp
    have mInner₀ : Measurable (Function.uncurry (fun x z ↦ G x (χ x z))) :=
      mG.comp (measurable_fst.prodMk mχ)
    have mInner : Measurable (fun x ↦ ∫⁻ z, G x (χ x z) ∂γ) :=
      mInner₀.lintegral_prod_right
    have hOuter : (∫⁻ x, ∫⁻ z, G x (χ x z) ∂γ ∂γ) =
        ∫⁻ x, ENNReal.ofReal (ρ x)*(∫⁻ z, G x (χ x z) ∂γ) ∂ν := by
      calc
        _ = ∫⁻ x, ∫⁻ z, G x (χ x z) ∂γ ∂ν.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
          congrArg (fun m ↦ ∫⁻ x, ∫⁻ z, G x (χ x z) ∂γ ∂m)
            (ouStandardGaussianConfig_eq_withDensity n)
        _ = _ := lintegral_withDensity_eq_lintegral_mul ν mρ.ennreal_ofReal mInner
    rw [hN',← hOuter]
  · exact inv_nonneg.mpr (mul_nonneg hZ.le (ouTransitionNormalizer_pos n (r 0).2.1).le)

end HalfSpaceKPZ.Polymer
