module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaOrder
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaDensity
public import HalfSpaceKPZ.Probability.PositiveAssociation

/-! # Monotone transitions of the free pinned log-gamma walk -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem zigzagLogGammaTransition_eq_stepDensity {θ : ℝ} (hθ : 0 < θ) (i : ℕ) (x y : ℝ) :
    zigzagLogGammaTransition θ i x y = freeLogGammaStepDensity θ (-(zigzagSign i*(y-x))) := by
  rw [zigzagLogGammaTransition_eq hθ,freeLogGammaStepDensity,div_eq_mul_inv,mul_comm]
  simp only [mul_neg,neg_mul,neg_neg]

theorem zigzagLogGammaTransition_pos {θ : ℝ} (hθ : 0 < θ) (i : ℕ) (x y : ℝ) :
    0 < zigzagLogGammaTransition θ i x y := by
  rw [zigzagLogGammaTransition_eq hθ]
  exact mul_pos (inv_pos.mpr (Gamma_pos_of_pos hθ)) (exp_pos _)

theorem measurable_zigzagLogGammaTransition {θ : ℝ} (hθ : 0 < θ) (i : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ zigzagLogGammaTransition θ i p.1 p.2) := by
  simp_rw [zigzagLogGammaTransition_eq hθ]
  fun_prop

theorem integral_zigzagLogGammaTransition {θ : ℝ} (hθ : 0 < θ) (i : ℕ) (x : ℝ) :
    ∫ y, zigzagLogGammaTransition θ i x y = 1 := by
  let d := freeLogGammaStepDensity θ
  have hStep : (∫⁻ y, ENNReal.ofReal (d y)) = 1 := by
    have hP := (freeLogGammaStep_isProbabilityMeasure hθ).measure_univ
    rw [freeLogGammaStep_eq_density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hP
    exact hP
  have hD : (∫ y, d y) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (freeLogGammaStepDensity_nonneg hθ))
      (continuous_freeLogGammaStepDensity θ).aestronglyMeasurable,hStep,ENNReal.toReal_one]
  simp_rw [zigzagLogGammaTransition_eq_stepDensity hθ]
  by_cases hi : i%2 = 0
  · simp only [zigzagSign,hi,ite_true,one_mul,neg_sub]
    exact ((volume : Measure ℝ).measurePreserving_sub_left x).integral_comp
      (Homeomorph.subLeft x).measurableEmbedding d |>.trans hD
  · simp only [zigzagSign,hi,ite_false,neg_one_mul,neg_neg]
    exact (measurePreserving_sub_right (volume : Measure ℝ) x).integral_comp
      (Homeomorph.subRight x).measurableEmbedding d |>.trans hD

/-- Total density of a suffix of `n+1` free zigzag edges ending at `b`. -/
@[expose] noncomputable def zigzagEndpointMass (θ b : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,i,x => zigzagLogGammaTransition θ i x b
  | n+1,i,x => ∫ y, zigzagLogGammaTransition θ i x y*zigzagEndpointMass θ b n (i+1) y

theorem measurable_zigzagEndpointMass {θ : ℝ} (hθ : 0 < θ) (b : ℝ) (n i : ℕ) :
    Measurable (zigzagEndpointMass θ b n i) := by
  induction n generalizing i with
  | zero =>
    change Measurable (fun x ↦ zigzagLogGammaTransition θ i x b)
    simp_rw [zigzagLogGammaTransition_eq hθ]
    fun_prop
  | succ n ih =>
    change Measurable (fun x ↦ ∫ y, zigzagLogGammaTransition θ i x y*zigzagEndpointMass θ b n (i+1) y)
    have hm : Measurable (fun p : ℝ × ℝ ↦ zigzagLogGammaTransition θ i p.1 p.2*zigzagEndpointMass θ b n (i+1) p.2) :=
      (measurable_zigzagLogGammaTransition hθ i).mul ((ih (i+1)).comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem zigzagEndpointMass_bounds {θ : ℝ} (hθ : 0 < θ) (b : ℝ) (n i : ℕ) (x : ℝ) :
    zigzagEndpointMass θ b n i x ∈ Ioc 0 (exp (θ*log θ-θ)/Gamma θ) := by
  induction n generalizing i x with
  | zero =>
    refine ⟨zigzagLogGammaTransition_pos hθ i x b,?_⟩
    rw [zigzagEndpointMass,zigzagLogGammaTransition_eq_stepDensity hθ]
    exact (le_norm_self _).trans (freeLogGammaStepDensity_le hθ _)
  | succ n ih =>
    let k := zigzagLogGammaTransition θ i x
    let D := zigzagEndpointMass θ b n (i+1)
    let C := exp (θ*log θ-θ)/Gamma θ
    have hK : ∫ y, k y = 1 := integral_zigzagLogGammaTransition hθ i x
    have ik : Integrable k := Integrable.of_integral_ne_zero (hK.trans_ne one_ne_zero)
    have iKD : Integrable (fun y ↦ k y*D y) := ik.mul_bdd (c := C)
      (measurable_zigzagEndpointMass hθ b n (i+1)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [norm_of_nonneg (ih (i+1) y).1.le]; exact (ih (i+1) y).2)
    have hKD (y : ℝ) : 0 < k y*D y := mul_pos (zigzagLogGammaTransition_pos hθ i x y) (ih (i+1) y).1
    have hMass : 0 < ∫ y, k y*D y := by
      refine (integral_pos_iff_support_of_nonneg (fun y ↦ (hKD y).le) iKD).mpr ?_
      rw [show Function.support (fun y ↦ k y*D y) = univ from eq_univ_of_forall fun y ↦ (hKD y).ne']
      rw [Real.volume_univ]
      exact ENNReal.zero_lt_top
    refine ⟨hMass,?_⟩
    change (∫ y, k y*D y) ≤ C
    exact (integral_mono iKD (ik.mul_const C) (fun y ↦ mul_le_mul_of_nonneg_left (ih (i+1) y).2
      (zigzagLogGammaTransition_pos hθ i x y).le)).trans_eq (by rw [integral_mul_const,hK,one_mul])

theorem integrable_zigzagEndpointMass_step {θ : ℝ} (hθ : 0 < θ) (b : ℝ) (n i : ℕ) (x : ℝ) :
    Integrable (fun y ↦ zigzagLogGammaTransition θ i x y*zigzagEndpointMass θ b n (i+1) y) := by
  have hi : Integrable (zigzagLogGammaTransition θ i x) :=
    Integrable.of_integral_ne_zero ((integral_zigzagLogGammaTransition hθ i x).trans_ne one_ne_zero)
  exact hi.mul_bdd (c := exp (θ*log θ-θ)/Gamma θ) (measurable_zigzagEndpointMass hθ b n (i+1)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      have h := zigzagEndpointMass_bounds hθ b n (i+1) y
      rw [norm_of_nonneg h.1.le]
      exact h.2)

/-- The one-step transition of a pinned chain, with its suffix mass
as the Doob weight. -/
@[expose] noncomputable def zigzagPinnedTransition {θ : ℝ} (hθ : 0 < θ) (b : ℝ) (n i : ℕ) : Kernel ℝ ℝ :=
  ⟨fun x ↦ volume.withDensity (fun y ↦ ENNReal.ofReal
    ((zigzagLogGammaTransition θ i x y * zigzagEndpointMass θ b n (i+1) y) / zigzagEndpointMass θ b (n+1) i x)),
    measurable_withDensity ((measurable_zigzagLogGammaTransition hθ i).mul
      ((measurable_zigzagEndpointMass hθ b n (i+1)).comp measurable_snd) |>.div
      ((measurable_zigzagEndpointMass hθ b (n+1) i).comp measurable_fst) |>.ennreal_ofReal)⟩

instance zigzagPinnedTransition_isMarkov {θ : ℝ} (hθ : 0 < θ) (b : ℝ) (n i : ℕ) :
    IsMarkovKernel (zigzagPinnedTransition hθ b n i) := by
  constructor
  intro x
  let D (y : ℝ) := zigzagLogGammaTransition θ i x y*zigzagEndpointMass θ b n (i+1) y
  let Z := zigzagEndpointMass θ b (n+1) i x
  have hZ := (zigzagEndpointMass_bounds hθ b (n+1) i x).1
  have hInt : Integrable D := integrable_zigzagEndpointMass_step hθ b n i x
  have hPos (y : ℝ) : 0 ≤ D y := mul_nonneg (zigzagLogGammaTransition_pos hθ i x y).le
    (zigzagEndpointMass_bounds hθ b n (i+1) y).1.le
  constructor
  change (volume.withDensity (fun y ↦ ENNReal.ofReal (D y/Z))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hInt.div_const Z) (Eventually.of_forall fun y ↦ div_nonneg (hPos y) hZ.le),
    integral_div]
  change ENNReal.ofReal (Z/Z) = 1
  rw [div_self hZ.ne',ENNReal.ofReal_one]

/-- Conditioning on a future endpoint preserves stochastic monotonicity
of the next height, because the common suffix factor cancels from each
two-by-two minor. -/
theorem monotone_integral_zigzagPinnedTransition {θ : ℝ} (hθ : 0 < θ) (b : ℝ) (n i : ℕ)
    (u : ℝ → ℝ) (mu : Measurable u) (hu : Monotone u) (hU : ∀ x, u x ∈ Icc 0 1) :
    Monotone (fun x ↦ ∫ y, u y ∂zigzagPinnedTransition hθ b n i x) := by
  let D (x y : ℝ) := zigzagLogGammaTransition θ i x y*zigzagEndpointMass θ b n (i+1) y
  let Z (x : ℝ) := zigzagEndpointMass θ b (n+1) i x
  have hZ (x : ℝ) : 0 < Z x := (zigzagEndpointMass_bounds hθ b (n+1) i x).1
  have hD (x y : ℝ) : 0 ≤ D x y := mul_nonneg (zigzagLogGammaTransition_pos hθ i x y).le
    (zigzagEndpointMass_bounds hθ b n (i+1) y).1.le
  have hExp (x : ℝ) : (∫ y, u y ∂zigzagPinnedTransition hθ b n i x) = (∫ y, u y*D x y)/Z x := by
    let f (y : ℝ) := ENNReal.ofReal (D x y/Z x)
    have mf : Measurable f := (((measurable_zigzagLogGammaTransition hθ i).comp (measurable_const.prodMk measurable_id)).mul
      (measurable_zigzagEndpointMass hθ b n (i+1)) |>.div_const _).ennreal_ofReal
    change (∫ y, u y ∂volume.withDensity f) = _
    rw [integral_withDensity_eq_integral_toReal_smul mf (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hEq (y : ℝ) : (f y).toReal • u y = (u y*D x y)/Z x := by
      rw [show f y = ENNReal.ofReal (D x y/Z x) from rfl,ENNReal.toReal_ofReal (div_nonneg (hD x y) (hZ x).le),smul_eq_mul]
      ring
    simp_rw [hEq]
    rw [integral_div]
  intro x₁ x₂ hx
  change (∫ y, u y ∂zigzagPinnedTransition hθ b n i x₁) ≤ ∫ y, u y ∂zigzagPinnedTransition hθ b n i x₂
  rw [hExp,hExp]
  apply integral_div_le_of_ordered_density (f := D x₁) (g := D x₂)
    (integrable_zigzagEndpointMass_step hθ b n i x₁) (integrable_zigzagEndpointMass_step hθ b n i x₂)
    (hZ x₁) (hZ x₂) mu hu hU
  intro y₁ y₂ hy
  let R (y : ℝ) := zigzagEndpointMass θ b n (i+1) y
  let k := zigzagLogGammaTransition θ i
  calc
    D x₂ y₁*D x₁ y₂ = (k x₁ y₂*k x₂ y₁)*(R y₁*R y₂) := by dsimp only [D,k,R]; ring
    _ ≤ (k x₁ y₁*k x₂ y₂)*(R y₁*R y₂) := mul_le_mul_of_nonneg_right
      (zigzagLogGammaTransition_mul_le hθ i hx hy)
      (mul_nonneg (zigzagEndpointMass_bounds hθ b n (i+1) y₁).1.le (zigzagEndpointMass_bounds hθ b n (i+1) y₂).1.le)
    _ = D x₁ y₁*D x₂ y₂ := by dsimp only [D,k,R]; ring

end HalfSpaceKPZ.Polymer
