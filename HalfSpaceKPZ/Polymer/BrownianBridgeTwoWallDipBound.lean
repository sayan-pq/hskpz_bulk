module

public import HalfSpaceKPZ.Polymer.BrownianBridgeTwoWallComparison
public import HalfSpaceKPZ.Probability.BrownianBridgeWindowDeviations

/-! # Uniform scalar soft dip bound for bounded resampling durations -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem bridgeAboveConstant_preimage_compl {σ x y K : ℝ} {T : ℝ≥0} :
    (scaledBrownianBridgePath σ T x y ⁻¹' bridgeAboveConstant T K)ᶜ =
      brownianBridgeDip σ T x y K := by
  ext p
  change (¬ ∀ t ≤ T, K ≤ scaledBrownianBridgePath σ T x y p t) ↔
    ∃ t ≤ T, scaledBrownianBridgePath σ T x y p t < K
  push Not
  rfl

theorem measurable_scaledBrownianBridgePath (σ : ℝ) (T : ℝ≥0) (x y : ℝ) :
    Measurable (scaledBrownianBridgePath σ T x y) :=
  (measurable_brownianBridgePath T (x/σ) (y/σ)).const_smul σ

theorem bridgeSoftWeight_mem_Icc (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ z, 0 ≤ H z)
    (l f : C(ℝ≥0,ℝ)) : bridgeSoftWeight T H l f ∈ Icc 0 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hH _))⟩

theorem integrable_bridgeSoftWeight_on_brownianPathLaw (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ z, 0 ≤ H z)
    {F G : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)} (mF : Measurable F) (mG : Measurable G) :
    Integrable (fun p ↦ bridgeSoftWeight T H (F p) (G p)) brownianPathLaw := by
  apply Integrable.of_bound (((continuous_bridgeSoftWeight T H).measurable.comp
    (mF.prodMk mG)).aestronglyMeasurable) 1
  exact ae_of_all _ fun p ↦ by
    change ‖bridgeSoftWeight T H (F p) (G p)‖ ≤ 1
    rw [Real.norm_of_nonneg (bridgeSoftWeight_mem_Icc T H hH _ _).1]
    exact (bridgeSoftWeight_mem_Icc T H hH _ _).2

private theorem bridgeSoftWeight_ge_exp_neg_one {T : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ) (c : ℝ≥0)
    (hSmall : (T:ℝ)*(κ*((c:ℝ)^2*exp (-(c:ℝ)))) ≤ 1)
    (l f : C(ℝ≥0,ℝ)) (hGap : ∀ t ≤ T, l t+1 ≤ f t) :
    exp (-1) ≤ bridgeSoftWeight T (scaledPrefactorExponentialBridgeHamiltonian κ c) l f := by
  unfold bridgeSoftWeight
  apply exp_le_exp.mpr
  apply neg_le_neg
  let F (t : ℝ) := scaledPrefactorExponentialBridgeHamiltonian κ c (l t.toNNReal-f t.toNNReal)
  let W := κ*((c:ℝ)^2*exp (-(c:ℝ)))
  have cF : Continuous F := by unfold F; fun_prop
  calc
    (∫ t in Icc (0:ℝ) (T:ℝ), F t) ≤ ∫ t in Icc (0:ℝ) (T:ℝ), W := by
      refine setIntegral_mono_on cF.integrableOn_Icc (integrableOn_const measure_Icc_lt_top.ne)
        measurableSet_Icc (fun t ht ↦ ?_)
      have hg := hGap t.toNNReal ((Real.toNNReal_le_iff_le_coe).2 ht.2)
      change κ*((c:ℝ)^2*exp ((c:ℝ)*(l t.toNNReal-f t.toNNReal))) ≤ W
      apply mul_le_mul_of_nonneg_left _ hκ
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply exp_le_exp.mpr
      rw [← mul_neg_one]
      exact mul_le_mul_of_nonneg_left (by linarith only [hg]) c.property
    _ = (T:ℝ)*W := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (NNReal.coe_nonneg T),sub_zero,smul_eq_mul]
    _ ≤ 1 := hSmall

/-- A scalar tilted bridge with arbitrary lower wall has an exponentially
small weighted dip relative to its normalizing constant, uniformly over
interval lengths at most `Tmax`. The comparison bridge has both endpoints
at `b` and has a free upward clearance `w+1` from the upper wall. -/
theorem eventually_integral_scalarSoftTwoWall_dip_le {σ κ b w r : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ)
    (hw : 0 < w) (hr : 0 < r) {Tmax : ℝ≥0} (hTmax : 0 < Tmax) :
    ∀ᶠ c : ℝ≥0 in atTop, ∀ {T : ℝ≥0}, 0 < T → T ≤ Tmax →
      ∀ a z : ℝ, b ≤ a → b ≤ z → ∀ u l : C(ℝ≥0,ℝ), (∀ t, b+w+1 ≤ u t) →
        let H := scaledPrefactorExponentialBridgeHamiltonian κ c
        let F := scaledBrownianBridgePath σ T a z
        let W (p : C(ℝ≥0,ℝ)) := bridgeSoftWeight T H (F p) u * bridgeSoftWeight T H l (F p)
        (∫ p in brownianBridgeDip σ T a z (b-r), W p ∂brownianPathLaw) ≤
          (exp (-2*r^2/(σ^2*(Tmax:ℝ)))/(exp (-1)*(1-exp (-2*w^2/(σ^2*(Tmax:ℝ)))))) *
            (∫ p, W p ∂brownianPathLaw) := by
  have hc : Tendsto (fun c : ℝ≥0 ↦ (c:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hDecay := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hc
  have hF : Tendsto (fun c : ℝ≥0 ↦ (Tmax:ℝ)*(κ*((c:ℝ)^2*exp (-(c:ℝ))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (hDecay.const_mul κ).const_mul (Tmax:ℝ)
  filter_upwards [hF.eventually_le_const zero_lt_one] with c hcSmall
  intro T hT hTT a z ha hz u l hu H F₁ W₁
  let u₀ := ContinuousMap.const (ℝ≥0) (b+w+1)
  let F₀ := scaledBrownianBridgePath σ T b b
  let W₀ (p : C(ℝ≥0,ℝ)) := bridgeSoftWeight T H (F₀ p) u₀
  let Z₀ := ∫ p, W₀ p ∂brownianPathLaw
  let Z₁ := ∫ p, W₁ p ∂brownianPathLaw
  let D₀ := brownianBridgeDip σ T b b (b-r)
  let D₁ := brownianBridgeDip σ T a z (b-r)
  let p₀ := exp (-1)*(1-exp (-2*w^2/(σ^2*(Tmax:ℝ))))
  let e₀ := exp (-2*r^2/(σ^2*(Tmax:ℝ)))
  have hH (z : ℝ) : 0 ≤ H z := scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _
  have mF₀ : Measurable F₀ := measurable_scaledBrownianBridgePath ..
  have mF₁ : Measurable F₁ := measurable_scaledBrownianBridgePath ..
  have i₀ : Integrable W₀ brownianPathLaw := integrable_bridgeSoftWeight_on_brownianPathLaw _ _ hH mF₀ measurable_const
  have i₁ : Integrable W₁ brownianPathLaw := by
    have h₁ := integrable_bridgeSoftWeight_on_brownianPathLaw T H hH mF₁ (measurable_const (a := u))
    have h₂ := integrable_bridgeSoftWeight_on_brownianPathLaw T H hH (measurable_const (a := l)) mF₁
    apply Integrable.of_bound (h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable) 1
    exact ae_of_all _ fun p ↦ by
      have hA := bridgeSoftWeight_mem_Icc T H hH (F₁ p) u
      have hB := bridgeSoftWeight_mem_Icc T H hH l (F₁ p)
      change ‖bridgeSoftWeight T H (F₁ p) u * bridgeSoftWeight T H l (F₁ p)‖ ≤ 1
      rw [Real.norm_of_nonneg (mul_nonneg hA.1 hB.1)]
      exact (mul_le_of_le_one_right hA.1 hB.2).trans hA.2
  have mD₀ : MeasurableSet D₀ := measurableSet_brownianBridgeDip ..
  have mD₁ : MeasurableSet D₁ := measurableSet_brownianBridgeDip ..
  have hCross := integral_scalarSoftTwoWall_survival_ge_oneUpperWall hT hσ hκ c ha hz u₀ u l hu (b-r)
  have hCross' : (∫ p in D₁, W₁ p ∂brownianPathLaw)*Z₀ ≤
      (∫ p in D₀, W₀ p ∂brownianPathLaw)*Z₁ := by
    have hD₀ : D₀ᶜ = F₀ ⁻¹' bridgeAboveConstant T (b-r) := by
      exact (congrArg (fun s : Set C(ℝ≥0,ℝ) ↦ sᶜ)
        (bridgeAboveConstant_preimage_compl (σ := σ) (T := T) (x := b) (y := b) (K := b-r))).symm.trans (compl_compl _)
    have hD₁ : D₁ᶜ = F₁ ⁻¹' bridgeAboveConstant T (b-r) := by
      exact (congrArg (fun s : Set C(ℝ≥0,ℝ) ↦ sᶜ)
        (bridgeAboveConstant_preimage_compl (σ := σ) (T := T) (x := a) (y := z) (K := b-r))).symm.trans (compl_compl _)
    change (∫ p in F₀ ⁻¹' bridgeAboveConstant T (b-r), W₀ p ∂brownianPathLaw)*Z₁ ≤
      Z₀*(∫ p in F₁ ⁻¹' bridgeAboveConstant T (b-r), W₁ p ∂brownianPathLaw) at hCross
    rw [← hD₀,← hD₁] at hCross
    have e₀ := integral_add_compl mD₀ i₀
    have e₁ := integral_add_compl mD₁ i₁
    change _ + _ = Z₀ at e₀
    change _ + _ = Z₁ at e₁
    have h₀ : (∫ p in D₀ᶜ, W₀ p ∂brownianPathLaw) = Z₀-(∫ p in D₀, W₀ p ∂brownianPathLaw) := by linarith
    have h₁ : (∫ p in D₁ᶜ, W₁ p ∂brownianPathLaw) = Z₁-(∫ p in D₁, W₁ p ∂brownianPathLaw) := by linarith
    rw [h₀,h₁] at hCross
    nlinarith only [hCross]
  have hDen : ∀ v : ℝ, 0 ≤ v → -2*v^2/(σ^2*(T:ℝ)) ≤ -2*v^2/(σ^2*(Tmax:ℝ)) := by
    intro v _
    have hp : 0 < σ^2*(T:ℝ) := mul_pos (sq_pos_of_pos hσ) hT
    have hp' : 0 < σ^2*(Tmax:ℝ) := mul_pos (sq_pos_of_pos hσ) hTmax
    have hD : σ^2*(T:ℝ) ≤ σ^2*(Tmax:ℝ) := mul_le_mul_of_nonneg_left hTT (sq_nonneg _)
    have h := div_le_div_of_nonneg_left (show 0 ≤ 2*v^2 by positivity) hp hD
    simpa only [neg_div,neg_mul] using neg_le_neg h
  have hDip₀ : (∫ p in D₀, W₀ p ∂brownianPathLaw) ≤ e₀ := by
    have h₁ : (∫ p in D₀, W₀ p ∂brownianPathLaw) ≤ brownianPathLaw.real D₀ := by
      have h := integral_mono i₀.integrableOn (integrable_const (μ := brownianPathLaw.restrict D₀) (1:ℝ))
        (fun p ↦ (bridgeSoftWeight_mem_Icc T H hH (F₀ p) u₀).2)
      simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] using h
    refine h₁.trans ?_
    unfold D₀ Measure.real e₀
    rw [measure_brownianBridgeDip hσ hT (by linarith : b-r < b) (by linarith : b-r < b),
      ENNReal.toReal_ofReal (exp_nonneg _)]
    apply exp_le_exp.mpr
    convert hDen r hr.le using 1
    ring
  have hZ₀ : p₀ ≤ Z₀ := by
    let E := brownianBridgeRise σ T b b (b+w)
    have mE : MeasurableSet E := measurableSet_brownianBridgeRise ..
    have hE : 1-exp (-2*w^2/(σ^2*(Tmax:ℝ))) ≤ brownianPathLaw.real Eᶜ := by
      rw [measureReal_compl mE,probReal_univ]
      change _ ≤ 1-(brownianPathLaw E).toReal
      unfold E
      rw [measure_brownianBridgeRise hσ hT (by linarith : b < b+w) (by linarith : b < b+w),
        ENNReal.toReal_ofReal (exp_nonneg _)]
      apply sub_le_sub_left
      apply exp_le_exp.mpr
      convert hDen w hw.le using 1
      ring
    have hSmall : (T:ℝ)*(κ*((c:ℝ)^2*exp (-(c:ℝ)))) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show (T:ℝ) ≤ (Tmax:ℝ) from hTT)
        (show 0 ≤ κ*((c:ℝ)^2*exp (-(c:ℝ))) by positivity)).trans hcSmall
    have hW (p : C(ℝ≥0,ℝ)) (hp : p ∈ Eᶜ) : exp (-1) ≤ W₀ p := by
      apply bridgeSoftWeight_ge_exp_neg_one hκ c hSmall (F₀ p) u₀
      intro t ht
      have h := le_of_not_gt (fun h : b+w < F₀ p t ↦ hp ⟨t,ht,h⟩)
      change F₀ p t+1 ≤ b+w+1
      linarith only [h]
    calc
      p₀ ≤ exp (-1)*brownianPathLaw.real Eᶜ := mul_le_mul_of_nonneg_left hE (exp_nonneg _)
      _ = ∫ _ in Eᶜ, exp (-1) ∂brownianPathLaw := by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ ∫ p in Eᶜ, W₀ p ∂brownianPathLaw :=
        setIntegral_mono_on (integrable_const _) i₀.integrableOn mE.compl hW
      _ ≤ Z₀ := setIntegral_le_integral i₀ (ae_of_all _ fun p ↦ (bridgeSoftWeight_mem_Icc T H hH (F₀ p) u₀).1)
  have hZ₁ : 0 ≤ Z₁ := integral_nonneg fun p ↦ mul_nonneg
    (bridgeSoftWeight_mem_Icc T H hH (F₁ p) u).1 (bridgeSoftWeight_mem_Icc T H hH l (F₁ p)).1
  have hP₀ : 0 < p₀ := mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0) (sq_pos_of_pos hw)) (mul_pos (sq_pos_of_pos hσ) hTmax))))
  change (∫ p in D₁, W₁ p ∂brownianPathLaw) ≤ (e₀/p₀)*Z₁
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hP₀).2
  have hDip₁ : 0 ≤ ∫ p in D₁, W₁ p ∂brownianPathLaw := integral_nonneg fun p ↦ mul_nonneg
    (bridgeSoftWeight_mem_Icc T H hH (F₁ p) u).1 (bridgeSoftWeight_mem_Icc T H hH l (F₁ p)).1
  exact (mul_le_mul_of_nonneg_left hZ₀ hDip₁).trans (hCross'.trans (mul_le_mul_of_nonneg_right hDip₀ hZ₁))

end HalfSpaceKPZ.Polymer
