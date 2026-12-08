import AggarwalHuang.DysonSignedCycleDomination

/-!
# Conjugation transfer for genuine global phase-cycle measures

An injective positive phase branch has at most one point in every
spatial fiber. Nonatomic phase measures therefore discharge all four
ordinary pole exclusions on the product measure.
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

theorem ae_positiveCurve_pair_ne_of_injective
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (hZ : Function.Injective Z)
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] [NullSingletonClass ν]
    (hν : ∀ᵐ q ∂ν,0 < q) :
    ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,
      positiveCurveExtension W sW p.1 ≠ positiveCurveExtension Z sZ p.2 := by
  let W₀ := positiveCurveExtension W sW
  let Z₀ := positiveCurveExtension Z sZ
  let S := {p : ℝ×ℝ | 0 < p.2 ∧ W₀ p.1=Z₀ p.2}
  have hWM := measurable_positiveComplexCurveExtension W sW
  have hZM := measurable_positiveComplexCurveExtension Z sZ
  have hS : MeasurableSet S := by
    change MeasurableSet ({p : ℝ × ℝ | 0 < p.2} ∩
      {p | (W₀ ∘ Prod.fst) p = (Z₀ ∘ Prod.snd) p})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_eq_fun (hWM.comp measurable_fst) (hZM.comp measurable_snd))
  have hNull : (μ.prod ν) S=0 := by
    apply (Measure.measure_prod_null hS).mpr
    apply ae_of_all
    intro p
    have hFiber : {q : ℝ | 0 < q ∧ Z₀ q=W₀ p}.Subsingleton := by
      intro q hq r hr
      have hPoints : Z ⟨q,hq.1⟩=Z ⟨r,hr.1⟩ := by
        rw [←positiveCurveExtension_of_pos Z sZ hq.1,←positiveCurveExtension_of_pos Z sZ hr.1]
        exact hq.2.trans hr.2.symm
      exact congrArg Subtype.val (hZ hPoints)
    have hSub : (Prod.mk p) ⁻¹' S ⊆ {q : ℝ | 0 < q ∧ Z₀ q=W₀ p} :=
      fun q hq => ⟨hq.1,hq.2.symm⟩
    exact measure_mono_null hSub (hFiber.countable.measure_zero ν)
  have hNot := measure_eq_zero_iff_ae_notMem.mp hNull
  have hPositive : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,0 < p.2 := Measure.quasiMeasurePreserving_snd.ae hν
  filter_upwards [hNot,hPositive] with p hp hq
  exact fun he => hp ⟨hq,he⟩

theorem dysonPhaseCycle_signed_integrable_integral_le_upper_on_product
    {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (hZ₁Phase : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x sᵦ+(q.val:ℂ))
    (hZ₂Phase : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x sₐ+(q.val:ℂ))
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂]
    [NullSingletonClass ν₁] [NullSingletonClass ν₂]
    (hμ₁ : ∀ᵐ q ∂μ₁,0 < q) (hν₁ : ∀ᵐ q ∂ν₁,0 < q)
    (hμ₂ : ∀ᵐ q ∂μ₂,0 < q) (hν₂ : ∀ᵐ q ∂ν₂,0 < q)
    (e₁ e₂ f₁ f₂ : Bool)
    (hI : Integrable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ)
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂))) :
    Integrable (dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂)
        ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ∧
      (∫ p,‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂ p‖
        ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂)) ≤
        (∫ p,‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂)) ∧
      ‖∫ p,dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂ p
        ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂)‖ ≤
        (∫ p,‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂)) := by
  have hZ₁ : Function.Injective Z₁ := by
    intro q r he
    apply Subtype.ext
    have h := congrArg (finiteDysonPhase t b x) he
    rw [hZ₁Phase,hZ₁Phase] at h
    exact Complex.ofReal_injective (add_left_cancel h)
  have hZ₂ : Function.Injective Z₂ := by
    intro q r he
    apply Subtype.ext
    have h := congrArg (finiteDysonPhase t a x) he
    rw [hZ₂Phase,hZ₂Phase] at h
    exact Complex.ofReal_injective (add_left_cancel h)
  have h11 := ae_positiveCurve_pair_ne_of_injective W₁ Z₁ sₐ sᵦ hZ₁ μ₁ ν₁ hν₁
  have h22 := ae_positiveCurve_pair_ne_of_injective W₂ Z₂ sᵦ sₐ hZ₂ μ₂ ν₂ hν₂
  have h12 := ae_positiveCurve_pair_ne_of_injective W₁ Z₂ sₐ sₐ hZ₂ μ₁ ν₂ hν₂
  have h21 := ae_positiveCurve_pair_ne_of_injective W₂ Z₁ sᵦ sᵦ hZ₁ μ₂ ν₁ hν₁
  have hFirst : ∀ᵐ p : (ℝ×ℝ)×(ℝ×ℝ) ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂),
      positiveCurveExtension W₁ sₐ p.1.1 ≠ positiveCurveExtension Z₁ sᵦ p.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae h11
  have hLast : ∀ᵐ p : (ℝ×ℝ)×(ℝ×ℝ) ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂),
      positiveCurveExtension W₂ sᵦ p.2.1 ≠ positiveCurveExtension Z₂ sₐ p.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae h22
  have hCross : ∀ᵐ p : (ℝ×ℝ)×(ℝ×ℝ) ∂(μ₁.prod ν₂).prod (μ₂.prod ν₁),
      positiveCurveExtension W₁ sₐ p.1.1 ≠ positiveCurveExtension Z₂ sₐ p.1.2 ∧
        positiveCurveExtension W₂ sᵦ p.2.1 ≠ positiveCurveExtension Z₁ sᵦ p.2.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h12).and (Measure.quasiMeasurePreserving_snd.ae h21)
  have hCrossOriginal := (measurePreserving_crossedPairEquiv μ₁ ν₁ μ₂ ν₂).quasiMeasurePreserving.ae hCross
  have hNe : ∀ᵐ p : (ℝ×ℝ)×(ℝ×ℝ) ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂),
      positiveCurveExtension W₁ sₐ p.1.1 ≠ positiveCurveExtension Z₁ sᵦ p.1.2 ∧
      positiveCurveExtension W₁ sₐ p.1.1 ≠ positiveCurveExtension Z₂ sₐ p.2.2 ∧
      positiveCurveExtension W₂ sᵦ p.2.1 ≠ positiveCurveExtension Z₁ sᵦ p.1.2 ∧
      positiveCurveExtension W₂ sᵦ p.2.1 ≠ positiveCurveExtension Z₂ sₐ p.2.2 := by
    filter_upwards [hFirst,hLast,hCrossOriginal] with p hp hq hr
    exact ⟨hp,hr.1,hr.2,hq⟩
  have hPair₁ : ∀ᵐ p : ℝ×ℝ ∂μ₁.prod ν₁,0 < p.1 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hμ₁).and (Measure.quasiMeasurePreserving_snd.ae hν₁)
  have hPair₂ : ∀ᵐ p : ℝ×ℝ ∂μ₂.prod ν₂,0 < p.1 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hμ₂).and (Measure.quasiMeasurePreserving_snd.ae hν₂)
  have hPos : ∀ᵐ p : (ℝ×ℝ)×(ℝ×ℝ) ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂),
      p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0) :=
    (Measure.quasiMeasurePreserving_fst.ae hPair₁).and (Measure.quasiMeasurePreserving_snd.ae hPair₂)
  exact integrable_and_integral_norm_dysonSignedSteepPhaseCycle_le_upper x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ
    hWU₁ hWU₂ hZU₁ hZU₂ ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) e₁ e₂ f₁ f₂ hPos hNe hI

end
end AggarwalHuang
