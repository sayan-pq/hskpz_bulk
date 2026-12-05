module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaPinned
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaBridgeTilt
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! # Exact alternating block laws and pointwise remainder densities -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem centeredFreeLogGammaStep_pair_true {θ : ℝ} (hθ : 0 < θ) :
    centeredFreeLogGammaStep θ false ∗ centeredFreeLogGammaStep θ true = freeLogGammaPair θ := by
  let ν := inverseGammaMeasure θ
  let f (x : ℝ) := Real.log (θ*x)
  let g (x : ℝ) := -Real.log (θ*x)
  let f₀ (x : ℝ) := Real.log x
  let g₀ (x : ℝ) := -Real.log x
  have inst : IsProbabilityMeasure ν := isProbabilityMeasure_inverseGammaMeasure hθ
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hf₀ : Measurable f₀ := Real.measurable_log
  have hg₀ : Measurable g₀ := Real.measurable_log.neg
  have hPair : ∀ x y : ℝ, 0 < x → 0 < y → f x+g y = f₀ x+g₀ y := by
    intro x y hx hy
    unfold f g f₀ g₀
    rw [Real.log_mul hθ.ne' hx.ne',Real.log_mul hθ.ne' hy.ne']
    ring
  have h₁ : centeredFreeLogGammaStep θ false = ν.map f := by
    rw [centeredFreeLogGammaStep_eq_inverseGamma hθ]; simp [ν,f]
  have h₂ : centeredFreeLogGammaStep θ true = ν.map g := by
    rw [centeredFreeLogGammaStep_eq_inverseGamma hθ]; simp [ν,g]
  have h₃ : (freeLogGammaStep θ).map Neg.neg = ν.map g₀ := by
    unfold freeLogGammaStep
    exact Measure.map_map measurable_neg Real.measurable_log
  rw [h₁,h₂,freeLogGammaPair,h₃]
  change (ν.map f ∗ ν.map g) = ν.map f₀ ∗ ν.map g₀
  rw [Measure.conv,Measure.conv,Measure.map_prod_map _ _ hf hg,Measure.map_prod_map _ _ hf₀ hg₀,
    Measure.map_map measurable_add (hf.prodMap hg),Measure.map_map measurable_add (hf₀.prodMap hg₀)]
  apply Measure.map_congr
  have hpos : ∀ᵐ x ∂ν, 0 < x := inverseGammaMeasure_ae_pos θ
  have hBoth : ∀ᵐ z ∂ν.prod ν, 0 < z.1 ∧ 0 < z.2 := by
    have hMeas : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
    apply (Measure.ae_prod_iff_ae_ae hMeas).2
    filter_upwards [hpos] with x hx
    exact hpos.mono fun y hy => ⟨hx,hy⟩
  filter_upwards [hBoth] with z hz
  exact hPair _ _ hz.1 hz.2

theorem centeredFreeLogGammaStep_pair {θ : ℝ} (hθ : 0 < θ) (initial : Bool) :
    centeredFreeLogGammaStep θ initial ∗ centeredFreeLogGammaStep θ (!initial) = freeLogGammaPair θ := by
  have (b : Bool) : IsProbabilityMeasure (centeredFreeLogGammaStep θ b) :=
    centeredFreeLogGammaStep_isProbabilityMeasure hθ b
  cases initial
  · exact centeredFreeLogGammaStep_pair_true hθ
  · rw [Measure.conv_comm]
    exact centeredFreeLogGammaStep_pair_true hθ

/-- Law of the sum of `n` consecutive centered alternating increments. -/
@[expose] def alternatingFreeGammaBlock (θ : ℝ) (initial : Bool) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => centeredFreeLogGammaStep θ initial ∗ alternatingFreeGammaBlock θ (!initial) n

theorem alternatingFreeGammaBlock_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) (initial : Bool) (n : ℕ) :
    IsProbabilityMeasure (alternatingFreeGammaBlock θ initial n) := by
  induction n generalizing initial with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    let _ := centeredFreeLogGammaStep_isProbabilityMeasure hθ initial
    let _ := ih (!initial)
    unfold alternatingFreeGammaBlock
    infer_instance

private theorem freeLogGammaOrientation_not (initial : Bool) (n : ℕ) :
    freeLogGammaOrientation (!initial) n = freeLogGammaOrientation initial (n+1) := by
  by_cases hn : n%2=0
  · simp [freeLogGammaOrientation,hn,show (n+1)%2 ≠ 0 by omega]
  · simp [freeLogGammaOrientation,hn,show (n+1)%2 = 0 by omega]

/-- Factorization at the last edge, with its exact time parity. -/
theorem alternatingFreeGammaBlock_succ_last {θ : ℝ} (hθ : 0 < θ) (initial : Bool) (n : ℕ) :
    alternatingFreeGammaBlock θ initial (n+1) = alternatingFreeGammaBlock θ initial n ∗
      centeredFreeLogGammaStep θ (freeLogGammaOrientation initial n) := by
  have (b : Bool) : IsProbabilityMeasure (centeredFreeLogGammaStep θ b) :=
    centeredFreeLogGammaStep_isProbabilityMeasure hθ b
  have (b : Bool) (m : ℕ) : IsProbabilityMeasure (alternatingFreeGammaBlock θ b m) :=
    alternatingFreeGammaBlock_isProbabilityMeasure hθ b m
  induction n generalizing initial with
  | zero => simp [alternatingFreeGammaBlock,freeLogGammaOrientation,Measure.dirac_zero_conv,Measure.conv_dirac_zero]
  | succ n ih =>
    rw [alternatingFreeGammaBlock,ih (!initial),←Measure.conv_assoc,freeLogGammaOrientation_not]
    rfl

theorem alternatingFreeGammaBlock_even {θ : ℝ} (hθ : 0 < θ) (initial : Bool) (m : ℕ) :
    alternatingFreeGammaBlock θ initial (2*m) = freeLogGammaPairs θ m := by
  have (b : Bool) : IsProbabilityMeasure (centeredFreeLogGammaStep θ b) :=
    centeredFreeLogGammaStep_isProbabilityMeasure hθ b
  have (b : Bool) (n : ℕ) : IsProbabilityMeasure (alternatingFreeGammaBlock θ b n) :=
    alternatingFreeGammaBlock_isProbabilityMeasure hθ b n
  induction m generalizing initial with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,alternatingFreeGammaBlock,alternatingFreeGammaBlock,
      ←Measure.conv_assoc,centeredFreeLogGammaStep_pair hθ,Bool.not_not,ih]
    rfl

theorem alternatingFreeGammaBlock_odd {θ : ℝ} (hθ : 0 < θ) (initial : Bool) (m : ℕ) :
    alternatingFreeGammaBlock θ initial (2*m+1) = freeLogGammaOddBlock θ m initial := by
  rw [alternatingFreeGammaBlock,alternatingFreeGammaBlock_even hθ]
  rfl

/-- Exact bridge remainder law for a block with at least one full pair. -/
theorem alternatingFreeGammaBlock_eq_withDensity {θ : ℝ} (hθ : 0 < θ) (initial : Bool)
    (n : ℕ) (hn : 2 ≤ n) :
    alternatingFreeGammaBlock θ initial n = volume.withDensity (fun x =>
      ENNReal.ofReal (freeLogGammaBlockDensity θ (n/2) (n%2!=0) initial x)) := by
  have hm : 0 < n/2 := by omega
  by_cases h : n%2=0
  · conv_lhs => rw [show n = 2*(n/2) by omega]
    rw [alternatingFreeGammaBlock_even hθ,freeLogGammaPairs_eq_withDensity hθ hm]
    congr 1
    funext x
    simp [freeLogGammaBlockDensity,h]
  · conv_lhs => rw [show n = 2*(n/2)+1 by omega]
    rw [alternatingFreeGammaBlock_odd hθ,freeLogGammaOddBlock_eq_withDensity hθ hm]
    congr 1
    funext x
    simp [freeLogGammaBlockDensity,show n%2=1 by omega]

/-- Product law of the ordered increments in a free alternating block. -/
@[expose] def freeGammaIncrementProduct (θ : ℝ) (initial : Bool) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => centeredFreeLogGammaStep θ (freeLogGammaOrientation initial i.val)

theorem freeGammaIncrementProduct_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) (initial : Bool) (n : ℕ) :
    IsProbabilityMeasure (freeGammaIncrementProduct θ initial n) := by
  let (i : Fin n) := centeredFreeLogGammaStep_isProbabilityMeasure hθ
    (freeLogGammaOrientation initial i.val)
  unfold freeGammaIncrementProduct
  infer_instance

/-- The sum of the actual independent centered increments has the corresponding
ordered alternating convolution law. -/
theorem map_sum_freeGammaIncrementProduct {θ : ℝ} (hθ : 0 < θ) (initial : Bool) (n : ℕ) :
    (freeGammaIncrementProduct θ initial n).map (fun x => ∑ i,x i) = alternatingFreeGammaBlock θ initial n := by
  classical
  let (initial : Bool) (n : ℕ) := freeGammaIncrementProduct_isProbabilityMeasure hθ initial n
  let (b : Bool) := centeredFreeLogGammaStep_isProbabilityMeasure hθ b
  induction n generalizing initial with
  | zero =>
    have he : (fun x : Fin 0 → ℝ => ∑ i,x i) = fun _ => (0:ℝ) := by funext x; simp
    rw [he,Measure.map_const,measure_univ,one_smul]
    rfl
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let p (x : Fin n → ℝ) := ∑ i,x i
    have hp : Measurable p := Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)
    have he : (fun x : Fin (n+1) → ℝ => ∑ i, x i) = (fun z : ℝ × (Fin n → ℝ) => z.1+p z.2) ∘ E := by
      funext x
      rw [Fin.sum_univ_succ]
      simp [E,p,MeasurableEquiv.piFinSuccAbove_apply,Fin.tail]
    have hMap : (freeGammaIncrementProduct θ initial (n+1)).map E =
        (centeredFreeLogGammaStep θ initial).prod (freeGammaIncrementProduct θ (!initial) n) := by
      unfold freeGammaIncrementProduct
      have h := (measurePreserving_piFinSuccAbove
        (fun i : Fin (n+1) => centeredFreeLogGammaStep θ (freeLogGammaOrientation initial i.val)) 0).map_eq
      convert h using 1
      congr 2
      funext i
      rw [Fin.succAbove_zero,Fin.val_succ,freeLogGammaOrientation_not]
    have hAdd : Measurable (fun z : ℝ × (Fin n → ℝ) => z.1+p z.2) :=
      measurable_fst.add (hp.comp measurable_snd)
    rw [he,←Measure.map_map hAdd E.measurable,hMap]
    change ((centeredFreeLogGammaStep θ initial).prod (freeGammaIncrementProduct θ (!initial) n)).map
      ((fun z : ℝ × ℝ => z.1+z.2) ∘ Prod.map id p) = _
    rw [←Measure.map_map measurable_add (measurable_id.prodMap hp),
      ←Measure.map_prod_map _ _ measurable_id hp,Measure.map_id,ih (!initial)]
    rfl

private theorem centeredFreeLogGammaStepDensity_eq_ofReal {θ : ℝ} (hθ : 0 < θ)
    (forward : Bool) (x : ℝ) :
    centeredFreeLogGammaStepDensity θ forward x = ENNReal.ofReal
      (freeLogGammaStepDensity θ ((if forward then -1 else 1)*x-Real.log θ)) := by
  unfold centeredFreeLogGammaStepDensity
  rw [← sub_add_cancel ((if forward then -1 else 1)*x) (Real.log θ),logInverseGammaDensity_shift_log_shape hθ]
  simp [logInverseGammaDensity,freeLogGammaStepDensity,div_eq_mul_inv,mul_comm]

/-- The remaining edge factor, integrated against all the other independent
increments, is the exact transition density at every prescribed displacement. -/
theorem lintegral_centeredFreeLogGammaStepDensity_eq_block {θ : ℝ} (hθ : 0 < θ)
    (initial : Bool) (n : ℕ) (hn : 0 < n) (d : ℝ) :
    (∫⁻ x : Fin n → ℝ, centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation initial n)
      (d-∑ i,x i) ∂freeGammaIncrementProduct θ initial n) =
      ENNReal.ofReal (freeLogGammaBlockDensity θ ((n+1)/2) ((n+1)%2!=0) initial d) := by
  let U := alternatingFreeGammaBlock θ initial n
  let b := freeLogGammaOrientation initial n
  let f (x : ℝ) := freeLogGammaStepDensity θ ((if b then -1 else 1)*x-Real.log θ)
  let g := freeLogGammaBlockDensity θ ((n+1)/2) ((n+1)%2!=0) initial
  let _ := alternatingFreeGammaBlock_isProbabilityMeasure hθ initial n
  let _ : IsProbabilityMeasure U := inferInstanceAs (IsProbabilityMeasure (alternatingFreeGammaBlock θ initial n))
  let _ := centeredFreeLogGammaStep_isProbabilityMeasure hθ b
  have hf : Continuous f := (continuous_freeLogGammaStepDensity θ).comp (by fun_prop)
  have h₀ (z : ℝ) : 0 ≤ f z := freeLogGammaStepDensity_nonneg hθ _
  have hB (z : ℝ) : ‖f z‖ ≤ Real.exp (θ*Real.log θ-θ)/Real.Gamma θ := freeLogGammaStepDensity_le hθ _
  have hg : Continuous g := by
    unfold g freeLogGammaBlockDensity
    split
    · exact continuous_freeLogGammaOddBlockDensity hθ _ _
    · exact continuous_freeLogGammaPairsDensity hθ _
  have hD : centeredFreeLogGammaStepDensity θ b = fun z => ENNReal.ofReal (f z) :=
    funext (centeredFreeLogGammaStepDensity_eq_ofReal hθ b)
  have hstep : centeredFreeLogGammaStep θ b = volume.withDensity (fun z => ENNReal.ofReal (f z)) := by
    rw [centeredFreeLogGammaStep_eq_withDensity hθ,hD]
  have hconvolution :=
    convolution_eq_withDensity_convolutionRealDensity U hf h₀ hB
  have hU : U ∗ centeredFreeLogGammaStep θ b = alternatingFreeGammaBlock θ initial (n+1) :=
    (alternatingFreeGammaBlock_succ_last hθ initial n).symm
  have hmeasEq : volume.withDensity (fun z => ENNReal.ofReal (convolutionRealDensity U f z)) =
      volume.withDensity (fun z => ENNReal.ofReal (g z)) := by
    rw [←hconvolution,←hstep,hU,alternatingFreeGammaBlock_eq_withDensity hθ initial _ (by omega)]
  have hc := continuous_convolutionRealDensity U hf hB
  have hAE := (withDensity_eq_iff_of_sigmaFinite hc.measurable.ennreal_ofReal.aemeasurable
    hg.measurable.ennreal_ofReal.aemeasurable).1 hmeasEq
  have he := Measure.eq_of_ae_eq hAE (ENNReal.continuous_ofReal.comp hc) (ENNReal.continuous_ofReal.comp hg)
  let p (x : Fin n → ℝ) := ∑ i,x i
  have hp : Measurable p := Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)
  have hf' : Measurable fun z => ENNReal.ofReal (f (d-z)) :=
    (hf.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  change (∫⁻ x, centeredFreeLogGammaStepDensity θ b (d-p x) ∂freeGammaIncrementProduct θ initial n) = _
  rw [hD,←lintegral_map hf' hp,map_sum_freeGammaIncrementProduct hθ]
  have hi : Integrable (fun z => f (d-z)) U :=
    Integrable.of_bound (hf.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable _
      (Eventually.of_forall fun z => hB (d-z))
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => h₀ (d-z))]
  exact congrFun he d

end HalfSpaceKPZ.Polymer
