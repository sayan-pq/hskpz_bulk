module

public import HalfSpaceKPZ.Polymer.KPZScaledBlockTentForceMoment

/-! # Expected occupation of reversed adjacent gaps -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Time in the central half of a bridge window when the lower curve is
at least `r` above its upper neighbor. -/
@[expose] def kpzScaledAdjacentGapOccupation (m : ℕ) (a : ℝ) (T : ℝ≥0) (r : ℝ)
    (p : ℕ → C(ℝ,ℝ)) : ℝ≥0∞ :=
  volume {s ∈ Icc ((T:ℝ)/4) (3*(T:ℝ)/4) | r ≤ p (m+1) (a+s)-p m (a+s)}

theorem measurable_kpzScaledAdjacentGapOccupation (m : ℕ) (a : ℝ) (T : ℝ≥0) (r : ℝ) :
    Measurable (kpzScaledAdjacentGapOccupation m a T r) := by
  let P := ℕ → C(ℝ,ℝ)
  let A : Set (P × ℝ) := {z | z.2 ∈ Icc ((T:ℝ)/4) (3*(T:ℝ)/4) ∧
    r ≤ z.1 (m+1) (a+z.2)-z.1 m (a+z.2)}
  have mEval (i : ℕ) : Measurable (fun z : P × ℝ ↦ z.1 i (a+z.2)) :=
    continuous_eval.measurable.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      (measurable_snd.const_add a))
  have mA : MeasurableSet A := (measurable_snd measurableSet_Icc).inter
    (measurableSet_le measurable_const ((mEval _).sub (mEval _)))
  have E (p : P) : kpzScaledAdjacentGapOccupation m a T r p =
      ∫⁻ s, A.indicator (1:P × ℝ → ℝ≥0∞) (p,s) := by
    let S := Prod.mk p ⁻¹' A
    have e : ∀ s, A.indicator (1:P × ℝ → ℝ≥0∞) (p,s) = S.indicator (1:ℝ → ℝ≥0∞) s := by
      intro s
      by_cases h : s ∈ S
      · rw [indicator_of_mem h,indicator_of_mem (show (p,s) ∈ A from h)]
        rfl
      · rw [indicator_of_notMem h,indicator_of_notMem (show (p,s) ∉ A from h)]
    simp_rw [e]
    exact (lintegral_indicator_one (measurable_prodMk_left mA)).symm
  rw [show kpzScaledAdjacentGapOccupation m a T r = _ from funext E]
  exact (measurable_const.indicator mA).lintegral_prod_right'

/-- The central occupation pays this factor in the capped derivative-scale
tent force. -/
@[expose] def kpzScaledAdjacentGapOccupationFactor (c : ℝ≥0) (r : ℝ) : ℝ :=
  (1-exp (-√2))*(c:ℝ)^3*exp ((c:ℝ)*r)

theorem kpzScaledAdjacentGapOccupationFactor_pos {c : ℝ≥0} (hc : 0 < c) (r : ℝ) :
    0 < kpzScaledAdjacentGapOccupationFactor c r := by
  have h : 0 < 1-exp (-√2) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (sqrt_pos.mpr two_pos)))
  have hc' : (0:ℝ) < c := hc
  exact mul_pos (mul_pos h (pow_pos hc' 3)) (exp_pos _)

/-- A deterministic gap occupation bound from the full-window tent force. -/
theorem ofReal_mul_kpzScaledAdjacentGapOccupation_le_tentForce
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (r : ℝ) (p : ℕ → C(ℝ,ℝ)) :
    ENNReal.ofReal (kpzScaledAdjacentGapOccupationFactor c r) *
      kpzScaledAdjacentGapOccupation m a T r p ≤
        ENNReal.ofReal (kpzScaledAdjacentTentForce m a T c p) := by
  let G (s : ℝ) := p (m+1) (a+s)-p m (a+s)
  let θ (s : ℝ) := brownianBridgeMidpointTent T s.toNNReal
  let F (s : ℝ) := (1-exp (-√2))*((c:ℝ)*(θ s*scaledPrefactorExponentialBridgeHamiltonian 2 c (G s)))
  let J := Icc ((T:ℝ)/4) (3*(T:ℝ)/4)
  let S := {s ∈ J | r ≤ G s}
  let β := kpzScaledAdjacentGapOccupationFactor c r
  have cG : Continuous G := by unfold G; fun_prop
  have cθ : Continuous θ := (brownianBridgeMidpointTent T).continuous.comp continuous_real_toNNReal
  have cF : Continuous F := by unfold F; fun_prop
  have mS : MeasurableSet S := measurableSet_Icc.inter (measurableSet_le measurable_const cG.measurable)
  have hSub : S ⊆ Icc (0:ℝ) (T:ℝ) := by
    intro s hs
    have ht : 0 ≤ (T:ℝ) := T.property
    exact ⟨by linarith only [hs.1.1,ht],by linarith only [hs.1.2,ht]⟩
  have hQ : 0 ≤ 1-exp (-√2) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _)))
  have hF (s : ℝ) : 0 ≤ F s := mul_nonneg hQ (mul_nonneg c.coe_nonneg
    (mul_nonneg (brownianBridgeMidpointTent_nonneg hT _)
      (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _ _)))
  have hβ : 0 ≤ β := mul_nonneg (mul_nonneg hQ (pow_nonneg c.coe_nonneg _)) (exp_nonneg _)
  have hSmall (s : ℝ) (hs : s ∈ S) : β ≤ F s := by
    have hs₀ : 0 ≤ s := (hSub hs).1
    have hθ := brownianBridgeMidpointTent_ge_half hT (t := s.toNNReal)
      (by rw [Real.coe_toNNReal _ hs₀]; exact hs.1.1) (by rw [Real.coe_toNNReal _ hs₀]; exact hs.1.2)
    have hE : exp ((c:ℝ)*r) ≤ exp ((c:ℝ)*G s) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2 c.coe_nonneg)
    have hT' : exp ((c:ℝ)*r) ≤ (2*θ s)*exp ((c:ℝ)*G s) :=
      hE.trans (le_mul_of_one_le_left (exp_nonneg _) (by change 1 ≤ 2*brownianBridgeMidpointTent T s.toNNReal; linarith))
    have h := mul_le_mul_of_nonneg_left hT' (mul_nonneg hQ (pow_nonneg c.coe_nonneg 3))
    change β ≤ (1-exp (-√2))*((c:ℝ)*(θ s*(2*((c:ℝ)^2*exp ((c:ℝ)*G s)))))
    convert h using 1 <;> first | rfl | ring
  have hMeasure : volume S ≠ ∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hSub)
  have hInt : β*(volume.real S) ≤ kpzScaledAdjacentTentForce m a T c p := by
    calc
      _ = ∫ s in S, β := by simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]
      _ ≤ ∫ s in S, F s :=
        setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set hSub)
          (cF.integrableOn_Icc.mono_set hSub) mS hSmall
      _ ≤ ∫ s in Icc (0:ℝ) (T:ℝ), F s :=
        setIntegral_mono_set cF.integrableOn_Icc (ae_of_all _ hF) (Eventually.of_forall hSub)
      _ = _ := by unfold F kpzScaledAdjacentTentForce; rw [integral_const_mul,integral_const_mul]
  have h := ENNReal.ofReal_le_ofReal hInt
  rw [ENNReal.ofReal_mul hβ,Measure.real,ENNReal.ofReal_toReal hMeasure] at h
  exact h

/-- Expected reversed-gap occupation on the three-pin cap. The factor grows
exponentially when the required reversal is positive. -/
theorem lintegral_kpzScaledAdjacentGapOccupation_cap_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (c : ℝ≥0) (hc : 1 ≤ c) {M : ℝ} (hM : 0 ≤ M) (r : ℝ)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT c)) :
    let v := (T/4)/((m:ℝ≥0)+1)
    let A := 2*M/(√2)
    let K := (A+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / (gaussianReal 0 v).real (Icc (A+1) (A+2))
    (∫⁻ p in kpzScaledTentForceCap m a T M (gaussianVectorMean m),
      kpzScaledAdjacentGapOccupation m a T r p ∂μ.toMeasure) ≤
      ENNReal.ofReal (exp K-1+exp K*C) / ENNReal.ofReal (kpzScaledAdjacentGapOccupationFactor c r) := by
  intro v A K C
  have hβ : 0 < kpzScaledAdjacentGapOccupationFactor c r :=
    kpzScaledAdjacentGapOccupationFactor_pos (zero_lt_one.trans_le hc) r
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hβ).ne') (Or.inl ENNReal.ofReal_ne_top)).2
  rw [mul_comm,← lintegral_const_mul _ (measurable_kpzScaledAdjacentGapOccupation m a T r)]
  exact (lintegral_mono (ofReal_mul_kpzScaledAdjacentGapOccupation_le_tentForce m a hT c r)).trans
    (lintegral_kpzScaledBlockTentForce_cap_le μ m a hT c hc hM hGibbs)

/-- Under gap stationarity, integrating the occupation over a window counts
the same one-point gap event at every spatial location. -/
theorem lintegral_kpzScaledAdjacentGapOccupation_eq_stationary
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (a : ℝ) (T : ℝ≥0) (r : ℝ)
    (hStat : ∀ x : ℝ, μ.toMeasure {p | r ≤ p (m+1) x-p m x} =
      μ.toMeasure {p | r ≤ p (m+1) 0-p m 0}) :
    (∫⁻ p, kpzScaledAdjacentGapOccupation m a T r p ∂μ.toMeasure) =
      μ.toMeasure {p | r ≤ p (m+1) 0-p m 0} * volume (Icc ((T:ℝ)/4) (3*(T:ℝ)/4)) := by
  let X := ℕ → C(ℝ,ℝ)
  let J := Icc ((T:ℝ)/4) (3*(T:ℝ)/4)
  let A : Set (X × ℝ) := {z | r ≤ z.1 (m+1) (a+z.2)-z.1 m (a+z.2)}
  let Ψ (p : X) (s : ℝ) := A.indicator (1:X × ℝ → ℝ≥0∞) (p,s)
  have mEval (i : ℕ) : Measurable (fun z : X × ℝ ↦ z.1 i (a+z.2)) :=
    continuous_eval.measurable.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      (measurable_snd.const_add a))
  have mA : MeasurableSet A := measurableSet_le measurable_const ((mEval _).sub (mEval _))
  have mΨ : Measurable (Function.uncurry Ψ) := measurable_const.indicator mA
  have hL (p : X) : kpzScaledAdjacentGapOccupation m a T r p = ∫⁻ s in J, Ψ p s := by
    let B : Set ℝ := Prod.mk p ⁻¹' A
    have e (s : ℝ) : Ψ p s = B.indicator (1:ℝ → ℝ≥0∞) s := by
      by_cases h : s ∈ B
      · rw [show Ψ p s = _ from indicator_of_mem (show (p,s) ∈ A from h) _,indicator_of_mem h]
        rfl
      · rw [show Ψ p s = _ from indicator_of_notMem (show (p,s) ∉ A from h) _,indicator_of_notMem h]
    simp_rw [e]
    rw [lintegral_indicator_one (measurable_prodMk_left mA),
      Measure.restrict_apply (measurable_prodMk_left mA),inter_comm]
    rfl
  have hY (s : ℝ) : (∫⁻ p, Ψ p s ∂μ.toMeasure) = μ.toMeasure {p | r ≤ p (m+1) 0-p m 0} := by
    let B : Set X := {p | r ≤ p (m+1) (a+s)-p m (a+s)}
    have mB : MeasurableSet B := measurableSet_le measurable_const
      (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (m+1))).sub
        ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply m)))
    have e (p : X) : Ψ p s = B.indicator (1:X → ℝ≥0∞) p := by
      by_cases h : p ∈ B
      · rw [show Ψ p s = _ from indicator_of_mem (show (p,s) ∈ A from h) _,indicator_of_mem h]
        rfl
      · rw [show Ψ p s = _ from indicator_of_notMem (show (p,s) ∉ A from h) _,indicator_of_notMem h]
    simp_rw [e]
    rw [lintegral_indicator_one mB]
    exact hStat (a+s)
  simp_rw [hL]
  rw [lintegral_lintegral_swap mΨ.aemeasurable]
  change (∫⁻ s in J, ∫⁻ p, Ψ p s ∂μ.toMeasure) = _
  simp_rw [hY]
  rw [setLIntegral_const]

/-- Unit-strength central observation bounds the stationary one-point gap
by the capped force moment and the probability of leaving the cap. -/
theorem measure_kpzScaledAdjacentGap_ge_le_of_stationary
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (c : ℝ≥0) (hc : 1 ≤ c)
    {M : ℝ} (hM : 0 ≤ M) (r : ℝ)
    (hStat : ∀ x : ℝ, μ.toMeasure {p | r ≤ p (m+1) x-p m x} =
      μ.toMeasure {p | r ≤ p (m+1) 0-p m 0})
    (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 (-1) (2:ℝ≥0)
      let I := oySpatialTopBlockWindow m (-1) (2:ℝ≥0)
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 (-1) (by norm_num : 0 < (2:ℝ≥0)) c)) :
    let v := ((2:ℝ≥0)/4)/((m:ℝ≥0)+1)
    let A := 2*M/(√2)
    let K := (A+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / (gaussianReal 0 v).real (Icc (A+1) (A+2))
    μ.toMeasure {p | r ≤ p (m+1) 0-p m 0} ≤
      μ.toMeasure (kpzScaledTentForceCap m (-1) 2 M (gaussianVectorMean m))ᶜ+
        ENNReal.ofReal (exp K-1+exp K*C) / ENNReal.ofReal (kpzScaledAdjacentGapOccupationFactor c r) := by
  intro v A K C
  let S := kpzScaledTentForceCap m (-1) 2 M (gaussianVectorMean m)
  let O := kpzScaledAdjacentGapOccupation m (-1) 2 r
  have mS : MeasurableSet S := measurableSet_kpzScaledTentForceCap m _ _ _ _ (continuous_gaussianVectorMean m)
  have hO (p : ℕ → C(ℝ,ℝ)) : O p ≤ 1 := by
    refine (measure_mono (show {s ∈ Icc (((2:ℝ≥0):ℝ)/4) (3*((2:ℝ≥0):ℝ)/4) |
      r ≤ p (m+1) (-1+s)-p m (-1+s)} ⊆ Icc (1/2:ℝ) (3/2) from ?_)).trans_eq ?_
    · intro s hs
      constructor
      · have e := hs.1.1
        norm_num at e
        exact e
      · have e := hs.1.2
        norm_num at e ⊢
        exact e
    · rw [Real.volume_Icc]
      norm_num
  have e : ∫⁻ p, O p ∂μ.toMeasure = μ.toMeasure {p | r ≤ p (m+1) 0-p m 0} := by
    rw [lintegral_kpzScaledAdjacentGapOccupation_eq_stationary μ m (-1) 2 r hStat,
      Real.volume_Icc]
    norm_num
  rw [← e,← lintegral_add_compl O mS,add_comm]
  apply add_le_add
  · exact (lintegral_mono hO).trans_eq (by rw [lintegral_const,Measure.restrict_apply_univ,one_mul])
  · exact lintegral_kpzScaledAdjacentGapOccupation_cap_le μ m (-1) (by norm_num) c hc hM r hGibbs

end HalfSpaceKPZ.Polymer
