module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation
public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeContinuity
import HalfSpaceKPZ.Polymer.CompactLaplacePrinciple
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Pointwise soft-to-hard bridge weight convergence -/

noncomputable section
public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

private theorem tendsto_scaledExponentialInteraction_of_max {ι : Type*} {p : Filter ι}
    {T : ℝ≥0} (hT : 0 < T) {κ : ℝ} (hκ : 0 < κ) {c : ι → ℝ≥0} (hc : Tendsto (fun i ↦ (c i:ℝ)) p atTop)
    {f g : ι → C(ℝ≥0,ℝ)} {f₀ g₀ : C(ℝ≥0,ℝ)}
    (hf : Tendsto f p (𝓝 f₀)) (hg : Tendsto g p (𝓝 g₀)) :
    ∃ M : ℝ, (∃ z ≤ T, M = g₀ z-f₀ z) ∧ (∀ z ≤ T, g₀ z-f₀ z ≤ M) ∧
      (M < 0 → Tendsto (fun i ↦ bridgeSoftWeight T (scaledPrefactorExponentialBridgeHamiltonian κ (c i)) (g i) (f i)) p (𝓝 1)) ∧
      (0 < M → Tendsto (fun i ↦ bridgeSoftWeight T (scaledPrefactorExponentialBridgeHamiltonian κ (c i)) (g i) (f i)) p (𝓝 0)) := by
  let a : C(ℝ,ℝ≥0) := ⟨Real.toNNReal, continuous_real_toNNReal⟩
  let F (i : ι) : C(ℝ,ℝ) := (g i-f i).comp a
  let F₀ : C(ℝ,ℝ) := (g₀-f₀).comp a
  let K := Icc (0:ℝ) (T:ℝ)
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hF : Tendsto F p (𝓝 F₀) := (ContinuousMap.continuous_precomp a).continuousAt.tendsto.comp (hg.sub hf)
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hF K isCompact_Icc
  obtain ⟨z,hz,hzmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT'.le) F₀.continuous.continuousOn
  have hz' : z.toNNReal ≤ T := by
    change (z.toNNReal:ℝ) ≤ T
    rw [Real.coe_toNNReal _ hz.1]
    exact hz.2
  let M := F₀ z
  let E (i : ι) := Polymer.compactLaplaceValue (c i:ℝ) 0 (T:ℝ) (F i)
  have hE : Tendsto E p (𝓝 M) := Polymer.tendsto_compactLaplaceValue hT' hc
    (Eventually.of_forall fun i ↦ (F i).continuous.continuousOn) F₀.continuous.continuousOn hU hz hzmax
  have hExp (i : ι) : 0 < (∫ x in K, exp ((c i:ℝ)*F i x)) := by
    have hInt : IntegrableOn (fun x ↦ exp ((c i:ℝ)*F i x)) K :=
      (continuous_exp.comp ((F i).continuous.const_mul _)).integrableOn_Icc
    apply (integral_pos_iff_support_of_nonneg (fun x ↦ (exp_pos _).le) hInt).mpr
    rw [show Function.support (fun x ↦ exp ((c i:ℝ)*F i x)) = univ from
      eq_univ_of_forall fun x ↦ (exp_pos _).ne',Measure.restrict_apply_univ]
    rw [Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_pos.mpr hT'
  have hEnergy : ∀ᶠ i in p, 0 < (c i:ℝ) ∧
      (∫ x in K, scaledPrefactorExponentialBridgeHamiltonian κ (c i) (F i x)) =
        κ*((c i:ℝ)^2*exp ((c i:ℝ)*E i)) := by
    filter_upwards [hc.eventually (eventually_gt_atTop (0:ℝ))] with i hi
    refine ⟨hi,?_⟩
    change (∫ x in K, κ*((c i:ℝ)^2*exp ((c i:ℝ)*F i x))) = _
    unfold E Polymer.compactLaplaceValue
    rw [integral_const_mul,integral_const_mul,mul_div_cancel₀ _ hi.ne',exp_log (hExp i)]
  refine ⟨M,⟨z.toNNReal,hz',rfl⟩,?_,?_,?_⟩
  · intro u hu
    have h := hzmax (show (u:ℝ) ∈ K from ⟨u.property,by exact_mod_cast hu⟩)
    change F₀ (u:ℝ) ≤ F₀ z at h
    simpa only [F₀,M,ContinuousMap.comp_apply,sub_apply,a,ContinuousMap.coe_mk,
      Real.toNNReal_coe] using h
  · intro hM
    let d := -M/2
    have hd : 0 < d := by unfold d; linarith
    have hUpper : Tendsto (fun i ↦ κ*((c i:ℝ)^2*exp (-(c i:ℝ)*d))) p (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 d hd).comp hc
      simpa only [Function.comp_def, rpow_two, mul_comm (-d), mul_neg, neg_mul,mul_zero] using h.const_mul κ
    have hInt : Tendsto (fun i ↦ ∫ x in K, scaledPrefactorExponentialBridgeHamiltonian κ (c i) (F i x)) p (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun i ↦ integral_nonneg fun x ↦
        scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _ _) ?_ hUpper
      filter_upwards [hEnergy,hE.eventually_le_const (show M < -d by unfold d; linarith)] with i hi hEi
      rw [hi.2]
      apply mul_le_mul_of_nonneg_left _ hκ.le
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply exp_le_exp.mpr
      rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left hEi hi.1.le
    change Tendsto (fun i ↦ exp (-(∫ x in K, scaledPrefactorExponentialBridgeHamiltonian κ (c i) (F i x)))) p (𝓝 1)
    simpa only [Function.comp_def,neg_zero,exp_zero] using continuous_exp.continuousAt.tendsto.comp hInt.neg
  · intro hM
    let d := M/2
    have hd : 0 < d := by unfold d; positivity
    have hLower : Tendsto (fun i ↦ κ*exp ((c i:ℝ)*d)) p atTop :=
      (tendsto_exp_atTop.comp ((tendsto_mul_const_atTop_of_pos hd).mpr hc)).const_mul_atTop hκ
    have hInt : Tendsto (fun i ↦ ∫ x in K, scaledPrefactorExponentialBridgeHamiltonian κ (c i) (F i x)) p atTop := by
      refine tendsto_atTop_mono' _ ?_ hLower
      filter_upwards [hEnergy,hE.eventually_const_le (show d < M by unfold d; linarith),
        hc.eventually (eventually_ge_atTop (1:ℝ))] with i hi hEi hci
      rw [hi.2]
      apply mul_le_mul_of_nonneg_left _ hκ.le
      refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hEi hi.1.le)).trans ?_
      exact le_mul_of_one_le_left (exp_nonneg _) (one_le_pow₀ hci)
    change Tendsto (fun i ↦ exp (-(∫ x in K, scaledPrefactorExponentialBridgeHamiltonian κ (c i) (F i x)))) p (𝓝 0)
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hInt)

theorem tendsto_brownianSoftBridgeInteraction_one_of_strict {ι : Type*} {p : Filter ι}
    {T : ℝ≥0} (hT : 0 < T) {κ : ℝ} (hκ : 0 < κ) {c : ι → ℝ≥0} (hc : Tendsto (fun i ↦ (c i:ℝ)) p atTop)
    {f g : ι → C(ℝ≥0,ℝ)} {f₀ g₀ : C(ℝ≥0,ℝ)}
    (hf : Tendsto f p (𝓝 f₀)) (hg : Tendsto g p (𝓝 g₀)) (h : ∀ t ≤ T, g₀ t < f₀ t) :
    Tendsto (fun i ↦ brownianSoftBridgeInteraction T (scaledPrefactorExponentialBridgeHamiltonian κ (c i)) (f i) (g i)) p (𝓝 1) := by
  obtain ⟨M,⟨z,hz,rfl⟩,_,hOne,_⟩ := tendsto_scaledExponentialInteraction_of_max hT hκ hc hf hg
  simpa only [Function.comp_def,brownianSoftBridgeInteraction,ENNReal.ofReal_one] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hOne (sub_neg.mpr (h z hz)))

theorem tendsto_brownianSoftBridgeInteraction_zero_of_crossing {ι : Type*} {p : Filter ι}
    {T : ℝ≥0} (hT : 0 < T) {κ : ℝ} (hκ : 0 < κ) {c : ι → ℝ≥0} (hc : Tendsto (fun i ↦ (c i:ℝ)) p atTop)
    {f g : ι → C(ℝ≥0,ℝ)} {f₀ g₀ : C(ℝ≥0,ℝ)}
    (hf : Tendsto f p (𝓝 f₀)) (hg : Tendsto g p (𝓝 g₀)) (h : ∃ t ≤ T, f₀ t < g₀ t) :
    Tendsto (fun i ↦ brownianSoftBridgeInteraction T (scaledPrefactorExponentialBridgeHamiltonian κ (c i)) (f i) (g i)) p (𝓝 0) := by
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨M,_,hM,_,hZero⟩ := tendsto_scaledExponentialInteraction_of_max hT hκ hc hf hg
  simpa only [Function.comp_def,brownianSoftBridgeInteraction,ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hZero ((sub_pos.mpr hz').trans_le (hM z hz)))

/-- Avoidance of the nearest lower barrier and all interior adjacent lines
is enough for, and is implied by, the strict Brownian band event. -/
theorem brownianBridgeBandEvent_oneLower_iff {m : ℕ} (T : ℝ≥0) (lower : C(ℝ≥0,ℝ))
    (f : BrownianBridgeFamily (m+1)) :
    f ∈ brownianBridgeBandEvent T (fun _ : Fin 1 ↦ lower) (Fin.elim0 : BrownianBridgeFamily 0) ↔
      (∀ (j : Fin m) t, t ≤ T → f j.succ t < f j.castSucc t) ∧
      (∀ t ≤ T, lower t < f (Fin.last m) t) := by
  constructor
  · intro h
    exact ⟨fun j t ht ↦ h.1 _ _ j.castSucc_lt_succ t ht,fun t ht ↦ h.2.1 _ 0 t ht⟩
  · rintro ⟨hA,hL⟩
    have h (t : ℝ≥0) (ht : t ≤ T) : StrictAnti (fun j ↦ f j t) :=
      Fin.strictAnti_iff_succ_lt.mpr fun j ↦ hA j t ht
    exact ⟨fun i j hij t ht ↦ h t ht hij,fun i _ t ht ↦ (hL t ht).trans_le ((h t ht).antitone (Fin.le_last i)),
      fun _ j ↦ Fin.elim0 j⟩

theorem brownianBridgeWeakBandEvent_oneLower_iff {m : ℕ} (T : ℝ≥0) (lower : C(ℝ≥0,ℝ))
    (f : BrownianBridgeFamily (m+1)) :
    f ∈ brownianBridgeWeakBandEvent T (fun _ : Fin 1 ↦ lower) (Fin.elim0 : BrownianBridgeFamily 0) ↔
      (∀ (j : Fin m) t, t ≤ T → f j.succ t ≤ f j.castSucc t) ∧
      (∀ t ≤ T, lower t ≤ f (Fin.last m) t) := by
  constructor
  · intro h
    exact ⟨fun j t ht ↦ h.1 _ _ j.castSucc_lt_succ t ht,fun t ht ↦ h.2.1 _ 0 t ht⟩
  · rintro ⟨hA,hL⟩
    have h (t : ℝ≥0) (ht : t ≤ T) : Antitone (fun j ↦ f j t) :=
      Fin.antitone_iff_succ_le.mpr fun j ↦ hA j t ht
    exact ⟨fun i j hij t ht ↦ h t ht hij.le,fun i _ t ht ↦ (hL t ht).trans (h t ht (Fin.le_last i)),
      fun _ j ↦ Fin.elim0 j⟩

/-- Away from weak-only contacts, the moving soft top-block weight tends
to the hard acceptance indicator. -/
theorem tendsto_brownianSoftBridgeTopBlockWeight_hard {ι : Type*} {p : Filter ι} {m : ℕ}
    {T : ℝ≥0} (hT : 0 < T) {κ : ℝ} (hκ : 0 < κ) {c : ι → ℝ≥0} (hc : Tendsto (fun i ↦ (c i:ℝ)) p atTop)
    {f : ι → BrownianBridgeFamily (m+1)} {f₀ : BrownianBridgeFamily (m+1)}
    {lower : ι → C(ℝ≥0,ℝ)} {lower₀ : C(ℝ≥0,ℝ)}
    (hf : Tendsto f p (𝓝 f₀)) (hL : Tendsto lower p (𝓝 lower₀))
    (hReg : f₀ ∈ brownianBridgeWeakBandEvent T (fun _ : Fin 1 ↦ lower₀) (Fin.elim0 : BrownianBridgeFamily 0) →
      f₀ ∈ brownianBridgeBandEvent T (fun _ : Fin 1 ↦ lower₀) (Fin.elim0 : BrownianBridgeFamily 0)) :
    Tendsto (fun i ↦ brownianSoftBridgeTopBlockWeight (m := m) (l := 0) T
      (scaledPrefactorExponentialBridgeHamiltonian κ (c i)) (fun _ ↦ lower i,f i)) p
      (𝓝 ((brownianBridgeBandEvent T (fun _ : Fin 1 ↦ lower₀) (Fin.elim0 : BrownianBridgeFamily 0)).indicator 1 f₀)) := by
  classical
  let V := brownianBridgeBandEvent (n := m+1) T (fun _ : Fin 1 ↦ lower₀) (Fin.elim0 : BrownianBridgeFamily 0)
  let A (i : ι) (j : Fin m) := brownianSoftBridgeInteraction T (scaledPrefactorExponentialBridgeHamiltonian κ (c i))
    (f i j.castSucc) (f i j.succ)
  let L (i : ι) := brownianSoftBridgeInteraction T (scaledPrefactorExponentialBridgeHamiltonian κ (c i))
    (f i (Fin.last m)) (lower i)
  change Tendsto (fun i ↦ (∏ j : Fin m, A i j)*L i) p (𝓝 (V.indicator 1 f₀))
  have hA₁ (i : ι) (j : Fin m) : A i j ≤ 1 := brownianSoftBridgeInteraction_le_one _ _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _) _ _
  have hL₁ (i : ι) : L i ≤ 1 := brownianSoftBridgeInteraction_le_one _ _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _) _ _
  have hEval (j : Fin (m+1)) := tendsto_pi_nhds.mp hf j
  by_cases hV : f₀ ∈ V
  · have hS := (brownianBridgeBandEvent_oneLower_iff T lower₀ f₀).mp hV
    have hA (j : Fin m) : Tendsto (fun i ↦ A i j) p (𝓝 1) :=
      tendsto_brownianSoftBridgeInteraction_one_of_strict hT hκ hc (hEval j.castSucc) (hEval j.succ) (hS.1 j)
    have hP : Tendsto (fun i ↦ ∏ j : Fin m, A i j) p (𝓝 1) := by
      simpa only [Finset.prod_const_one] using ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
        (fun j _ ↦ hA j) (fun _ _ ↦ ENNReal.one_ne_top)
    have hB : Tendsto L p (𝓝 1) :=
      tendsto_brownianSoftBridgeInteraction_one_of_strict hT hκ hc (hEval (Fin.last m)) hL hS.2
    rw [indicator_of_mem hV]
    simpa only [mul_one,Pi.one_apply] using ENNReal.Tendsto.mul hP (Or.inl one_ne_zero) hB (Or.inl one_ne_zero)
  · rw [indicator_of_notMem hV]
    have hW : ¬ f₀ ∈ brownianBridgeWeakBandEvent T (fun _ : Fin 1 ↦ lower₀)
        (Fin.elim0 : BrownianBridgeFamily 0) := fun h ↦ hV (hReg h)
    rw [brownianBridgeWeakBandEvent_oneLower_iff] at hW
    by_cases hA : ∀ (j : Fin m) t, t ≤ T → f₀ j.succ t ≤ f₀ j.castSucc t
    · have hCross : ¬ ∀ t ≤ T, lower₀ t ≤ f₀ (Fin.last m) t := fun hh ↦ hW ⟨hA,hh⟩
      push Not at hCross
      have hZ : Tendsto L p (𝓝 0) :=
        tendsto_brownianSoftBridgeInteraction_zero_of_crossing hT hκ hc (hEval (Fin.last m)) hL hCross
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ (fun _ ↦ zero_le)
        (fun i ↦ mul_le_of_le_one_left' (Finset.prod_le_one fun j _ ↦ hA₁ i j))
    · push Not at hA
      obtain ⟨j,t,ht,hCross⟩ := hA
      have hZ : Tendsto (fun i ↦ A i j) p (𝓝 0) :=
        tendsto_brownianSoftBridgeInteraction_zero_of_crossing hT hκ hc (hEval j.castSucc) (hEval j.succ)
          ⟨t,ht,hCross⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ (fun _ ↦ zero_le) (fun i ↦ ?_)
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),mul_comm _ (A i j),mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' (Finset.prod_le_one fun k _ ↦ hA₁ i k) (hL₁ i))

end HalfSpaceKPZ
