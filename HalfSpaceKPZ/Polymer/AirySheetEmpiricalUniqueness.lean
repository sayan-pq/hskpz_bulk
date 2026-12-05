module

public import HalfSpaceKPZ.Polymer.AirySheetLawUniqueness
public import HalfSpaceKPZ.Polymer.AiryTopLineEmpirical
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Airy-sheet uniqueness from its stationary empirical threshold laws -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace HalfSpaceKPZ.Polymer

/-- The stationary top line obtained by restoring the quadratic term. -/
@[expose] def stationaryTopLineOfParabolicEnsemble (f : ℕ → C(ℝ,ℝ)) (y : ℝ) : ℝ := f 0 y+y^2

/-- The stationary row obtained by restoring its quadratic centering. -/
@[expose] def stationaryAirySheetRow (x : ℝ) (A : C(ℝ × ℝ,ℝ)) (y : ℝ) : ℝ :=
  A (x,x+y)+y^2

private theorem measurable_stationaryAirySheetRow (x : ℝ) : Measurable (stationaryAirySheetRow x) :=
  Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).add_const _

/-- Diagonal stationarity and the top-row identity give the full
stationary Airy top-line law on every row of a coupled sheet. -/
theorem map_stationaryAirySheetRow_eq_topLineLaw {ν : Measure (ℕ → C(ℝ,ℝ))}
    {σ : Measure C(ℝ × ℝ,ℝ)} (hσ : IsParabolicAirySheetLawRelativeTo ν σ)
    (hTop : ν.map stationaryTopLineOfParabolicEnsemble = airyTopLineProcessLaw) (x : ℝ) :
    σ.map (stationaryAirySheetRow x) = airyTopLineProcessLaw := by
  obtain ⟨hShift,π,hEnsemble,hSheet,hΓ⟩ := hσ
  have hShiftRow : stationaryAirySheetRow x = stationaryAirySheetRow 0 ∘ airySheetDiagonalShift x := by
    funext A y
    simp only [stationaryAirySheetRow,airySheetDiagonalShift,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      Function.comp_apply,add_zero,zero_add]
  rw [hShiftRow,← Measure.map_map (measurable_stationaryAirySheetRow 0)
    (continuous_airySheetDiagonalShift x).measurable,hShift x,← hSheet,
    Measure.map_map (measurable_stationaryAirySheetRow 0) measurable_snd,← hTop,← hEnsemble]
  have mTop : Measurable stationaryTopLineOfParabolicEnsemble :=
    Measurable.of_eval fun y ↦
      ((ContinuousMap.measurable_eval (Y := ℝ) y).comp
        (measurable_pi_apply (0:ℕ) : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f 0))).add_const _
  rw [Measure.map_map mTop measurable_fst]
  apply Measure.map_congr
  filter_upwards [hΓ] with p hp
  funext y
  simpa only [Function.comp_apply,stationaryAirySheetRow,stationaryTopLineOfParabolicEnsemble,zero_add] using
    congrArg (·+y^2) (hp.1 y)

@[expose] noncomputable def airySheetEmpiricalDeviation
    (x b : ℝ) (n : ℕ) (A : C(ℝ × ℝ,ℝ)) : ℝ :=
  (∑ j ∈ Finset.range n, (airyTopLineBelowIndicator b j (stationaryAirySheetRow x A)-
    cdf gueTracyWidomMeasure b))/(n:ℝ)

private theorem measurable_airyTopLineBelowIndicator (b : ℝ) (j : ℕ) :
    Measurable (airyTopLineBelowIndicator b j) :=
  measurable_const.indicator (measurableSet_le (measurable_pi_apply (j:ℝ)) measurable_const)

private theorem measurable_airySheetEmpiricalDeviation (x b : ℝ) (n : ℕ) :
    Measurable (airySheetEmpiricalDeviation x b n) :=
  (Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_airyTopLineBelowIndicator b j).comp (measurable_stationaryAirySheetRow x)).sub_const _).div_const _

private theorem abs_airyTopLineBelowIndicator_sub_cdf_le_one (b : ℝ) (j : ℕ) (f : ℝ → ℝ) :
    |airyTopLineBelowIndicator b j f-cdf gueTracyWidomMeasure b| ≤ 1 := by
  let p := cdf gueTracyWidomMeasure b
  have hp₀ : 0 ≤ p := cdf_nonneg _ _
  have hp₁ : p ≤ 1 := cdf_le_one _ _
  by_cases hf : f ∈ airyTopLineBelow (j:ℝ) b
  · change |(airyTopLineBelow (j:ℝ) b).indicator (fun _ ↦ (1:ℝ)) f-p| ≤ 1
    rw [indicator_of_mem hf,abs_of_nonneg (sub_nonneg.mpr hp₁)]
    linarith
  · change |(airyTopLineBelow (j:ℝ) b).indicator (fun _ ↦ (1:ℝ)) f-p| ≤ 1
    rw [indicator_of_notMem hf,zero_sub,abs_neg,abs_of_nonneg hp₀]
    exact hp₁

private theorem abs_airySheetEmpiricalDeviation_le_one (x b : ℝ) (n : ℕ) (A : C(ℝ × ℝ,ℝ)) :
    |airySheetEmpiricalDeviation x b n A| ≤ 1 := by
  by_cases hN : n = 0
  · simp [hN,airySheetEmpiricalDeviation]
  unfold airySheetEmpiricalDeviation
  rw [abs_div,show |(n:ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg n),div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
    (Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) ↦
      abs_airyTopLineBelowIndicator_sub_cdf_le_one b j (stationaryAirySheetRow x A))

/-- Every row of a candidate sheet has mean-square concentration of
its empirical CDF at any fixed threshold. -/
theorem tendsto_airySheetEmpiricalDeviation_meanSquare {ν : Measure (ℕ → C(ℝ,ℝ))}
    {σ : Measure C(ℝ × ℝ,ℝ)} (hσ : IsParabolicAirySheetLawRelativeTo ν σ)
    (hTop : ν.map stationaryTopLineOfParabolicEnsemble = airyTopLineProcessLaw) (x b : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ A, (airySheetEmpiricalDeviation x b n A)^2 ∂σ) atTop (𝓝 0) := by
  have hRow := map_stationaryAirySheetRow_eq_topLineLaw hσ hTop x
  refine (tendsto_airyTopLineEmpiricalCDF_meanSquare b).congr fun n ↦ ?_
  let G (f : ℝ → ℝ) :=
    ((∑ j ∈ Finset.range n, (airyTopLineBelowIndicator b j f-cdf gueTracyWidomMeasure b))/(n:ℝ))^2
  have mG : Measurable G :=
    ((Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_airyTopLineBelowIndicator b j).sub_const _).div_const _).pow_const _
  change (∫ f, G f ∂airyTopLineProcessLaw) = ∫ A, G (stationaryAirySheetRow x A) ∂σ
  rw [← hRow,integral_map (measurable_stationaryAirySheetRow x).aemeasurable mG.aestronglyMeasurable]

private theorem exists_cdf_strict_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, cdf gueTracyWidomMeasure (b-ε) < cdf gueTracyWidomMeasure b := by
  by_contra! h
  let F := cdf gueTracyWidomMeasure
  have hEq (b : ℝ) : F (b-ε) = F b :=
    le_antisymm ((monotone_cdf _) (sub_le_self _ hε.le)) (h b)
  have hi (b : ℝ) (n : ℕ) : F (b-(n:ℝ)*ε) = F b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,show b-((n:ℝ)+1)*ε = b-(n:ℝ)*ε-ε by ring,hEq,ih]
  have hZero (b : ℝ) : F b = 0 := by
    have hN : Tendsto (fun n : ℕ ↦ b-(n:ℝ)*ε) atTop atBot := by
      have ht := tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hε)
      have hB := tendsto_atBot_add_const_left _ b ht
      simpa only [sub_eq_add_neg,Function.comp_apply] using hB
    exact tendsto_nhds_unique ((tendsto_cdf_atBot _).comp hN |>.congr fun n ↦ hi b n) tendsto_const_nhds |>.symm
  have he : (fun b ↦ F b) = fun _ ↦ 0 := funext hZero
  have h' := tendsto_nhds_unique (tendsto_cdf_atTop gueTracyWidomMeasure) (he.symm ▸
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0:ℝ)) atTop (𝓝 0)))
  exact one_ne_zero h'

private theorem cdf_sub_le_empiricalDeviation_sub {A B : C(ℝ × ℝ,ℝ)}
    (x b ε : ℝ) {n : ℕ} (hn : 0 < n)
    (h : ∀ j : ℕ, stationaryAirySheetRow x A j+ε ≤ stationaryAirySheetRow x B j) :
    cdf gueTracyWidomMeasure b-cdf gueTracyWidomMeasure (b-ε) ≤
      airySheetEmpiricalDeviation x (b-ε) n A-airySheetEmpiricalDeviation x b n B := by
  let Δ := cdf gueTracyWidomMeasure b-cdf gueTracyWidomMeasure (b-ε)
  have hI (j : ℕ) : airyTopLineBelowIndicator b j (stationaryAirySheetRow x B) ≤
      airyTopLineBelowIndicator (b-ε) j (stationaryAirySheetRow x A) := by
    unfold airyTopLineBelowIndicator
    by_cases hB : stationaryAirySheetRow x B ∈ airyTopLineBelow (j:ℝ) b
    · have hA : stationaryAirySheetRow x A ∈ airyTopLineBelow (j:ℝ) (b-ε) := by
        change stationaryAirySheetRow x B j ≤ b at hB
        change stationaryAirySheetRow x A j ≤ b-ε
        linarith [h j]
      rw [indicator_of_mem hA,indicator_of_mem hB]
    · rw [indicator_of_notMem hB]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  unfold airySheetEmpiricalDeviation
  rw [← sub_div,le_div_iff₀ (Nat.cast_pos.mpr hn),← Finset.sum_sub_distrib]
  calc
    _ = ∑ _j ∈ Finset.range n, Δ := by simp [Δ,mul_comm]; ring
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by linarith [hI j]

private theorem ae_le_of_same_increments_of_empiricalDeviation {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {A B : Ω → C(ℝ × ℝ,ℝ)}
    (mA : Measurable A) (mB : Measurable B) (x y : ℝ)
    (hInc : ∀ᵐ p ∂ρ, ∀ z : ℝ, A p (x,z)-A p (x,y) = B p (x,z)-B p (x,y))
    (hA : ∀ b : ℝ,
      Tendsto (fun n : ℕ ↦ ∫ p, (airySheetEmpiricalDeviation x b n (A p))^2 ∂ρ) atTop (𝓝 0))
    (hB : ∀ b : ℝ,
      Tendsto (fun n : ℕ ↦ ∫ p, (airySheetEmpiricalDeviation x b n (B p))^2 ∂ρ) atTop (𝓝 0)) :
    ∀ᵐ p ∂ρ, B p (x,y) ≤ A p (x,y) := by
  have hSmall (ε : ℝ) (hε : 0 < ε) : ∀ᵐ p ∂ρ, B p (x,y) < A p (x,y)+ε := by
    let E := {p : Ω | A p (x,y)+ε ≤ B p (x,y)}
    have mE : MeasurableSet E := measurableSet_le (((ContinuousMap.measurable_eval _).comp mA).add_const _)
      ((ContinuousMap.measurable_eval _).comp mB)
    obtain ⟨b,hb⟩ := exists_cdf_strict_sub hε
    let Δ := cdf gueTracyWidomMeasure b-cdf gueTracyWidomMeasure (b-ε)
    have hΔ : 0 < Δ := sub_pos.mpr hb
    let a (n : ℕ) (p : Ω) := airySheetEmpiricalDeviation x (b-ε) n (A p)
    let c (n : ℕ) (p : Ω) := airySheetEmpiricalDeviation x b n (B p)
    have iA (n : ℕ) : Integrable (fun p ↦ (a n p)^2) ρ := by
      refine (integrable_const (1:ℝ)).mono' (((measurable_airySheetEmpiricalDeviation _ _ _).comp mA).pow_const _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_airySheetEmpiricalDeviation_le_one _ _ _ _)
    have iB (n : ℕ) : Integrable (fun p ↦ (c n p)^2) ρ := by
      refine (integrable_const (1:ℝ)).mono' (((measurable_airySheetEmpiricalDeviation _ _ _).comp mB).pow_const _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_airySheetEmpiricalDeviation_le_one _ _ _ _)
    have hBound : ∀ᶠ n : ℕ in atTop,
        ρ.real E*Δ^2 ≤ 2*((∫ p, (a n p)^2 ∂ρ)+(∫ p, (c n p)^2 ∂ρ)) := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hMon : E.indicator (fun _ : Ω ↦ Δ^2) ≤ᵐ[ρ] fun p ↦ 2*((a n p)^2+(c n p)^2) := by
        filter_upwards [hInc] with p hp
        by_cases he : p ∈ E
        · rw [indicator_of_mem he]
          have hAt (j : ℕ) : stationaryAirySheetRow x (A p) j+ε ≤ stationaryAirySheetRow x (B p) j := by
            change A p (x,y)+ε ≤ B p (x,y) at he
            unfold stationaryAirySheetRow
            linarith [hp (x+j)]
          have hDiff := cdf_sub_le_empiricalDeviation_sub x b ε hn hAt
          change Δ ≤ a n p-c n p at hDiff
          nlinarith [mul_nonneg (sub_nonneg.mpr hDiff) (show 0 ≤ a n p-c n p+Δ by linarith),
            sq_nonneg (a n p+c n p)]
        · rw [indicator_of_notMem he]
          positivity
      have hI := integral_mono_ae ((integrable_const _).indicator mE)
        (((iA n).add (iB n)).const_mul (2:ℝ)) hMon
      have hAdd : ∫ p, (a n p)^2+(c n p)^2 ∂ρ =
          (∫ p, (a n p)^2 ∂ρ)+(∫ p, (c n p)^2 ∂ρ) := integral_add (iA n) (iB n)
      change (∫ p, E.indicator (fun _ ↦ Δ^2) p ∂ρ) ≤ (∫ p, 2*((a n p)^2+(c n p)^2) ∂ρ) at hI
      rwa [integral_indicator_const _ mE,smul_eq_mul,integral_const_mul,hAdd] at hI
    have hLim : Tendsto (fun n : ℕ ↦ 2*((∫ p, (a n p)^2 ∂ρ)+(∫ p, (c n p)^2 ∂ρ))) atTop (𝓝 0) := by
      simpa only [zero_add,mul_zero] using ((hA (b-ε)).add (hB b)).const_mul 2
    have hz := ge_of_tendsto hLim hBound
    have hER : ρ.real E = 0 := le_antisymm (nonpos_of_mul_nonpos_left hz (by positivity)) measureReal_nonneg
    have hEZ : ρ E = 0 := (measureReal_eq_zero_iff (μ := ρ) (s := E)).mp hER
    simpa only [ae_iff,not_lt] using hEZ
  filter_upwards [ae_all_iff.mpr (fun ε : {q : ℚ // 0 < q} ↦ hSmall ε (by exact_mod_cast ε.prop))] with p hp
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_pos.mpr h)
  have hq₀ : 0 < q := by exact_mod_cast hq
  linarith [hp ⟨q,hq₀⟩]

/-- Anchor a continuous height profile by subtracting its value at the origin. -/
@[expose] def anchoredTopProfile (f : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  f - ContinuousMap.const _ (f 0)

theorem continuous_anchoredTopProfile : Continuous anchoredTopProfile :=
  continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const 0))

/-- The empirical thresholds of the restored height profile determine its
vertical offset from the law of the anchored profile. -/
theorem eq_of_anchoredTopProfile_laws_and_empiricalCDF
    (μ ν : ProbabilityMeasure C(ℝ,ℝ))
    (hAnchor : μ.map anchoredTopProfile = ν.map anchoredTopProfile)
    (hμ : ∀ b : ℝ, Tendsto (fun n : ℕ ↦ ∫ f,
      ((∑ j ∈ Finset.range n, (airyTopLineBelowIndicator b j (fun y ↦ f y+y^2) -
        cdf gueTracyWidomMeasure b))/(n:ℝ))^2 ∂μ.toMeasure) atTop (𝓝 0))
    (hν : ∀ b : ℝ, Tendsto (fun n : ℕ ↦ ∫ f,
      ((∑ j ∈ Finset.range n, (airyTopLineBelowIndicator b j (fun y ↦ f y+y^2) -
        cdf gueTracyWidomMeasure b))/(n:ℝ))^2 ∂ν.toMeasure) atTop (𝓝 0)) :
    μ = ν := by
  let C := C(ℝ,ℝ)
  let E (f : C) := (anchoredTopProfile f,f)
  have mE : Measurable E := continuous_anchoredTopProfile.measurable.prodMk measurable_id
  let P := μ.map E
  let Q := ν.map E
  have hMap (η : ProbabilityMeasure C) : (η.map E).toMeasure.map Prod.fst =
      (η.map anchoredTopProfile).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst mE]
    rfl
  have hCommon : P.toMeasure.map Prod.fst = Q.toMeasure.map Prod.fst :=
    (hMap μ).trans ((congrArg ProbabilityMeasure.toMeasure hAnchor).trans (hMap ν).symm)
  obtain ⟨ρ,hP,hQ⟩ := exists_coupling_of_common_first_margin P Q hCommon
  let A (p : C × C × C) := p.2.1
  let B (p : C × C × C) := p.2.2
  have mA : Measurable A := measurable_fst.comp measurable_snd
  have mB : Measurable B := measurable_snd.comp measurable_snd
  have hA : ρ.toMeasure.map A = μ.toMeasure := by
    change ρ.toMeasure.map (Prod.snd ∘ fun p ↦ (p.1,p.2.1)) = μ.toMeasure
    rw [← Measure.map_map measurable_snd (measurable_fst.prodMk mA),hP,
      ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd mE]
    exact Measure.map_id
  have hB : ρ.toMeasure.map B = ν.toMeasure := by
    change ρ.toMeasure.map (Prod.snd ∘ fun p ↦ (p.1,p.2.2)) = ν.toMeasure
    rw [← Measure.map_map measurable_snd (measurable_fst.prodMk mB),hQ,
      ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd mE]
    exact Measure.map_id
  let D : Set (C × C) := {p | p.1 = anchoredTopProfile p.2}
  have mD : MeasurableSet D :=
    (isClosed_eq continuous_fst (continuous_anchoredTopProfile.comp continuous_snd)).measurableSet
  have hD (η : ProbabilityMeasure C) : ∀ᵐ p ∂(η.map E).toMeasure, p ∈ D := by
    rw [ProbabilityMeasure.toMeasure_map,ae_map_iff (p := fun q : C × C ↦ q ∈ D) mE.aemeasurable mD]
    exact Eventually.of_forall fun _ ↦ rfl
  have hG : ∀ᵐ p ∂ρ.toMeasure, p.1 = anchoredTopProfile (A p) := by
    have h := hD μ
    rwa [← hP,ae_map_iff (p := fun q : C × C ↦ q ∈ D) (measurable_fst.prodMk mA).aemeasurable mD] at h
  have hH : ∀ᵐ p ∂ρ.toMeasure, p.1 = anchoredTopProfile (B p) := by
    have h := hD ν
    rwa [← hQ,ae_map_iff (p := fun q : C × C ↦ q ∈ D) (measurable_fst.prodMk mB).aemeasurable mD] at h
  let I (f : C) : C(ℝ × ℝ,ℝ) := f.comp ⟨Prod.snd,continuous_snd⟩
  have mI : Measurable I := (ContinuousMap.continuous_precomp _).measurable
  have hInc : ∀ᵐ p ∂ρ.toMeasure, ∀ z : ℝ,
      I (A p) (0,z)-I (A p) (0,0) = I (B p) (0,z)-I (B p) (0,0) := by
    filter_upwards [hG,hH] with p hp hq z
    exact congrArg (fun f : C ↦ f z) (hp.symm.trans hq)
  have hEmp (U : C × C × C → C) (mU : Measurable U) (η : ProbabilityMeasure C)
      (hU : ρ.toMeasure.map U = η.toMeasure)
      (hη : ∀ b : ℝ, Tendsto (fun n : ℕ ↦ ∫ f,
        ((∑ j ∈ Finset.range n, (airyTopLineBelowIndicator b j (fun y ↦ f y+y^2) -
          cdf gueTracyWidomMeasure b))/(n:ℝ))^2 ∂η.toMeasure) atTop (𝓝 0)) (b : ℝ) :
      Tendsto (fun n : ℕ ↦ ∫ p, (airySheetEmpiricalDeviation 0 b n (I (U p)))^2 ∂ρ.toMeasure)
        atTop (𝓝 0) := by
    refine (hη b).congr fun n ↦ ?_
    let J (f : C) := (airySheetEmpiricalDeviation 0 b n (I f))^2
    have mJ : Measurable J := ((measurable_airySheetEmpiricalDeviation _ _ _).comp mI).pow_const _
    have hJ (f : C) : J f = ((∑ j ∈ Finset.range n,
        (airyTopLineBelowIndicator b j (fun y ↦ f y+y^2)-cdf gueTracyWidomMeasure b))/(n:ℝ))^2 := by
      have he : stationaryAirySheetRow 0 (I f) = (fun y ↦ f y+y^2) := by
        funext y
        simp [stationaryAirySheetRow,I]
      simp only [J,airySheetEmpiricalDeviation,he]
    simp_rw [← hJ]
    rw [← hU,integral_map mU.aemeasurable mJ.aestronglyMeasurable]
  have hLe := ae_le_of_same_increments_of_empiricalDeviation (mI.comp mA) (mI.comp mB) 0 0 hInc
    (hEmp A mA μ hA hμ) (hEmp B mB ν hB hν)
  have hGe := ae_le_of_same_increments_of_empiricalDeviation (mI.comp mB) (mI.comp mA) 0 0
    (hInc.mono fun p hp z ↦ (hp z).symm) (hEmp B mB ν hB hν) (hEmp A mA μ hA hμ)
  have hEq : A =ᵐ[ρ.toMeasure] B := by
    filter_upwards [hLe,hGe,hInc] with p hp hq he
    have h0 : A p 0 = B p 0 := hq.antisymm hp
    apply ContinuousMap.ext
    intro z
    have h := he z
    change A p z-A p 0 = B p z-B p 0 at h
    linarith only [h0,h]
  exact ProbabilityMeasure.toMeasure_injective (hA.symm.trans ((Measure.map_congr hEq).trans hB))

/-- The exact Airy top-line law determines the offsets of geometrically
coupled sheets, using mean-square convergence of their empirical CDFs. -/
theorem parabolicAirySheetLaw_unique_of_topLineLaw {ν : Measure (ℕ → C(ℝ,ℝ))}
    {σ τ : ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    (hσ : IsParabolicAirySheetLawRelativeTo ν σ.toMeasure)
    (hτ : IsParabolicAirySheetLawRelativeTo ν τ.toMeasure)
    (hTop : ν.map stationaryTopLineOfParabolicEnsemble = airyTopLineProcessLaw) : σ = τ := by
  obtain ⟨ρ,hρσ,hρτ,hGeo⟩ := exists_airySheet_coupling_of_common_ensemble hσ hτ
  let A (p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) × C(ℝ × ℝ,ℝ)) := p.2.1
  let B (p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) × C(ℝ × ℝ,ℝ)) := p.2.2
  have mA : Measurable A := measurable_fst.comp measurable_snd
  have mB : Measurable B := measurable_snd.comp measurable_snd
  have : IsFiniteMeasure ρ := (Measure.isFiniteMeasure_map_iff mA.aemeasurable).mp (hρσ ▸ inferInstance)
  apply parabolicAirySheetLaw_eq_of_coupled_positive_rows hσ.1 hτ.1 ρ hρσ hρτ
  intro x hx y
  have hInc : ∀ᵐ p ∂ρ, ∀ z : ℝ, A p (x,z)-A p (x,y) = B p (x,z)-B p (x,y) := by
    filter_upwards [hGeo] with p hp
    exact airySheet_row_increments_eq_of_same_ensemble_at_pos hp.1 hp.2 hx y
  have hLim {f : _ → C(ℝ × ℝ,ℝ)} (mf : Measurable f) {η : Measure C(ℝ × ℝ,ℝ)}
      (hf : ρ.map f = η) (hη : IsParabolicAirySheetLawRelativeTo ν η) (b : ℝ) :
      Tendsto (fun n : ℕ ↦ ∫ p, (airySheetEmpiricalDeviation x b n (f p))^2 ∂ρ) atTop (𝓝 0) := by
    refine (tendsto_airySheetEmpiricalDeviation_meanSquare hη hTop x b).congr fun n ↦ ?_
    rw [← hf,integral_map mf.aemeasurable
      (((measurable_airySheetEmpiricalDeviation x b n).pow_const 2).aestronglyMeasurable)]
  have h₁ := ae_le_of_same_increments_of_empiricalDeviation mA mB x y hInc (hLim mA hρσ hσ) (hLim mB hρτ hτ)
  have h₂ := ae_le_of_same_increments_of_empiricalDeviation mB mA x y
    (hInc.mono fun _ hp z ↦ (hp z).symm) (hLim mB hρτ hτ) (hLim mA hρσ hσ)
  filter_upwards [h₁,h₂] with p hp₁ hp₂
  exact le_antisymm hp₂ hp₁

end HalfSpaceKPZ.Polymer
