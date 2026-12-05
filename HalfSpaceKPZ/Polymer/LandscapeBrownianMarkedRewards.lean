module

public import HalfSpaceKPZ.Polymer.LandscapeWholeLineSourcePenalization
public import HalfSpaceKPZ.Polymer.LandscapeBrownianStationaryScaling
import HalfSpaceKPZ.Polymer.BrownianStoppedDrift
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity

/-! # A Brownian input mark determines whole-line source penalization -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def landscapeBrownianConeShift (A : ℝ) (p : BrownianPathPair) : BrownianPathPair :=
  Prod.map (stoppedBrownianDrift (-A/√2)) (stoppedBrownianDrift (-A/√2)) p

private theorem measurable_landscapeBrownianConeShift (A : ℝ) : Measurable (landscapeBrownianConeShift A) :=
  (measurable_stoppedBrownianDrift _).prodMap (measurable_stoppedBrownianDrift _)

private theorem landscapeBrownianStartPath_coneShift (A b : ℝ) (p : BrownianPathPair) :
    landscapeBrownianStartPath b (landscapeBrownianConeShift A p) =
      landscapeBrownianStartPath b p-landscapeSourceConePenalty A := by
  let q := -A/√2
  let Q := landscapeBrownianConeShift A p
  have h0 (f : C(ℝ≥0,ℝ)) : stoppedBrownianDrift q f 0 = f 0 := by
    change f 0+q*min ((0:ℝ≥0):ℝ) 1 = f 0
    norm_num
  have hPath (x : ℝ) : twoSidedBrownianPath Q x = twoSidedBrownianPath p x+q*min |x| 1 := by
    by_cases hx : 0 ≤ x
    · let u := x.toNNReal
      have hu : (u:ℝ) = x := Real.coe_toNNReal _ hx
      rw [← hu,twoSidedBrownianPath_nonneg Q,twoSidedBrownianPath_nonneg p,abs_of_nonneg u.coe_nonneg]
      change (p.1 u+q*min (u:ℝ) 1)-stoppedBrownianDrift q p.1 0 = _
      rw [h0]
      ring
    · let u := (-x).toNNReal
      have hu : -(u:ℝ) = x := by
        change -(((-x).toNNReal:ℝ)) = x
        rw [Real.coe_toNNReal _ (neg_nonneg.mpr (le_of_not_ge hx)),neg_neg]
      rw [← hu,twoSidedBrownianPath_nonpos Q,twoSidedBrownianPath_nonpos p,abs_neg,abs_of_nonneg u.coe_nonneg]
      change (p.2 u+q*min (u:ℝ) 1)-stoppedBrownianDrift q p.2 0 = _
      rw [h0]
      ring
  have hq : √2*q = -A := by
    unfold q
    rw [mul_comm,div_mul_cancel₀ _ (sqrt_ne_zero'.mpr two_pos)]
  ext x
  change √2*twoSidedBrownianPath Q x+b*x = √2*twoSidedBrownianPath p x+b*x-A*min |x| 1
  rw [hPath,mul_add,← mul_assoc,hq]
  ring

/-- The density for adding the source cone is a function of the sum
of the two unit-time Brownian branch endpoints. -/
@[expose] def landscapeBrownianConeDensity (A z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp ((-A/√2)*z-(-A/√2)^2))

theorem measurable_landscapeBrownianConeDensity (A : ℝ) : Measurable (landscapeBrownianConeDensity A) :=
  ((measurable_id.const_mul (-A/√2)).sub_const _).exp.ennreal_ofReal

private theorem stoppedBrownianDriftDensity_mul_eq_coneDensity (A x y : ℝ) :
    stoppedBrownianDriftDensity (-A/√2) x*stoppedBrownianDriftDensity (-A/√2) y =
      landscapeBrownianConeDensity A (x+y) := by
  unfold stoppedBrownianDriftDensity landscapeBrownianConeDensity
  rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
  congr 2
  ring

private theorem map_landscapeBrownianConeShift_eq_withDensity (A : ℝ) :
    brownianPathPairLaw.map (landscapeBrownianConeShift A) =
      brownianPathPairLaw.withDensity (fun p ↦ landscapeBrownianConeDensity A (p.1 1+p.2 1)) := by
  let q := -A/√2
  have mD : Measurable (fun p : C(ℝ≥0,ℝ) ↦ stoppedBrownianDriftDensity q (p 1)) :=
    (measurable_stoppedBrownianDriftDensity q).comp (ContinuousMap.measurable_eval (1:ℝ≥0))
  unfold brownianPathPairLaw landscapeBrownianConeShift
  rw [← Measure.map_prod_map _ _ (measurable_stoppedBrownianDrift q) (measurable_stoppedBrownianDrift q),
    map_stoppedBrownianDrift_eq_withDensity q,prod_withDensity mD mD]
  congr 1
  funext p
  exact stoppedBrownianDriftDensity_mul_eq_coneDensity A (p.1 1) (p.2 1)

/-- The stationary variational outputs together with the sum of two
values of the independent Brownian input. The output readout may retain the
heights or their differences from one another. -/
@[expose] def landscapeBrownianMarkedRewards {ι V : Type*} (b : ℝ) (y : ι → ℝ)
    (observe : (ι → ℝ) → V) (p : BrownianPathPair × C(ℝ × ℝ,ℝ)) : ℝ × V :=
  (p.1.1 1+p.1.2 1,observe (landscapeWholeLineMaxRewards y (landscapeBrownianStartPath b p.1,p.2)))

theorem measurable_landscapeBrownianMarkedRewards {ι V : Type*} [Fintype ι] [MeasurableSpace V]
    (b : ℝ) (y : ι → ℝ) (observe : (ι → ℝ) → V) (mo : Measurable observe) :
    Measurable (landscapeBrownianMarkedRewards b y observe) := by
  let mark : Measurable (fun p : C(ℝ≥0,ℝ) ↦ p 1) := ContinuousMap.measurable_eval _
  exact ((mark.comp (measurable_fst.comp measurable_fst)).add (mark.comp (measurable_snd.comp measurable_fst))).prodMk
    (mo.comp ((measurable_landscapeWholeLineMaxRewards y).comp
      (((measurable_landscapeBrownianStartPath b).comp measurable_fst).prodMk measurable_snd)))

/-- Stationary rewards under the saturated cone are exactly the
original marked rewards reweighted at the Brownian endpoint marks. -/
theorem map_landscapeBrownianConeRewards_eq_weighted
    {ι V : Type*} [Fintype ι] [MeasurableSpace V] (μ : Measure C(ℝ × ℝ,ℝ)) [IsProbabilityMeasure μ]
    (A b : ℝ) (y : ι → ℝ) (observe : (ι → ℝ) → V) (mo : Measurable observe) :
    (brownianPathPairLaw.prod μ).map (fun p ↦ observe (landscapeWholeLineMaxRewards y
      (landscapeBrownianStartPath b p.1-landscapeSourceConePenalty A,p.2))) =
    (((brownianPathPairLaw.prod μ).map (landscapeBrownianMarkedRewards b y observe)).withDensity
      (fun z ↦ landscapeBrownianConeDensity A z.1)).map Prod.snd := by
  let Q := Prod.map (landscapeBrownianConeShift A) (id : C(ℝ × ℝ,ℝ) → C(ℝ × ℝ,ℝ))
  let R := landscapeBrownianMarkedRewards b y observe
  let W (z : ℝ × V) := landscapeBrownianConeDensity A z.1
  let M := brownianPathPairLaw.prod μ
  have mQ : Measurable Q := (measurable_landscapeBrownianConeShift A).prodMap measurable_id
  have mR : Measurable R := measurable_landscapeBrownianMarkedRewards b y observe mo
  have mW : Measurable W := (measurable_landscapeBrownianConeDensity A).comp measurable_fst
  have hQ : M.map Q = M.withDensity (W ∘ R) := by
    have mD : Measurable (fun p : BrownianPathPair ↦ landscapeBrownianConeDensity A (p.1 1+p.2 1)) :=
      (measurable_landscapeBrownianConeDensity A).comp
        (((ContinuousMap.measurable_eval (1:ℝ≥0)).comp measurable_fst).add
          ((ContinuousMap.measurable_eval (1:ℝ≥0)).comp measurable_snd))
    unfold M Q
    rw [← Measure.map_prod_map _ _ (measurable_landscapeBrownianConeShift A) measurable_id,
      map_landscapeBrownianConeShift_eq_withDensity,Measure.map_id,prod_withDensity_left mD]
    rfl
  have hR : (fun p : BrownianPathPair × C(ℝ × ℝ,ℝ) ↦ observe (landscapeWholeLineMaxRewards y
      (landscapeBrownianStartPath b p.1-landscapeSourceConePenalty A,p.2))) = (Prod.snd ∘ R) ∘ Q := by
    funext p
    change _ = observe (landscapeWholeLineMaxRewards y (landscapeBrownianStartPath b (landscapeBrownianConeShift A p.1),p.2))
    rw [landscapeBrownianStartPath_coneShift]
  rw [hR,← Measure.map_map (measurable_snd.comp mR) mQ,hQ,← Measure.map_map measurable_snd mR,
    map_withDensity_of_comp (⟨mR,rfl⟩ : MeasurePreserving R M (M.map R)) W mW]

/-- The whole-line stationary rewards with growing cone penalties
converge to the corresponding source-zero sheet evaluations. -/
theorem tendsto_landscapeBrownianConeRewardLaws
    {ι κ : Type*} [Fintype ι] [Fintype κ] (y : ι → ℝ) (b : ℝ)
    (observe : (ι → ℝ) → (κ → ℝ)) (co : Continuous observe)
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) {a : ℝ} (ha : 0 < a)
    (hμ : ∀ᵐ F ∂μ.toMeasure, ∀ i, ∃ U : ℝ, ∀ x, F (x,y i) ≤ U-a*x^2) :
    Tendsto (fun n : ℕ ↦ (brownianPathPairLaw.toProbabilityMeasure.prod μ).map (fun p ↦ observe (landscapeWholeLineMaxRewards y
      (landscapeBrownianStartPath b p.1-landscapeSourceConePenalty n,p.2)))) atTop
      (𝓝 (μ.map (fun F ↦ observe (fun i ↦ F (0,y i))))) := by
  let E (F : C(ℝ × ℝ,ℝ)) := observe (fun i ↦ F (0,y i))
  let G (n : ℕ) (p : BrownianPathPair × C(ℝ × ℝ,ℝ)) := observe (landscapeWholeLineMaxRewards y
    (landscapeBrownianStartPath b p.1-landscapeSourceConePenalty n,p.2))
  have mE : Measurable E := co.measurable.comp (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _)
  have mG (n : ℕ) : Measurable (G n) := co.measurable.comp ((measurable_landscapeWholeLineMaxRewards y).comp
    ((((measurable_landscapeBrownianStartPath b).comp measurable_fst).sub_const _).prodMk measurable_snd))
  have hPoint : ∀ᵐ p ∂brownianPathPairLaw.prod μ.toMeasure, Tendsto (fun n ↦ G n p) atTop (𝓝 (E p.2)) := by
    have hF := (Measure.quasiMeasurePreserving_snd (μ := brownianPathPairLaw) (ν := μ.toMeasure)).ae hμ
    have hB := (Measure.quasiMeasurePreserving_fst (μ := brownianPathPairLaw) (ν := μ.toMeasure)).ae
      (ae_landscapeBrownianStart_bddAbove_quadratic b (show 0 < a/2 from half_pos ha))
    filter_upwards [hF,hB] with p hp hB
    let g := landscapeBrownianStartPath b p.1
    have hg₀ : g 0 = 0 := by
      change √2*twoSidedBrownianPath p.1 0+b*0 = 0
      simp only [twoSidedBrownianPath_zero,mul_zero,add_zero]
    obtain ⟨B,hB⟩ := hB
    have hS (i : ι) : ∃ U : ℝ, ∀ x, landscapeInitialRewardSlice (y i) (g,p.2) x ≤ U-(a/2)*x^2 := by
      obtain ⟨U,hU⟩ := hp i
      refine ⟨B+U,fun x ↦ ?_⟩
      rw [landscapeInitialRewardSlice_apply]
      have hx : g x ≤ B+(a/2)*x^2 := hB x
      linarith only [hx,hU x]
    have h := co.continuousAt.tendsto.comp
      (tendsto_landscapeWholeLineMaxRewards_sub_landscapeSourceConePenalty y g p.2 (half_pos ha) hS)
    simpa only [G,E,Function.comp_def,hg₀,zero_add] using h
  have h := tendstoInDistribution_of_ae_tendsto (fun n ↦ (mG n).aemeasurable)
    (mE.comp measurable_snd).aemeasurable hPoint
  convert h.tendsto using 2 with n
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure]
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure,← Measure.map_map mE measurable_snd,Measure.map_snd_prod,
      measure_univ,one_smul]

/-- A single Gaussian input mark retained with the stationary whole-line
outputs determines the source-zero sheet readout. The same statement
applies to height differences when the observation is centered. -/
theorem map_landscapeOriginRow_eq_of_brownianMarkedRewards_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ] (y : ι → ℝ) (b : ℝ)
    (observe : (ι → ℝ) → (κ → ℝ)) (co : Continuous observe)
    (μ₁ μ₂ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) {a : ℝ} (ha : 0 < a)
    (h₁ : ∀ᵐ F ∂μ₁.toMeasure, ∀ i, ∃ U : ℝ, ∀ x, F (x,y i) ≤ U-a*x^2)
    (h₂ : ∀ᵐ F ∂μ₂.toMeasure, ∀ i, ∃ U : ℝ, ∀ x, F (x,y i) ≤ U-a*x^2)
    (hSame : (brownianPathPairLaw.prod μ₁.toMeasure).map (landscapeBrownianMarkedRewards b y observe) =
      (brownianPathPairLaw.prod μ₂.toMeasure).map (landscapeBrownianMarkedRewards b y observe)) :
    μ₁.toMeasure.map (fun F ↦ observe (fun i ↦ F (0,y i))) =
      μ₂.toMeasure.map (fun F ↦ observe (fun i ↦ F (0,y i))) := by
  let G (n : ℕ) (p : BrownianPathPair × C(ℝ × ℝ,ℝ)) := observe (landscapeWholeLineMaxRewards y
    (landscapeBrownianStartPath b p.1-landscapeSourceConePenalty n,p.2))
  have hQ (n : ℕ) : (brownianPathPairLaw.prod μ₁.toMeasure).map (G n) =
      (brownianPathPairLaw.prod μ₂.toMeasure).map (G n) := by
    exact (map_landscapeBrownianConeRewards_eq_weighted μ₁.toMeasure n b y observe co.measurable).trans
      (hSame ▸ (map_landscapeBrownianConeRewards_eq_weighted μ₂.toMeasure n b y observe co.measurable).symm)
  have hP (n : ℕ) : (brownianPathPairLaw.toProbabilityMeasure.prod μ₂).map (G n) =
      (brownianPathPairLaw.toProbabilityMeasure.prod μ₁).map (G n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.coe_toProbabilityMeasure]
    exact (hQ n).symm
  have hE := tendsto_nhds_unique (tendsto_landscapeBrownianConeRewardLaws y b observe co μ₁ ha h₁)
    ((tendsto_landscapeBrownianConeRewardLaws y b observe co μ₂ ha h₂).congr hP)
  have h := congrArg ProbabilityMeasure.toMeasure hE
  simpa only [ProbabilityMeasure.toMeasure_map] using h

end HalfSpaceKPZ.Polymer
