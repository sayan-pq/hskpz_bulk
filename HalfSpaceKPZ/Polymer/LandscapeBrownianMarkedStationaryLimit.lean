module

public import HalfSpaceKPZ.Polymer.LandscapeBrownianVariationalStationarity
public import HalfSpaceKPZ.Polymer.LandscapeBrownianMarkedAnchoredRow

/-! # The actual SHE limit of marked Brownian-start increments -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem ae_landscapeBrownianInputMark_eq (b : ℝ) :
    ∀ᵐ p ∂brownianPathPairLaw,
      (landscapeBrownianStart b p 1+landscapeBrownianStart b p (-1))/√2 = p.1 1+p.2 1 := by
  have h0 := isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
  have hF := (measurePreserving_fst (μ := brownianPathLaw) (ν := brownianPathLaw)).quasiMeasurePreserving.ae h0
  have hS := (measurePreserving_snd (μ := brownianPathLaw) (ν := brownianPathLaw)).quasiMeasurePreserving.ae h0
  filter_upwards [hF,hS] with p h₁ h₂
  change p.1 0 = 0 at h₁
  change p.2 0 = 0 at h₂
  unfold landscapeBrownianStart
  rw [show (1:ℝ) = ((1:ℝ≥0):ℝ) by norm_num,twoSidedBrownianPath_nonneg,twoSidedBrownianPath_nonpos,h₁,h₂]
  field_simp [sqrt_ne_zero'.mpr two_pos]
  push_cast
  ring

/-- Along every actual unit-sheet subsequence, the joint law of the
Brownian endpoint mark and the SHE's stationary output increments tends
to the corresponding marked variational law of the limiting sheet. -/
theorem tendstoInDistribution_landscapeBrownianMarkedIncrementRewards
    {ι : Type*} [Fintype ι] (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (b : ℝ) (y : ι → ℝ) {μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    (hμ : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 μ)) :
    TendstoInDistribution (fun n (p : BrownianPathPair × (NoiseTests → ℝ)) ↦
      (p.1.1 1+p.1.2 1,fun i ↦ landscapeBrownianStartHeight F (hT n) b (y i) p-
        landscapeBrownianStartHeight F (hT n) b 0 p)) atTop
      (landscapeBrownianMarkedIncrementRewards b y)
      (fun _ ↦ brownianPathPairLaw.prod whiteNoiseLaw) (brownianPathPairLaw.prod μ.toMeasure) := by
  let J := landscapeBrownianStartPath b
  let I := Option ι
  let w (i : I) : ℝ := i.elim 0 y
  let A (v : I → ℝ) (i : ι) := v (some i)-v none
  let mark (g : C(ℝ,ℝ)) := (g 1+g (-1))/√2
  have cA : Continuous A := continuous_pi fun i ↦ (continuous_apply (some i)).sub (continuous_apply none)
  have cMark : Continuous mark := ((continuous_eval_const (1:ℝ)).add (continuous_eval_const (-1:ℝ))).div_const _
  let P := C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)
  let β (n : ℕ) := landscapeSHEInverseTemperature (T n)
  let X (n : ℕ) (p : P) := (mark p.1,A (landscapeWholeLineLogRewards (β n) w p))
  let S (p : P) := (mark p.1,A (landscapeWholeLineMaxRewards w p))
  have mX (n : ℕ) : Measurable (X n) := (cMark.measurable.comp measurable_fst).prodMk
    (cA.measurable.comp (measurable_landscapeWholeLineLogRewards _ _))
  have mS : Measurable S := (cMark.measurable.comp measurable_fst).prodMk
    (cA.measurable.comp (measurable_landscapeWholeLineMaxRewards _))
  let E (n : ℕ) := Prod.map J (Y n)
  let E₀ : BrownianPathPair × C(ℝ × ℝ,ℝ) → P := Prod.map J id
  have mE (n : ℕ) : Measurable (E n) := (measurable_landscapeBrownianStartPath b).prodMap (mY n)
  have mE₀ : Measurable E₀ := (measurable_landscapeBrownianStartPath b).prodMap measurable_id
  have hM (n : ℕ) : (brownianPathPairLaw.prod whiteNoiseLaw).map (E n) =
      (brownianPathPairLaw.map J).prod (whiteNoiseLaw.map (Y n)) :=
    (Measure.map_prod_map _ _ (measurable_landscapeBrownianStartPath b) (mY n)).symm
  have hM₀ : (brownianPathPairLaw.prod μ.toMeasure).map E₀ = (brownianPathPairLaw.map J).prod μ.toMeasure := by
    unfold E₀
    rw [← Measure.map_prod_map _ _ (measurable_landscapeBrownianStartPath b) measurable_id,Measure.map_id]
  let V (n : ℕ) (p : BrownianPathPair × (NoiseTests → ℝ)) :=
    (p.1.1 1+p.1.2 1,fun i ↦ landscapeBrownianStartHeight F (hT n) b (y i) p-
      landscapeBrownianStartHeight F (hT n) b 0 p)
  have hX (n : ℕ) : X n ∘ E n =ᵐ[brownianPathPairLaw.prod whiteNoiseLaw] V n := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_landscapeBrownianInputMark_eq b),
      Measure.quasiMeasurePreserving_snd.ae (hY n)] with p he hp
    apply Prod.ext
    · exact he
    · have hApply (x z : ℝ) : (E n p).2 (x,z) =
          landscapeSHEHeight F (hT n) ⟨((x,0),(z,1)),mem_univ _,mem_univ _,zero_lt_one⟩ p.2 := hp (x,z)
      funext i
      simp only [X,A,β,w,Function.comp_apply,landscapeWholeLineLogRewards,Option.elim_some,Option.elim_none,
        landscapeInitialRewardSlice_apply,hApply]
      rfl
  have hS : S ∘ E₀ =ᵐ[brownianPathPairLaw.prod μ.toMeasure] landscapeBrownianMarkedIncrementRewards b y := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_landscapeBrownianInputMark_eq b)] with p hp
    exact Prod.ext hp rfl
  have hLim := (tendstoInDistribution_landscapeBrownianWholeLineRewards_marked F mF
    (fullSHEAiryCrossoverLaw F) T hT hScale Y mY hY b w mark cMark hμ).continuous_comp
      (continuous_fst.prodMk (cA.comp continuous_snd))
  refine ⟨fun n ↦ ((mX n).comp (mE n)).aemeasurable.congr (hX n),
    (mS.comp mE₀).aemeasurable.congr hS,?_⟩
  convert hLim.tendsto using 2 with n
  · apply ProbabilityMeasure.toMeasure_injective
    change (brownianPathPairLaw.prod whiteNoiseLaw).map (V n) =
      ((brownianPathPairLaw.map J).prod (whiteNoiseLaw.map (Y n))).map (X n)
    rw [← hM n,Measure.map_map (mX n) (mE n),Measure.map_congr (hX n)]
  · apply ProbabilityMeasure.toMeasure_injective
    change (brownianPathPairLaw.prod μ.toMeasure).map (landscapeBrownianMarkedIncrementRewards b y) =
      ((brownianPathPairLaw.map J).prod μ.toMeasure).map S
    rw [← hM₀,Measure.map_map mS mE₀,Measure.map_congr hS]

end HalfSpaceKPZ.Polymer
