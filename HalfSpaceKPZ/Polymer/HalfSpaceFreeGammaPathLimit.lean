module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaInterpolationLimit
public import HalfSpaceKPZ.Polymer.HalfSpaceFreePathTightness
public import HalfSpaceKPZ.Probability.PathLaws

/-! # The free polygonal walk invariance principle on a compact interval -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Restrict a continuous walk to time `[0,L]`, parametrized on the unit interval. -/
@[expose] def scaledUnitFreePath (L : ℝ≥0) (f : C(ℝ,ℝ)) : UnitIntervalRealPath :=
  f.comp ⟨fun u => (L:ℝ)*u.val,by fun_prop⟩

/-- The Brownian path on `[0,L]`, parametrized on the unit interval. -/
@[expose] def scaledUnitBrownianPath (L : ℝ≥0) (f : C(ℝ≥0,ℝ)) : UnitIntervalRealPath :=
  f.comp ⟨fun u => L*u.val.toNNReal,by fun_prop⟩

/-- Functional invariance for independent standardized increments with
uniform fourth moments, on a compact positive-time window. -/
theorem tendstoInDistribution_scaledUnitFreePath_brownian {Ω : Type*} [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)]
    (X : ℕ → ℕ → Ω → ℝ) (a δ : ℕ → ℝ) (n : ℕ → ℕ) (L : ℝ≥0)
    (hδ : ∀ N, 0 < δ N) (hL : ∀ N, (L:ℝ) ≤ δ N*n N)
    (hi : ∀ N, iIndepFun (X N) (μ N)) (hm : ∀ N i, Measurable (X N i))
    (hLp : ∀ N i, MemLp (X N i) 4 (μ N))
    (hmean : ∀ N i, ∫ ω, X N i ω ∂(μ N) = 0)
    (hvar : ∀ N i, ∫ ω, X N i ω^2 ∂(μ N) = 1)
    {M A : ℝ} (hM : 0 ≤ M) (hM₄ : ∀ N i, ∫ ω, X N i ω^4 ∂(μ N) ≤ M)
    (hA : 0 ≤ A) (haB : ∀ N, a N^2 ≤ A*δ N)
    (ha : Tendsto a atTop (𝓝 0))
    (hc : ∀ u : ℝ≥0, Tendsto (fun N => a N^2*(⌊(u:ℝ)/δ N⌋₊:ℝ)) atTop (𝓝 (u:ℝ))) :
    TendstoInDistribution (fun N ω => scaledUnitFreePath L
      (polygonalFreeWalk (fun i v => a N*X N i v) (n N) (δ N) 0 ω))
      atTop (scaledUnitBrownianPath L) μ brownianPathLaw := by
  let Z (N i : ℕ) (ω : Ω) := a N*X N i ω
  let F (N : ℕ) := polygonalFreeWalk (Z N) (n N) (δ N) 0
  let G (N : ℕ) := scaledUnitFreePath L ∘ F N
  let H := scaledUnitBrownianPath L
  let U := Set.Icc (0:ℝ) 1
  have mZ (N i : ℕ) : Measurable (Z N i) := (hm N i).const_mul _
  have mF (N : ℕ) : Measurable (F N) := measurable_polygonalFreeWalk _ (mZ N) _ _ _
  have mG (N : ℕ) : Measurable (G N) :=
    (ContinuousMap.continuous_precomp _).measurable.comp (mF N)
  have mH : Measurable H := (ContinuousMap.continuous_precomp _).measurable
  have hZ (N : ℕ) : iIndepFun (Z N) (μ N) := (hi N).comp (fun _ x => a N*x) (fun _ => by fun_prop)
  have hZL (N i : ℕ) : MemLp (Z N i) 4 (μ N) := (hLp N i).const_mul _
  have hZmean (N i : ℕ) : ∫ ω, Z N i ω ∂μ N = 0 := by unfold Z; rw [integral_const_mul,hmean,mul_zero]
  have hZ₂ (N i : ℕ) : (∫ ω, Z N i ω^2 ∂μ N) ≤ A*δ N := by
    simp_rw [Z,mul_pow,integral_const_mul,hvar,mul_one]
    exact haB N
  have hZ₄ (N i : ℕ) : (∫ ω, Z N i ω^4 ∂μ N) ≤ M*A^2*(δ N)^2 := by
    simp_rw [Z,mul_pow,integral_const_mul]
    calc
      _ ≤ a N^4*M := mul_le_mul_of_nonneg_left (hM₄ N i) (by positivity)
      _ ≤ (A*δ N)^2*M := mul_le_mul_of_nonneg_right
        (by rw [show (4:ℕ)=2*2 by decide,pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (haB N) 2) hM
      _ = _ := by ring
  let ν (N : ℕ) := (μ N).map (G N)
  have hν (N : ℕ) : IsProbabilityMeasure (ν N) :=
    (Measure.isProbabilityMeasure_map_iff (mG N).aemeasurable).2 inferInstance
  let hνI := hν
  let (N : ℕ) : IsProbabilityMeasure (ν N) := hνI N
  let C := (M*A^2+3*A^2)*(L:ℝ)^2
  have hstart (N : ℕ) : ∀ᵐ f ∂ν N, |f ⟨0,by simp⟩| ≤ 0 := by
    have hMeas : Measurable fun f : UnitIntervalRealPath => |f ⟨0,by simp⟩| :=
      (continuous_abs.comp (continuous_eval_const (⟨0,by change (0:ℝ) ∈ Set.Icc 0 1; simp⟩ : U))).measurable
    rw [ae_map_iff (mG N).aemeasurable (measurableSet_le hMeas measurable_const)]
    exact Eventually.of_forall fun _ => by
      change |0+∑ i ∈ range (n N), stepFraction ((L:ℝ)*0/δ N) i*Z N i _| ≤ 0
      simp [stepFraction,show ∀ i : ℕ, (0:ℝ) ≤ (i:ℝ) from Nat.cast_nonneg]
  have hMoment (N : ℕ) (s t : U) : Integrable (fun f : UnitIntervalRealPath => (f t-f s)^4) (ν N) ∧
      (∫ f : UnitIntervalRealPath, (f t-f s)^4 ∂ν N) ≤ C*((t:ℝ)-(s:ℝ))^2 := by
    have mh : Measurable (fun f : UnitIntervalRealPath => (f t-f s)^4) :=
      ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)).pow_const _
    have hInt : Integrable (fun ω => (G N ω t-G N ω s)^4) (μ N) := by
      apply (integrable_norm_iff ((mh.comp (mG N)).aestronglyMeasurable)).mp
      have hMpl : MemLp (fun ω => G N ω t-G N ω s) 4 (μ N) := by
        change MemLp (fun ω => (0+∑ i ∈ range (n N), stepFraction ((L:ℝ)*t.val/δ N) i*Z N i ω)-
          (0+∑ i ∈ range (n N), stepFraction ((L:ℝ)*s.val/δ N) i*Z N i ω)) 4 (μ N)
        simp only [zero_add]
        have hS (u : U) : MemLp (fun ω => ∑ i ∈ range (n N), stepFraction ((L:ℝ)*u.val/δ N) i*Z N i ω) 4 (μ N) := by
          exact memLp_finsetSum (range (n N))
            (fun i _ => (hZL N i).const_mul (stepFraction ((L:ℝ)*u.val/δ N) i))
        exact (hS t).sub (hS s)
      simpa only [Function.comp_apply,norm_pow] using hMpl.integrable_norm_pow' (p := 4)
    refine ⟨(integrable_map_measure mh.aestronglyMeasurable (mG N).aemeasurable).2 hInt,?_⟩
    rw [show ν N = (μ N).map (G N) from rfl,integral_map (mG N).aemeasurable mh.aestronglyMeasurable]
    have hR (u : U) : (L:ℝ)*u.val ≤ δ N*n N :=
      (mul_le_of_le_one_right L.property u.property.2).trans (hL N)
    have hh (s t : U) (hst : s.val ≤ t.val) :=
      integral_polygonalFreeWalk_sub_pow_four_le (Z N) (mZ N) (hZ N) (hZL N) (hZmean N)
        hA (show 0 ≤ M*A^2 by positivity) (hδ N) (hZ₂ N) (hZ₄ N) (n N) 0
        (mul_nonneg L.property s.property.1) (mul_le_mul_of_nonneg_left hst L.property) (hR t)
    rcases le_total s.val t.val with h | h
    · exact (hh s t h).trans_eq (by dsimp [C]; ring)
    · rw [show (fun ω => (G N ω t-G N ω s)^4) = (fun ω => (G N ω s-G N ω t)^4) by funext ω; ring]
      exact (hh t s h).trans_eq (by dsimp [C]; ring)
  have hT : IsTightMeasureSet (range ν) :=
    isTightMeasureSet_unitIntervalPaths_of_fourth_moment ν (show 0 ≤ C by dsimp [C]; positivity) hstart hMoment
  let P (N : ℕ) := (ν N).toProbabilityMeasure
  let Q := (brownianPathLaw.map H).toProbabilityMeasure
  have hT' : IsTightMeasureSet (range fun N => (P N : Measure UnitIntervalRealPath)) := by
    simpa only [P,Measure.coe_toProbabilityMeasure] using hT
  refine ⟨fun N => (mG N).aemeasurable,mH.aemeasurable,?_⟩
  apply tendsto_pathLaw_of_isTightMeasureSet_of_map_finset_tendsto hT'
  intro s
  let τ (j : s) := L*j.val.val.toNNReal
  have hτ (N : ℕ) (j : s) : (τ j:ℝ) ≤ δ N*n N := by
    change (L:ℝ)*↑j.val.val.toNNReal ≤ _
    rw [Real.coe_toNNReal _ j.val.property.1]
    exact (mul_le_of_le_one_right L.property j.val.property.2).trans (hL N)
  have hp := tendstoInDistribution_polygonalFreeWalk_brownian X a δ n τ hδ hτ hi hm
    (fun N i => by simpa only [Real.norm_eq_abs,show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]
      using (hLp N i).integrable_norm_pow' (p := 4)) hmean hvar hM
    (Eventually.of_forall hM₄) ha (fun j => hc (τ j))
  have hp' := hp.continuous_comp (PiLp.continuous_ofLp (p := 2) (β := fun _ : s => ℝ))
  have hcG : Continuous (fun f : UnitIntervalRealPath => s.restrict (⇑f)) :=
    continuous_pi (fun j => continuous_eval_const j.val)
  have he (N : ℕ) (ω : Ω) (j : s) : G N ω j.val = F N ω (τ j:ℝ) := by
    change F N ω ((L:ℝ)*j.val.val) = F N ω ((L:ℝ)*↑j.val.val.toNNReal)
    rw [Real.coe_toNNReal _ j.val.property.1]
  have hEq (N : ℕ) : (fun ω => s.restrict (G N ω)) = fun ω j => F N ω (τ j:ℝ) := by funext ω j; exact he N ω j
  have hD : TendstoInDistribution (fun N ω => s.restrict (G N ω)) atTop
      (fun ω => s.restrict (H ω)) μ brownianPathLaw := by
    apply hp'.congr (fun N => Eventually.of_forall (fun ω => ?_)) EventuallyEq.rfl
    exact (congrFun (hEq N) ω).symm
  have hmap (N : ℕ) : (μ N).map (fun ω => s.restrict (G N ω)) = (ν N).map (fun f : UnitIntervalRealPath => s.restrict (⇑f)) :=
    (Measure.map_map hcG.measurable (mG N)).symm
  have hmap₀ : brownianPathLaw.map (fun ω => s.restrict (H ω)) =
      (brownianPathLaw.map H).map (fun f : UnitIntervalRealPath => s.restrict (⇑f)) :=
    (Measure.map_map hcG.measurable mH).symm
  convert hD.tendsto using 2
  · rename_i N
    exact Subtype.ext (hmap N).symm
  · exact Subtype.ext hmap₀.symm

end HalfSpaceKPZ.Polymer
