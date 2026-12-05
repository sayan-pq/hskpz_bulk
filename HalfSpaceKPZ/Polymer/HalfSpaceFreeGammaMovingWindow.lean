module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaWalkLimit
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeBridgeTightness
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaBlockLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Free alternating walks on moving compact resampling windows -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem continuous_unitPathLeftClock : Continuous unitPathLeftClock := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_subtypeVal.comp continuous_fst |>.mul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- Reparametrizing by a deterministic moving prefix clock preserves weak path
convergence, with the limiting clock used on the limiting path. -/
theorem tendstoInDistribution_unitPathLeftPrefix {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → UnitIntervalRealPath} {Y : Ω' → UnitIntervalRealPath}
    (hX : TendstoInDistribution X atTop Y μ ν) (mX : ∀ N, Measurable (X N))
    {r : ℕ → Set.Icc (0:ℝ) 1} {r₀ : Set.Icc (0:ℝ) 1} (hr : Tendsto r atTop (𝓝 r₀)) :
    TendstoInDistribution (fun N ω => unitPathLeftPrefix (r N) (X N ω)) atTop
      (fun ω => unitPathLeftPrefix r₀ (Y ω)) μ ν := by
  let H (z : UnitIntervalRealPath × Set.Icc (0:ℝ) 1) := unitPathLeftPrefix z.2 z.1
  have hH : Continuous H := ContinuousMap.continuous_comp'.comp
    ((continuous_unitPathLeftClock.comp continuous_snd).prodMk continuous_fst)
  have hProd := hX.continuous_comp (g := fun p => (p,r₀)) (continuous_id.prodMk continuous_const)
  have hPair : TendstoInDistribution (fun N ω => (X N ω,r N)) atTop
      (fun ω => (Y ω,r₀)) μ ν := by
    apply tendstoInDistribution_of_coupled_dist hProd (fun N => (mX N).prodMk measurable_const)
      (fun N => (mX N).prodMk measurable_const)
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hr) ε hε] with N hN
    change 0 = (μ N).real {ω | ε ≤ dist (X N ω,r₀) (X N ω,r N)}
    rw [show {ω | ε ≤ dist ((X N ω,r₀)) ((X N ω,r N))} = ∅ by
      ext ω
      rw [mem_ofPred_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm r₀]
      simp [(not_le.mpr hN)],measureReal_empty]
  exact hPair.continuous_comp hH

private theorem polygonalFreeWalk_eq_of_le_steps {Ω : Type*} (X : ℕ → Ω → ℝ) {m n : ℕ}
    (hmn : m ≤ n) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ*m) (ω : Ω) :
    polygonalFreeWalk X n δ 0 ω t = polygonalFreeWalk X m δ 0 ω t := by
  have hT : t/δ ≤ (m:ℝ) := (div_le_iff₀ hδ).2 (ht.trans_eq (mul_comm _ _))
  change (0+∑ i ∈ range n, stepFraction (t/δ) i*X i ω) = 0+∑ i ∈ range m, stepFraction (t/δ) i*X i ω
  congr 1
  symm
  apply Finset.sum_subset (range_subset_range.mpr hmn)
  intro i _ hi
  have hmi : (m:ℝ) ≤ (i:ℝ) := by exact_mod_cast Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
  simp only [stepFraction,max_eq_left (sub_nonpos.mpr (hT.trans hmi)),min_eq_right (by norm_num : (0:ℝ) ≤ 1),zero_mul]

/-- A discrete compact window of `m N` steps has Brownian limit at any
deterministic limiting duration `L`, including a moving number of steps. -/
theorem tendstoInDistribution_freeLogGammaWalk_movingWindow (initial : ℕ → Bool) (m : ℕ → ℕ)
    (L : ℝ≥0) (hm : Tendsto (fun N => freeLogGammaMesh N*m N) atTop (𝓝 (L:ℝ))) :
    let d (N : ℕ) : ℝ≥0 := ⟨freeLogGammaMesh N*m N,by unfold freeLogGammaMesh; positivity⟩
    TendstoInDistribution (fun N ω => scaledUnitFreePath (d N)
      (polygonalFreeWalk (freeLogGammaWalkStep N (initial N)) (m N) (freeLogGammaMesh N) 0 ω))
      atTop (scaledUnitBrownianPath L) (gammaRowLaw (1/2)) brownianPathLaw := by
  intro d
  let A := L+1
  have hA : (0:ℝ) < (A:ℝ) := by dsimp [A]; positivity
  have hLA : (L:ℝ) < A := by dsimp [A]; norm_num
  let n (N : ℕ) := max (m N) ⌈(A:ℝ)/freeLogGammaMesh N⌉₊
  have hδ (N : ℕ) : 0 < freeLogGammaMesh N := by unfold freeLogGammaMesh; positivity
  have hCover (N : ℕ) : (A:ℝ) ≤ freeLogGammaMesh N*n N := by
    rw [mul_comm]
    exact (div_le_iff₀ (hδ N)).1 ((Nat.le_ceil _).trans
      (by exact_mod_cast le_max_right (m N) ⌈(A:ℝ)/freeLogGammaMesh N⌉₊))
  let r (N : ℕ) : Set.Icc (0:ℝ) 1 := ⟨min 1 ((d N:ℝ)/A),le_min zero_le_one (by positivity),min_le_left _ _⟩
  let r₀ : Set.Icc (0:ℝ) 1 := ⟨(L:ℝ)/A,by positivity,(div_le_one hA).2 hLA.le⟩
  have hr : Tendsto r atTop (𝓝 r₀) := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun N => min 1 ((d N:ℝ)/A)) atTop (𝓝 ((L:ℝ)/A))
    have hmd : Tendsto (fun N => (d N:ℝ)) atTop (𝓝 (L:ℝ)) := hm
    have hh := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).min (hmd.div_const (A:ℝ))
    simpa only [min_eq_right ((div_le_one hA).2 hLA.le)] using hh
  let X (N : ℕ) := scaledUnitFreePath A ∘
    polygonalFreeWalk (freeLogGammaWalkStep N (initial N)) (n N) (freeLogGammaMesh N) 0
  have mX (N : ℕ) : Measurable (X N) := (ContinuousMap.continuous_precomp _).measurable.comp
    (measurable_polygonalFreeWalk _ (fun i => by unfold freeLogGammaWalkStep; fun_prop) _ _ _)
  have hX := tendstoInDistribution_freeLogGammaWalk_brownian initial n A hCover
  have hCut := tendstoInDistribution_unitPathLeftPrefix hX mX hr
  let Z (N : ℕ) := scaledUnitFreePath (d N) ∘
    polygonalFreeWalk (freeLogGammaWalkStep N (initial N)) (m N) (freeLogGammaMesh N) 0
  have hZ : ∀ᶠ N in atTop, (fun ω => unitPathLeftPrefix (r N) (X N ω)) =ᵐ[gammaRowLaw (1/2) N] Z N := by
    filter_upwards [hm.eventually_lt_const hLA] with N hN
    exact Eventually.of_forall fun ω => by
      ext u
      have hrN : (r N).val = (d N:ℝ)/A := min_eq_right ((div_le_one hA).2 hN.le)
      have ht (u : Set.Icc (0:ℝ) 1) : (d N:ℝ)*u.val ≤ freeLogGammaMesh N*m N :=
        mul_le_of_le_one_right (d N).property u.property.2
      change polygonalFreeWalk _ (n N) _ 0 ω ((A:ℝ)*((r N).val*u.val)) =
        polygonalFreeWalk _ (m N) _ 0 ω ((d N:ℝ)*u.val)
      rw [hrN,show (A:ℝ)*((d N:ℝ)/A*u.val) = (d N:ℝ)*u.val by field_simp]
      exact polygonalFreeWalk_eq_of_le_steps _ (le_max_left _ _) (hδ N) (ht u) ω
  have hLimit (p : C(ℝ≥0,ℝ)) : unitPathLeftPrefix r₀ (scaledUnitBrownianPath A p) = scaledUnitBrownianPath L p := by
    ext u
    change p (A*((r₀.val*u.val).toNNReal)) = p (L*u.val.toNNReal)
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal _ (mul_nonneg r₀.property.1 u.property.1),
      Real.coe_toNNReal _ u.property.1]
    change (A:ℝ)*(((L:ℝ)/A)*u.val) = (L:ℝ)*u.val
    field_simp
  have mZ (N : ℕ) : Measurable (Z N) := (ContinuousMap.continuous_precomp _).measurable.comp
    (measurable_polygonalFreeWalk _ (fun i => by unfold freeLogGammaWalkStep; fun_prop) _ _ _)
  have hCut' := hCut.congr (fun _ => EventuallyEq.rfl) (Eventually.of_forall hLimit)
  refine ⟨fun N => (mZ N).aemeasurable,hCut'.aemeasurable_limit,hCut'.tendsto.congr' ?_⟩
  exact hZ.mono (fun N hN => Subtype.ext (Measure.map_congr hN))

/-- The realized vector of finite free increments under the gamma row has
exactly the independent alternating increment product law. -/
theorem map_freeLogGammaWalkStep_vector (N m : ℕ) (initial : Bool) :
    (gammaRowLaw (1/2) N).map (fun ω (i : Fin m) => freeLogGammaWalkStep N initial i.val ω) =
      freeGammaIncrementProduct (max 1 (√(N:ℝ)+1/2)) initial m := by
  let a := max 1 (√(N:ℝ)+1/2)
  let inst (i : ℕ) : IsProbabilityMeasure ((fun _ : ℕ => gammaMeasure a 1) i) :=
    isProbabilityMeasure_gammaMeasure (zero_lt_one.trans_le (le_max_left _ _)) one_pos
  let f (i : ℕ) (x : ℝ) := freeLogGammaSign initial i*Real.log (x/a)
  have mf (i : ℕ) : Measurable (f i) := by unfold f; fun_prop
  have hi : iIndepFun (freeLogGammaWalkStep N initial) (gammaRowLaw (1/2) N) := by
    change iIndepFun (fun i ω => f i (ω i)) (Measure.infinitePi (fun _ : ℕ => gammaMeasure a 1))
    exact @iIndepFun_infinitePi _ _ _ _ _ (fun _ : ℕ => gammaMeasure a 1) inst f mf
  have hv := (hi.precomp (Fin.val_injective (n := m))).map_fun_eq_pi_map
    (fun i : Fin m => ((mf i.val).comp (measurable_pi_apply i.val)).aemeasurable)
  calc
    _ = Measure.pi (fun i : Fin m => (gammaRowLaw (1/2) N).map (freeLogGammaWalkStep N initial i.val)) := hv
    _ = _ := by simp_rw [map_freeLogGammaWalkStep,freeGammaIncrementProduct]

end HalfSpaceKPZ.Polymer
