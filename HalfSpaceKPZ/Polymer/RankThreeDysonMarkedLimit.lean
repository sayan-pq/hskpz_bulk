module

public import HalfSpaceKPZ.Polymer.PoissonDysonEndpointExpectation
public import HalfSpaceKPZ.Polymer.TropicalRankThreePoissonGrid
public import HalfSpaceKPZ.Polymer.TropicalRankThreeFiberProbabilityLimit
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap

/-! # Joint convergence of the visible endpoint and its uniform hidden fiber -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped Classical ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

@[expose] def rankThreeMesh (N : ℕ) : ℝ := (√((max N 1 : ℕ):ℝ))⁻¹

/-- The uniform hidden mesh law at the upper row selected by a ceiling
cell. The staircase is removed before taking the finite fiber. -/
def rankThreePoissonHiddenLaw (N : ℕ) (t : ℝ) (y : Fin 3 → ℝ) : ProbabilityMeasure RankThreeHidden :=
  let l i := oyPoissonSpatialGridRank N t (y i)
  let h := rankThreeMesh N
  rankThreeDiscreteHiddenLaw h (-((N:ℝ)*t)*h) (l 2-2) (l 1-1) (l 0)

theorem measurable_poissonSpatialGridRank (N : ℕ) (t : ℝ) (i : Fin 3) :
    Measurable (fun y : Fin 3 → ℝ ↦ oyPoissonSpatialGridRank N t (y i)) := by
  have hEval : Measurable (fun y : Fin 3 → ℝ ↦ y i) := measurable_pi_apply i
  unfold oyPoissonSpatialGridRank
  exact (((hEval.const_mul (√(N:ℝ))).const_add ((N:ℝ)*t))).ceil

private theorem measurable_integral_rankThreePoissonHiddenLaw (N : ℕ) (t : ℝ)
    (F : BoundedContinuousFunction RankThreeHidden ℝ) :
    Measurable (fun y ↦ ∫ z, F z ∂(rankThreePoissonHiddenLaw N t y : Measure RankThreeHidden)) := by
  let G (l : Fin 3 → ℤ) := ∫ z, F z ∂(rankThreeDiscreteHiddenLaw (rankThreeMesh N)
    (-((N:ℝ)*t)*rankThreeMesh N) (l 2-2) (l 1-1) (l 0) : Measure RankThreeHidden)
  exact (measurable_of_countable G).comp (Measurable.of_eval (measurable_poissonSpatialGridRank N t))

/-- The hidden fiber law converges at every moving upper query with a
strict limiting row. The indices may pass through any diverging mesh subsequence. -/
theorem tendsto_rankThreePoissonHiddenLaw {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (t : ℝ) (yN : ℕ → Fin 3 → ℝ) (y : Fin 3 → ℝ) (hy : StrictMono y)
    (hY : Tendsto yN atTop (𝓝 y)) :
    Tendsto (fun N ↦ rankThreePoissonHiddenLaw (n N) t (yN N)) atTop
      (𝓝 (rankThreeContinuumHiddenLaw (hy (by decide : (1:Fin 3)<2)) (hy (by decide : (0:Fin 3)<1)))) := by
  let h (N : ℕ) := rankThreeMesh (n N)
  let s (N : ℕ) := -((n N:ℝ)*t)*h N
  let l (N : ℕ) (i : Fin 3) := oyPoissonSpatialGridRank (n N) t (yN N i)
  have hpos (N : ℕ) : 0<h N := by
    unfold h rankThreeMesh
    exact inv_pos.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))))
  have hInv : Tendsto (fun N ↦ (√(n N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have hMesh : ∀ᶠ N in atTop, h N=(√(n N:ℝ))⁻¹ := by
    filter_upwards [hn.eventually_ge_atTop 1] with N hN
    simp only [h,rankThreeMesh,max_eq_left hN]
  have hzero : Tendsto h atTop (𝓝 0) := hInv.congr' (hMesh.mono fun _ h ↦ h.symm)
  have hR (i : Fin 3) : Tendsto (fun N ↦ poissonDysonRound (n N) t (yN N) i-yN N i) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hInv
    filter_upwards [hn.eventually_gt_atTop 0] with N hN
    simpa only [sub_zero,Real.norm_eq_abs] using abs_poissonDysonRound_sub_le hN t (yN N) i
  have hCentered (i : Fin 3) : Tendsto (fun N ↦ poissonDysonRound (n N) t (yN N) i) atTop (𝓝 (y i)) := by
    simpa only [sub_add_cancel,zero_add] using (hR i).add (tendsto_pi_nhds.mp hY i)
  have hCoord (i : Fin 3) : Tendsto (fun N ↦ rankThreeAffineCoordinate (h N) (s N) (l N i-i.val))
      atTop (𝓝 (y i)) := by
    have hT := (hCentered i).sub (hzero.const_mul (i.val:ℝ))
    rw [mul_zero,sub_zero] at hT
    apply hT.congr'
    filter_upwards [hMesh] with N hN
    simp only [rankThreeAffineCoordinate,s,poissonDysonRound,hN,l,Int.cast_sub,Int.cast_natCast,div_eq_mul_inv]
    ring
  have h₂ := hCoord (2:Fin 3)
  have h₁ := hCoord (1:Fin 3)
  have h₀ := hCoord (0:Fin 3)
  change Tendsto (fun N ↦ rankThreeAffineCoordinate (h N) (s N) (l N 2-2)) atTop (𝓝 (y 2)) at h₂
  change Tendsto (fun N ↦ rankThreeAffineCoordinate (h N) (s N) (l N 1-1)) atTop (𝓝 (y 1)) at h₁
  change Tendsto (fun N ↦ rankThreeAffineCoordinate (h N) (s N) (l N 0-0)) atTop (𝓝 (y 0)) at h₀
  simp only [sub_zero] at h₀
  unfold rankThreePoissonHiddenLaw
  exact tendsto_rankThreeDiscreteHiddenLaw hpos hzero h₂ h₁ h₀ (hy (by decide)) (hy (by decide))

/-- The continuum fiber average at an ordered visible row. The zero
extension outside ordered rows is only for measurable integration. -/
@[expose] def rankThreeContinuumFiberTest (F : BoundedContinuousFunction RankThreeHidden ℝ) (y : Fin 3 → ℝ) : ℝ :=
  if StrictMono y then
    (∫ z in rankThreeHiddenFiber (y 2) (y 1) (y 0), F z)/((y 2-y 1)*(y 1-y 0)*(y 2-y 0)/2)
  else 0

theorem rankThreeContinuumFiberTest_eq (F : BoundedContinuousFunction RankThreeHidden ℝ) (y : Fin 3 → ℝ)
    (hy : StrictMono y) : rankThreeContinuumFiberTest F y =
      ∫ z, F z ∂(rankThreeContinuumHiddenLaw (hy (by decide : (1:Fin 3)<2))
        (hy (by decide : (0:Fin 3)<1)) : Measure RankThreeHidden) := by
  rw [rankThreeContinuumFiberTest,ite_eq_left hy,integral_rankThreeContinuumHiddenLaw,
    volume_real_rankThreeHiddenFiber (hy (by decide : (1:Fin 3)<2)) (hy (by decide : (0:Fin 3)<1))]

private theorem measurableSet_rankThreeStrictRows : MeasurableSet {y : Fin 3 → ℝ | StrictMono y} := by
  simp only [Fin.strictMono_iff_lt_succ,Fin.forall_fin_two]
  change MeasurableSet ({y : Fin 3 → ℝ | y 0<y 1} ∩ {y : Fin 3 → ℝ | y 1<y 2})
  have hm (i : Fin 3) : Measurable (fun y : Fin 3 → ℝ ↦ y i) := measurable_pi_apply i
  exact (measurableSet_lt (hm 0) (hm 1)).inter (measurableSet_lt (hm 1) (hm 2))

theorem measurable_rankThreeContinuumFiberTest (F : BoundedContinuousFunction RankThreeHidden ℝ) :
    Measurable (rankThreeContinuumFiberTest F) := by
  let P := (Fin 3 → ℝ) × RankThreeHidden
  have hY (i : Fin 3) : Measurable (fun p : P ↦ p.1 i) := (measurable_pi_apply i).comp measurable_fst
  have hS : MeasurableSet {p : P | p.2 ∈ rankThreeHiddenFiber (p.1 2) (p.1 1) (p.1 0)} := by
    unfold rankThreeHiddenFiber
    exact (measurableSet_le (hY 0) measurable_snd.snd.fst).inter
      ((measurableSet_le measurable_snd.snd.fst (hY 1)).inter
      ((measurableSet_le (hY 1) measurable_snd.fst).inter
      ((measurableSet_le measurable_snd.fst (hY 2)).inter
      ((measurableSet_le measurable_snd.snd.fst measurable_snd.snd.snd).inter
       (measurableSet_le measurable_snd.snd.snd measurable_snd.fst)))))
  have hInt : Measurable (fun y : Fin 3 → ℝ ↦ ∫ z in rankThreeHiddenFiber (y 2) (y 1) (y 0), F z) := by
    simp_rw [← integral_indicator (measurableSet_rankThreeHiddenFiber _ _ _)]
    exact ((F.measurable.comp measurable_snd).indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  unfold rankThreeContinuumFiberTest
  exact Measurable.ite measurableSet_rankThreeStrictRows (hInt.div (by fun_prop)) measurable_const

private theorem ae_strictMono_brownianDysonEndpointLaw {T : ℝ≥0} (hT : 0<T) {x : Fin 3 → ℝ}
    (hx : StrictMono x) : ∀ᵐ y ∂(brownianDysonEndpointLaw hT x : Measure (Fin 3 → ℝ)), StrictMono y := by
  rw [coe_brownianDysonEndpointLaw,brownianDysonKernel_apply_of_strictMono _ hx,ae_iff]
  change (volume.withDensity (brownianDysonDensity T x)) ({y : Fin 3 → ℝ | StrictMono y}ᶜ) = 0
  rw [withDensity_apply _ measurableSet_rankThreeStrictRows.compl]
  calc
    _ = ∫⁻ _y in ({y : Fin 3 → ℝ | StrictMono y}ᶜ), (0:ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_rankThreeStrictRows.compl
        (fun y hy ↦ by simp only [brownianDysonDensity,ite_eq_right (show ¬StrictMono y from hy)])
    _ = 0 := lintegral_zero

/-- The ceiling rank recovers the integer particle at its exact centered atom. -/
theorem poissonSpatialGridRank_center {m N : ℕ} (hN : 0<N) (t : ℝ)
    (b : OYParticleConfiguration m) (i : Fin m) :
    oyPoissonSpatialGridRank N t (poissonDysonCenter N t b i) = (b.level i:ℤ) := by
  have hS : √(N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  unfold oyPoissonSpatialGridRank poissonDysonCenter
  rw [mul_div_cancel₀ _ hS,show (N:ℝ)*t+((b.level i:ℝ)-(N:ℝ)*t)=(b.level i:ℝ) by ring]
  simpa only [Int.cast_natCast] using Int.ceil_intCast (b.level i:ℤ)

theorem integral_rankThreePoissonHiddenLaw_center {N : ℕ} (hN : 0<N) (t : ℝ)
    (b : OYParticleConfiguration 3) (F : BoundedContinuousFunction RankThreeHidden ℝ) :
    (∫ z, F z ∂(rankThreePoissonHiddenLaw N t (poissonDysonCenter N t b) : Measure RankThreeHidden)) =
      rankThreeFiberMean b (fun q ↦ F (rankThreeAffineHidden (rankThreeMesh N) (-((N:ℝ)*t)*rankThreeMesh N) q)) := by
  have hFib : (rankThreeParticleFiber b).Nonempty := by
    have h := twice_card_rankThreeParticleFiber b
    have hp := oyParticleVandermonde_pos b
    apply Finset.card_pos.mp
    exact Nat.cast_pos.mp (by linarith : (0:ℝ)<(rankThreeParticleFiber b).card)
  unfold rankThreePoissonHiddenLaw
  simp only [poissonSpatialGridRank_center hN]
  unfold rankThreeFiberMean
  apply integral_rankThreeDiscreteHiddenLaw_of_nonempty
  exact hFib

/-- Exact joint expectation in one grouped microscopic interval, with a
uniform initial hidden fiber and a unit-bounded visible and terminal hidden test. -/
theorem integral_rankThreeDysonFloorMarkedEndpoint {N : ℕ} (hN : 0<N) {s t : ℝ≥0} (hst : s<t)
    (a : OYParticleConfiguration 3) (G : (Fin 3 → ℝ) → ℝ)
    (F : BoundedContinuousFunction RankThreeHidden ℝ)
    (mG : Measurable G) (hG : ∀ y, G y ∈ Icc (0:ℝ) 1) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1) :
    (∫ y, G y*(∫ z, F z ∂(rankThreePoissonHiddenLaw N (t:ℝ) y : Measure RankThreeHidden))
      ∂(poissonDysonFloorEndpointLaw (by decide) N hst a : Measure (Fin 3 → ℝ))) =
    rankThreeFiberMean a (rankThreePoissonWordStep
      (3*(poissonDriverVertex N t-poissonDriverVertex N s:ℕ))
      (fun q ↦ G (fun i ↦ ((rankThreeUpperParticleLevels q i:ℝ)-(N:ℝ)*(t:ℝ))/√(N:ℝ)) *
        F (rankThreeAffineHidden (rankThreeMesh N) (-((N:ℝ)*(t:ℝ))*rankThreeMesh N) q))) := by
  let H (y : Fin 3 → ℝ) := ∫ z, F z ∂(rankThreePoissonHiddenLaw N (t:ℝ) y : Measure RankThreeHidden)
  have hH (y) : H y ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun z ↦ (hF z).1),?_⟩
    have hI := F.integrable (μ := (rankThreePoissonHiddenLaw N (t:ℝ) y : Measure RankThreeHidden))
    simpa only [H,integral_const,probReal_univ,one_smul] using
      integral_mono hI (integrable_const (1:ℝ)) (fun z ↦ (hF z).2)
  have hMul {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      a*b ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  have hRate : (poissonDysonFloorEndpointLaw (by decide) N hst a : Measure (Fin 3 → ℝ)) =
      poissonDysonEndpointMeasure_atRate N (poissonDysonFloorRate N s t) (s:ℝ) (t:ℝ) a := by
    rw [coe_poissonDysonFloorEndpointLaw,poissonDysonEndpointMeasure_atRate]
    simp_rw [oyPoissonDysonTransition_floorRate N hst]
  rw [hRate,
    integral_poissonDysonEndpointMeasure_atRate (by decide) N _ (NNReal.coe_le_coe.mpr hst.le) a (fun y ↦ G y*H y)
      (mG.mul (measurable_integral_rankThreePoissonHiddenLaw N (t:ℝ) F))
      (fun y ↦ hMul (hG y) (hH y))]
  rw [rankThreeFiberMean_poissonWordStep _ _ _ (fun q ↦ hMul (hG _) (hF _))]
  have hClock : (3:ℝ≥0)*poissonDysonFloorRate N s t*((t:ℝ)-(s:ℝ)).toNNReal =
      3*(poissonDriverVertex N t-poissonDriverVertex N s:ℕ) := by
    have hDiff : ((t:ℝ)-(s:ℝ)).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))).ne'
    rw [poissonDysonFloorRate,mul_assoc,div_mul_cancel₀ _ hDiff]
  change oyPoissonizedDyson ((3:ℝ≥0)*poissonDysonFloorRate N s t*((t:ℝ)-(s:ℝ)).toNNReal) _ a = _
  rw [hClock]
  congr 1
  funext b
  unfold H
  rw [integral_rankThreePoissonHiddenLaw_center hN]
  unfold rankThreeFiberMean
  rw [← mul_div_assoc,Finset.mul_sum]
  refine congrArg (fun u : ℝ ↦ u / ((rankThreeParticleFiber b).card:ℝ)) (Finset.sum_congr rfl ?_)
  intro q hq
  simp only [rankThreeUpperParticleLevels_eq_of_mem_fiber b hq]
  unfold poissonDysonCenter
  rfl

/-- Joint limit of a bounded visible endpoint test and a bounded
terminal hidden-row test, from any moving strictly ordered start. -/
theorem tendsto_rankThreeDysonFloorMarkedEndpoint {s t : ℝ≥0} (hst : s<t)
    (a : ℕ → OYParticleConfiguration 3) (x : Fin 3 → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N (s:ℝ) (a N)) atTop (𝓝 x))
    (G : BoundedContinuousFunction (Fin 3 → ℝ) ℝ) (F : BoundedContinuousFunction RankThreeHidden ℝ) :
    Tendsto (fun N ↦ ∫ y, G y*(∫ z, F z ∂(rankThreePoissonHiddenLaw N (t:ℝ) y : Measure RankThreeHidden))
      ∂(poissonDysonFloorEndpointLaw (by decide) N hst (a N) : Measure (Fin 3 → ℝ))) atTop
      (𝓝 (∫ y, G y*rankThreeContinuumFiberTest F y ∂brownianDysonKernel ((t:ℝ)-(s:ℝ)).toNNReal x)) := by
  let hT : 0<((t:ℝ)-(s:ℝ)).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))
  rw [← coe_brownianDysonEndpointLaw hT x]
  apply HalfSpaceKPZ.tendsto_integral_of_ae_varying_continuous
    (tendsto_poissonDysonFloorEndpointLaw (by decide) hst a x hx ha)
    (mF := fun N ↦ G.measurable.mul (measurable_integral_rankThreePoissonHiddenLaw N (t:ℝ) F))
    (mf := G.measurable.mul (measurable_rankThreeContinuumFiberTest F)) (hB := mul_nonneg (norm_nonneg G) (norm_nonneg F))
  · filter_upwards [ae_strictMono_brownianDysonEndpointLaw hT hx] with y hy
    change Tendsto (fun p : ℕ × (Fin 3 → ℝ) ↦ G p.2 *
      ∫ z, F z ∂(rankThreePoissonHiddenLaw p.1 (t:ℝ) p.2 : Measure RankThreeHidden))
      (atTop ×ˢ 𝓝 y) (𝓝 (G y*rankThreeContinuumFiberTest F y))
    apply tendsto_iff_seq_tendsto.mpr
    intro p hp
    have hN := tendsto_fst.comp hp
    have hY := tendsto_snd.comp hp
    have hHidden := tendsto_rankThreePoissonHiddenLaw hN (t:ℝ) (fun N ↦ (p N).2) y hy hY
    have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hHidden F
    rw [rankThreeContinuumFiberTest_eq F y hy]
    exact (G.continuous.continuousAt.tendsto.comp hY).mul hF
  · intro N y
    change ‖G y*(∫ z, F z ∂(rankThreePoissonHiddenLaw N (t:ℝ) y : Measure RankThreeHidden))‖≤_
    rw [norm_mul]
    refine mul_le_mul (G.norm_coe_le_norm y) ?_ (norm_nonneg _) (norm_nonneg _)
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (rankThreePoissonHiddenLaw N (t:ℝ) y : Measure RankThreeHidden))
        (ae_of_all _ F.norm_coe_le_norm))
  · intro y
    change ‖G y*rankThreeContinuumFiberTest F y‖≤_
    rw [norm_mul]
    refine mul_le_mul (G.norm_coe_le_norm y) ?_ (norm_nonneg _) (norm_nonneg _)
    by_cases hy : StrictMono y
    · rw [rankThreeContinuumFiberTest_eq F y hy]
      simpa only [probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := (rankThreeContinuumHiddenLaw
          (hy (by decide : (1:Fin 3)<2)) (hy (by decide : (0:Fin 3)<1)) : Measure RankThreeHidden))
          (ae_of_all _ F.norm_coe_le_norm))
    · simp [rankThreeContinuumFiberTest,hy]

end HalfSpaceKPZ.Polymer
