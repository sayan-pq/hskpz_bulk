module

public import HalfSpaceKPZ.Polymer.PoissonDysonStaircaseEntranceLimit
public import HalfSpaceKPZ.Polymer.RankThreeDysonMarkedLimit

/-! # Weak convergence of visible Poisson Dyson cylinder tests at every rank -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped Classical NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

@[expose] def poissonDysonCeilingOfIndices {m : ℕ} (l : Fin m → ℤ) : OYParticleConfiguration m :=
  if h : (∀ i, 0≤l i) ∧ StrictMono (fun i ↦ (l i).toNat) then ⟨_,h.2⟩
  else oyConsecutiveParticleConfiguration m 0

/-- Decode the microscopic ranks of a ceiling cell. The fixed fallback is
used only on cells where the ordered Poisson measure gives zero mass. -/
@[expose] def poissonDysonCeilingConfiguration {m : ℕ} (N : ℕ) (t : ℝ) (y : Fin m → ℝ) :
    OYParticleConfiguration m := poissonDysonCeilingOfIndices (fun i ↦ oyPoissonSpatialGridRank N t (y i))

theorem measurable_poissonDysonCeilingConfiguration_test {m : ℕ} (N : ℕ) (t : ℝ)
    (F : OYParticleConfiguration m → ℝ) : Measurable (fun y ↦ F (poissonDysonCeilingConfiguration N t y)) := by
  have h (i : Fin m) : Measurable (fun y : Fin m → ℝ ↦ oyPoissonSpatialGridRank N t (y i)) := by
    have hEval : Measurable (fun y : Fin m → ℝ ↦ y i) := measurable_pi_apply i
    unfold oyPoissonSpatialGridRank
    exact ((hEval.const_mul (√(N:ℝ))).const_add ((N:ℝ)*t)).ceil
  exact (measurable_of_countable (F ∘ poissonDysonCeilingOfIndices)).comp (Measurable.of_eval h)

theorem poissonDysonCeilingConfiguration_center {m N : ℕ} (hN : 0 < N) (t : ℝ)
    (b : OYParticleConfiguration m) : poissonDysonCeilingConfiguration N t (poissonDysonCenter N t b) = b := by
  simp only [poissonDysonCeilingConfiguration,poissonSpatialGridRank_center hN,poissonDysonCeilingOfIndices,
    Int.natCast_nonneg,Int.toNat_natCast]
  rw [dite_eq_left ⟨fun _ ↦ trivial,b.strictMono⟩]

private theorem poissonDysonCeilingConfiguration_round {m N : ℕ} (hN : 0 < N) (t : ℝ) (y : Fin m → ℝ) :
    poissonDysonCeilingConfiguration N t (poissonDysonRound N t y) = poissonDysonCeilingConfiguration N t y := by
  have hs := (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  unfold poissonDysonCeilingConfiguration
  congr 1
  funext i
  unfold poissonDysonRound oyPoissonSpatialGridRank
  rw [mul_div_cancel₀ _ hs,show (N:ℝ)*t+(((⌈(N:ℝ)*t+√(N:ℝ)*y i⌉ : ℤ):ℝ)-(N:ℝ)*t)=
    (((⌈(N:ℝ)*t+√(N:ℝ)*y i⌉ : ℤ):ℝ)) by ring,Int.ceil_intCast]

theorem tendsto_poissonDysonCenter_poissonDysonCeilingConfiguration {m : ℕ} {t : ℝ} (ht : 0 < t)
    (y : Fin m → ℝ) (hy : StrictMono y) :
    Tendsto (fun N ↦ poissonDysonCenter N t (poissonDysonCeilingConfiguration N t y)) atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply (tendsto_oyPoissonSpatialGridRank_center t (y i)).congr'
  filter_upwards [eventually_poissonDysonCell_valid ht y hy] with N hN
  unfold poissonDysonCeilingConfiguration poissonDysonCeilingOfIndices
  rw [dite_eq_left hN]
  unfold poissonDysonCenter
  rw [show (((oyPoissonSpatialGridRank N t (y i)).toNat:ℕ):ℝ) =
    (oyPoissonSpatialGridRank N t (y i):ℝ) by exact_mod_cast Int.toNat_of_nonneg (hN.1 i)]

/-- Test finitely many visible rows of the lattice chain by successively
applying the exact floor-grid laws, starting from the rightmost observation. -/
@[expose] def poissonDysonVisibleGridTest {m : ℕ} (hm : 0 < m) (N : ℕ) :
    List (ℝ≥0 × ((Fin m → ℝ) →ᵇ ℝ)) → ℝ≥0 → OYParticleConfiguration m → ℝ
  | [],_,_ => 1
  | (t,G)::rest,s,a => if hs : s < t then
      ∫ y, G y * poissonDysonVisibleGridTest hm N rest t (poissonDysonCeilingConfiguration N t y)
        ∂(poissonDysonFloorEndpointLaw hm N hs a : Measure (Fin m → ℝ))
    else 0

/-- The matched visible test of the Brownian Dyson chain at strict dates. -/
@[expose] def brownianDysonVisibleGridTest {m : ℕ} :
    List (ℝ≥0 × ((Fin m → ℝ) →ᵇ ℝ)) → ℝ≥0 → (Fin m → ℝ) → ℝ
  | [],_,_ => 1
  | (t,G)::rest,s,x => if s < t then
      ∫ y, G y * brownianDysonVisibleGridTest rest t y ∂brownianDysonKernel ((t:ℝ)-(s:ℝ)).toNNReal x
    else 0

private theorem integral_mem_Icc_unit {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} (mg : Measurable g) (hg : ∀ y, g y ∈ Icc (0:ℝ) 1) : (∫ y, g y ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun y ↦ (hg y).1),?_⟩
  have hI : Integrable g μ := (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hg y).1]; exact (hg y).2)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hI (integrable_const (1:ℝ)) (fun y ↦ (hg y).2)

private theorem mul_mem_Icc_unit {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*b ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

/-- Each bounded unit-interval test preserves the range of its continuation. -/
theorem poissonDysonVisibleGridTest_mem_Icc {m : ℕ} (hm : 0 < m) (N : ℕ)
    (grid : List (ℝ≥0 × ((Fin m → ℝ) →ᵇ ℝ))) (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1)
    (s : ℝ≥0) (a : OYParticleConfiguration m) : poissonDysonVisibleGridTest hm N grid s a ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing s a with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    rw [poissonDysonVisibleGridTest]
    split
    · apply integral_mem_Icc_unit (G.measurable.mul
        (measurable_poissonDysonCeilingConfiguration_test N (t:ℝ) (poissonDysonVisibleGridTest hm N rest t)))
      exact fun y ↦ mul_mem_Icc_unit (hG _ List.mem_cons_self y)
        (ih (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)) t _)
    · exact ⟨le_rfl,zero_le_one⟩

/-- All visible grid tests converge from arbitrary diffusive moving
strictly ordered starting rows. -/
theorem tendsto_poissonDysonVisibleGridTest {m : ℕ} (hm : 0 < m)
    (grid : List (ℝ≥0 × ((Fin m → ℝ) →ᵇ ℝ))) (hGrid : grid.Pairwise (fun u v ↦ u.1 < v.1))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1)
    (s : ℝ≥0) (hs : ∀ p ∈ grid, s < p.1) (a : ℕ → OYParticleConfiguration m)
    (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N (s:ℝ) (a N)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ poissonDysonVisibleGridTest hm N grid s (a N)) atTop
      (𝓝 (brownianDysonVisibleGridTest grid s x)) := by
  induction grid generalizing s a x with
  | nil => exact tendsto_const_nhds
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    have hst := hs (t,G) List.mem_cons_self
    have hst' : (s:ℝ) < (t:ℝ) := NNReal.coe_lt_coe.mpr hst
    have ht : 0 < (t:ℝ) := lt_of_le_of_lt s.2 hst'
    have hNext := List.pairwise_cons.mp hGrid
    have hGr : ∀ p ∈ rest, ∀ y, p.2 y ∈ Icc (0:ℝ) 1 := fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
    have hRate (N) : (poissonDysonFloorEndpointLaw hm N hst (a N) : Measure (Fin m → ℝ)) =
        poissonDysonEndpointMeasure_atRate N (poissonDysonFloorRate N s t) (s:ℝ) (t:ℝ) (a N) := by
      rw [coe_poissonDysonFloorEndpointLaw,poissonDysonEndpointMeasure_atRate]
      simp_rw [oyPoissonDysonTransition_floorRate N hst]
    let V (N : ℕ) (y : Fin m → ℝ) := G y*poissonDysonVisibleGridTest hm N rest t
      (poissonDysonCeilingConfiguration N (t:ℝ) y)
    simp only [poissonDysonVisibleGridTest,dite_eq_left hst,brownianDysonVisibleGridTest,ite_eq_left hst,hRate]
    apply tendsto_integral_poissonDysonEndpointMeasure_varying_atRate hm
      hst' ht (fun N ↦ poissonDysonFloorRate N s t)
      (Eventually.of_forall fun N ↦ poissonDysonFloorRate_clock_bound N hst) a x hx ha V
      (fun y ↦ G y*brownianDysonVisibleGridTest rest t y) (C := 1)
    · intro N
      exact G.measurable.mul (measurable_poissonDysonCeilingConfiguration_test N (t:ℝ) _)
    · intro N y
      have h := mul_mem_Icc_unit (hG _ List.mem_cons_self y)
        (poissonDysonVisibleGridTest_mem_Icc hm N rest hGr t (poissonDysonCeilingConfiguration N (t:ℝ) y))
      change ‖V N y‖ ≤ 1
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    · intro y hy
      have hRound : Tendsto (fun N ↦ poissonDysonRound N (t:ℝ) y) atTop (𝓝 y) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_oyPoissonSpatialGridRank_center (t:ℝ) (y i)
      have hRest := ih hNext.2 hGr t hNext.1 (fun N ↦ poissonDysonCeilingConfiguration N (t:ℝ) y)
        y hy (tendsto_poissonDysonCenter_poissonDysonCeilingConfiguration ht y hy)
      apply ((G.continuous.continuousAt.tendsto.comp hRound).mul hRest).congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      simp only [V,poissonDysonCeilingConfiguration_round hN,Function.comp_apply]

/-- At an actual microscopic staircase, the first cut has the entrance
law and each continuation uses the checked strict-start Dyson limit. -/
theorem tendsto_poissonDysonVisibleGridTest_staircase {m : ℕ} (hm : 0<m)
    {t : ℝ≥0} (ht : 0 < t) (G : (Fin m → ℝ) →ᵇ ℝ)
    (rest : List (ℝ≥0 × ((Fin m → ℝ) →ᵇ ℝ)))
    (hGrid : ((t,G)::rest).Pairwise (fun u v ↦ u.1 < v.1))
    (hG : ∀ p ∈ ((t,G)::rest), ∀ y, p.2 y ∈ Icc (0:ℝ) 1)
    (a : OYParticleConfiguration m) (ha : a.level = Fin.val) :
    Tendsto (fun N ↦ poissonDysonVisibleGridTest hm N ((t,G)::rest) 0 a) atTop
      (𝓝 (∫ y, G y * brownianDysonVisibleGridTest rest t y
        ∂(brownianDysonOrderedEntranceLaw (n := m) ht : Measure (Fin m → ℝ)))) := by
  have hT : 0 < (t:ℝ) := NNReal.coe_pos.mpr ht
  have hNext := List.pairwise_cons.mp hGrid
  have hGr : ∀ p ∈ rest, ∀ y, p.2 y ∈ Icc (0:ℝ) 1 := fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
  let V (N : ℕ) (y : Fin m → ℝ) := G y*poissonDysonVisibleGridTest hm N rest t
    (poissonDysonCeilingConfiguration N (t:ℝ) y)
  simp only [poissonDysonVisibleGridTest,dite_eq_left ht]
  apply tendsto_integral_poissonDysonFloorEndpointLaw_staircase_varying hm ht a ha V
    (fun y ↦ G y * brownianDysonVisibleGridTest rest t y) (C := 1)
  · intro N
    exact G.measurable.mul (measurable_poissonDysonCeilingConfiguration_test N (t:ℝ) _)
  · intro N y
    have h := mul_mem_Icc_unit (hG _ List.mem_cons_self y)
      (poissonDysonVisibleGridTest_mem_Icc hm N rest hGr t (poissonDysonCeilingConfiguration N (t:ℝ) y))
    change ‖V N y‖ ≤ 1
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  · intro y hy
    have hRound : Tendsto (fun N ↦ poissonDysonRound N (t:ℝ) y) atTop (𝓝 y) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_oyPoissonSpatialGridRank_center (t:ℝ) (y i)
    have hRest := tendsto_poissonDysonVisibleGridTest hm rest hNext.2 hGr t hNext.1
      (fun N ↦ poissonDysonCeilingConfiguration N (t:ℝ) y) y hy
      (tendsto_poissonDysonCenter_poissonDysonCeilingConfiguration hT y hy)
    apply ((G.continuous.continuousAt.tendsto.comp hRound).mul hRest).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    simp only [V,poissonDysonCeilingConfiguration_round hN,Function.comp_apply]

end HalfSpaceKPZ.Polymer
