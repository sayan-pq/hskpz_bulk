module

public import HalfSpaceKPZ.Polymer.PoissonCompactDriver
public import HalfSpaceKPZ.Probability.PoissonDriverEvaluationLimit
public import HalfSpaceKPZ.Probability.Limits

/-! # Compact Poisson driver limits from the microscopic floor grid -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The path evaluation at the left microscopic vertex of the query. -/
@[expose] def poissonCenteredRankedFloor {Ω : Type*} {d : ℕ} (N : ℕ)
    (Z : Fin (d+1) → ℕ → Ω → ℕ) (x : Fin (d+1) × ℝ) (ω : Ω) : ℝ :=
  poissonCenteredGrid N (Z x.1) ⌊(N:ℝ)*max 0 x.2⌋ ω

theorem measurable_poissonCenteredRankedFloor {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (N : ℕ) (Z : Fin (d+1) → ℕ → Ω → ℕ) (mZ : ∀ i j, Measurable (Z i j))
    (x : Fin (d+1) × ℝ) :
    Measurable (poissonCenteredRankedFloor N Z x) := by
  unfold poissonCenteredRankedFloor poissonCenteredGrid
  exact ((((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp
    (mZ x.1 ⌊(N:ℝ)*max 0 x.2⌋.toNat)).sub_const _).div_const _)

/-- Weak convergence on the finite floor grids suffices for compact-open
convergence of the polygonal Poisson drivers. -/
theorem tendsto_poissonCenteredRankedDriverLaw_of_floorFdd
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (hNInf : Tendsto N atTop atTop)
    (μ : ℕ → ProbabilityMeasure Ω) (Z : ℕ → Fin (d+1) → ℕ → Ω → ℕ)
    (mZ : ∀ n i j, Measurable (Z n i j))
    (hMono : ∀ n i, ∀ᵐ ω ∂(μ n : Measure Ω), Monotone (fun j ↦ Z n i j ω))
    (hInc : ∀ n i j k, j ≤ k →
      HasLaw (fun ω ↦ Z n i k ω-Z n i j ω) (poissonMeasure ((k-j:ℕ):ℝ≥0)) (μ n : Measure Ω))
    {ν : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ)}
    (hFloor : ∀ S : Finset (Fin (d+1) × ℝ),
      Tendsto (fun n ↦ (μ n).map (fun ω (x : S) ↦ poissonCenteredRankedFloor (N n) (Z n) x.val ω))
        atTop (𝓝 (ν.map (fun f ↦ S.restrict (⇑f))))) :
    Tendsto (fun n ↦ (μ n).map (poissonCenteredRankedDriver (N n) (Z n))) atTop (𝓝 ν) := by
  apply tendsto_poissonCenteredRankedDriverLaw_of_fdd N hN μ Z mZ hMono hInc
  intro S
  let F (n : ℕ) (ω : Ω) (x : S) := poissonCenteredRankedFloor (N n) (Z n) x.val ω
  let G (n : ℕ) (ω : Ω) (x : S) := poissonCenteredRankedDriver (N n) (Z n) ω x.val
  let H (f : C(Fin (d+1) × ℝ,ℝ)) := S.restrict (⇑f)
  have mF (n : ℕ) : Measurable (F n) :=
    Measurable.of_eval fun x ↦ measurable_poissonCenteredRankedFloor (N n) (Z n) (mZ n) x.val
  have mH : Measurable H :=
    Measurable.of_eval fun x ↦ ContinuousMap.measurable_eval x.val
  have mG (n : ℕ) : Measurable (G n) := mH.comp (measurable_poissonCenteredRankedDriver (N n) (Z n) (mZ n))
  let _ (n : ℕ) : IsProbabilityMeasure (μ n : Measure Ω) := (μ n).2
  let _ : IsProbabilityMeasure (ν : Measure C(Fin (d+1) × ℝ,ℝ)) := ν.2
  have hBase : TendstoInDistribution F atTop H (fun n ↦ (μ n : Measure Ω)) (ν : Measure _) :=
    ⟨fun n ↦ (mF n).aemeasurable,mH.aemeasurable,hFloor S⟩
  have hPoly := tendstoInDistribution_of_coupled_dist (Y := G) hBase mF mG ?_
  · have he (n : ℕ) : ((μ n).map (poissonCenteredRankedDriver (N n) (Z n))).map H = (μ n).map (G n) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
        Measure.map_map mH (measurable_poissonCenteredRankedDriver (N n) (Z n) (mZ n))]
      rfl
    change Tendsto (fun n ↦ ((μ n).map (poissonCenteredRankedDriver (N n) (Z n))).map H)
      atTop (𝓝 (ν.map H))
    simp_rw [he]
    exact hPoly.tendsto
  intro δ hδ
  let W (n : ℕ) := 715*(((N n):ℝ)⁻¹)^(1/2:ℝ)
  let A (n : ℕ) := W n^8/(δ/2)^8
  have hA₀ (n : ℕ) : 0 ≤ A n := by unfold A; positivity
  have hBound (n : ℕ) (x : S) :
      (μ n : Measure Ω).real {ω | δ ≤ dist (F n ω x) (G n ω x)} ≤ A n := by
    let _ : Fact (1 ≤ (8:ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨L,hL,hLW⟩ := hasLpIncrement_poissonCenteredPolygonal_floor (hN n)
      (Z n x.val.1) (mZ n x.val.1) (hMono n x.val.1) (hInc n x.val.1) (le_max_left 0 x.val.2)
    have hMark := measure_lt_dist_le_of_ae_eq_Lp (k := 8) (by decide) L hL
      (show 0 < δ/2 by positivity)
    have hSub : {ω | δ ≤ dist (F n ω x) (G n ω x)} ⊆ {ω | δ/2 < dist (G n ω x) (F n ω x)} := by
      intro ω hω
      change δ/2 < dist (G n ω x) (F n ω x)
      rw [dist_comm]
      exact (half_lt_self hδ).trans_le hω
    have hμ : (μ n : Measure Ω) {ω | δ ≤ dist (F n ω x) (G n ω x)} ≤ ENNReal.ofReal (A n) := by
      refine (measure_mono hSub).trans (hMark.trans (ENNReal.ofReal_le_ofReal ?_))
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg L) hLW _) (by positivity)
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq (ENNReal.toReal_ofReal (hA₀ n)))
  have hAll (n : ℕ) : (μ n : Measure Ω).real {ω | δ ≤ dist (F n ω) (G n ω)} ≤ (Fintype.card S:ℝ)*A n := by
    have hSub : {ω | δ ≤ dist (F n ω) (G n ω)} ⊆ ⋃ x : S, {ω | δ ≤ dist (F n ω x) (G n ω x)} := by
      intro ω hω
      by_contra hNo
      have hLt : dist (F n ω) (G n ω) < δ := (dist_pi_lt_iff hδ).mpr (fun x ↦ lt_of_not_ge
        (fun h ↦ hNo (mem_iUnion.mpr ⟨x,h⟩)))
      exact (not_lt_of_ge hω) hLt
    refine (measureReal_mono hSub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    simpa using (Finset.sum_le_sum (s := univ) fun x _ ↦ hBound n x)
  have hRoot : Tendsto W atTop (𝓝 0) := by
    have hNR : Tendsto (fun n : ℕ ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hNInf
    have hi := tendsto_inv_atTop_zero.comp hNR
    have h := (Real.continuousAt_rpow_const 0 (1/2:ℝ) (Or.inr (by norm_num))).tendsto.comp hi
    simpa only [W,Function.comp_def,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),mul_zero] using h.const_mul 715
  have hLim : Tendsto (fun n ↦ (Fintype.card S:ℝ)*A n) atTop (𝓝 0) := by
    simpa only [A,zero_pow (by decide : (8:ℕ) ≠ 0),zero_div,mul_zero] using
      ((hRoot.pow 8).div_const ((δ/2)^8)).const_mul (Fintype.card S:ℝ)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hAll hLim

end HalfSpaceKPZ.Polymer
