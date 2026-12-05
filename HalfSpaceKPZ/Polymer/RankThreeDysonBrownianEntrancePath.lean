module

public import HalfSpaceKPZ.Polymer.RankThreeDysonBrownianLaw
public import HalfSpaceKPZ.Polymer.TropicalRankThreeStrictStartApproximation
public import HalfSpaceKPZ.Polymer.TropicalRankThreeBrownianOriginLimit
public import HalfSpaceKPZ.Polymer.BrownianDysonRankThreeEntranceLimit
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Exact marked finite-dimensional Dyson law of the zero-start sweep -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

private theorem rankThreeContinuumHiddenLaw_congr {A B C A' B' C' : ℝ}
    (h₁ : B < A) (h₂ : C < B) (h₁' : B' < A') (h₂' : C' < B')
    (hA : A = A') (hB : B = B') (hC : C = C') :
    rankThreeContinuumHiddenLaw h₁ h₂ = rankThreeContinuumHiddenLaw h₁' h₂' := by
  subst A' B' C'
  rfl

/-- The actual zero-start Brownian rank-three tropical sweep. -/
@[expose] def tropicalRankThreeBrownianZeroPathLaw : ProbabilityMeasure C(ℝ,TropicalRankThreeCoordinates) :=
  ((ProbabilityMeasure.prod (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure TropicalRankThreeCoordinates)
    (brownianRankedDriverLaw 2))).map tropicalRankThreePackedPath

/-- The backward Dyson cylinder test is measurable at any earlier row. -/
theorem measurable_rankThreeBrownianGridFiberTest (F : RankThreeHidden →ᵇ ℝ)
    (grid : List (ℝ≥0 × ((Fin 3 → ℝ) →ᵇ ℝ))) (s : ℝ≥0) :
    Measurable (rankThreeBrownianGridFiberTest F grid s) := by
  induction grid generalizing s with
  | nil => exact measurable_rankThreeContinuumFiberTest F
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    by_cases hst : s<t
    · have hK : IsMarkovKernel (brownianDysonKernel (n := 3) ((t:ℝ)-(s:ℝ)).toNNReal) :=
        isMarkovKernel_brownianDysonKernel (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)))
      have hMeas : Measurable (fun y ↦ G y * rankThreeBrownianGridFiberTest F rest t y) :=
        G.measurable.mul (ih t)
      simpa only [rankThreeBrownianGridFiberTest,ite_eq_left hst] using
        (hMeas.stronglyMeasurable.integral_kernel
          (κ := brownianDysonKernel (n := 3) ((t:ℝ)-(s:ℝ)).toNNReal)).measurable
    · simp [rankThreeBrownianGridFiberTest,hst,measurable_const]

/-- Applying Markov transitions and tests in `[0,1]` preserves that range. -/
theorem rankThreeBrownianGridFiberTest_mem_Icc (F : RankThreeHidden →ᵇ ℝ)
    (hF : ∀ z, F z ∈ Icc (0:ℝ) 1) (grid : List (ℝ≥0 × ((Fin 3 → ℝ) →ᵇ ℝ)))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (s : ℝ≥0) (y : Fin 3 → ℝ) :
    rankThreeBrownianGridFiberTest F grid s y ∈ Icc (0:ℝ) 1 := by
  have hInt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f : Ω → ℝ} (mf : Measurable f) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
      (∫ x, f x ∂μ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg fun x ↦ (hf x).1,?_⟩
    have hI : Integrable f μ := (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]; exact (hf x).2)
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hI (integrable_const (1:ℝ)) (fun x ↦ (hf x).2)
  induction grid generalizing s y with
  | nil =>
    change rankThreeContinuumFiberTest F y ∈ Icc (0:ℝ) 1
    by_cases hy : StrictMono y
    · rw [rankThreeContinuumFiberTest_eq F y hy]
      exact hInt F.measurable hF
    · simp [rankThreeContinuumFiberTest,hy]
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    by_cases hst : s<t
    · have hK : IsMarkovKernel (brownianDysonKernel (n := 3) ((t:ℝ)-(s:ℝ)).toNNReal) :=
        isMarkovKernel_brownianDysonKernel (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)))
      rw [rankThreeBrownianGridFiberTest,ite_eq_left hst]
      apply hInt (G.measurable.mul (measurable_rankThreeBrownianGridFiberTest F rest t))
      intro z
      have h₀ := hG _ List.mem_cons_self z
      have h₁ := ih (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)) t z
      exact ⟨mul_nonneg h₀.1 h₁.1,(mul_le_of_le_one_right h₀.1 h₁.2).trans h₀.2⟩
    · simp [rankThreeBrownianGridFiberTest,hst]

/-- The zero-start Brownian tropical path has the exact rank-three Dyson
entrance on the first positive cut and the Dyson transition at each later
cut, with uniform hidden-fiber testing at the last cut. -/
theorem integral_tropicalRankThreeBrownianZeroPathLaw_dysonGrid
    (F : RankThreeHidden →ᵇ ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    {t : ℝ≥0} (ht : 0 < t) (G : (Fin 3 → ℝ) →ᵇ ℝ)
    (rest : List (ℝ≥0 × ((Fin 3 → ℝ) →ᵇ ℝ)))
    (hGrid : ((t,G)::rest).Pairwise (fun a b ↦ a.1 < b.1))
    (hG : ∀ p ∈ ((t,G)::rest), ∀ y, p.2 y ∈ Icc (0:ℝ) 1) :
    let grid := (t,G)::rest
    (∫ f : C(ℝ,TropicalRankThreeCoordinates), rankThreeMarkedGridTest F grid hF hG
      (fun i ↦ rankThreePathMarkedCoordinates (f (rankThreeGridTimes grid 0 i:ℝ)))
      ∂(tropicalRankThreeBrownianZeroPathLaw : Measure C(ℝ,TropicalRankThreeCoordinates))) =
      ∫ y, G y * rankThreeBrownianGridFiberTest F rest t y
        ∂(brownianDysonRankThreeEntranceLaw ht : Measure (Fin 3 → ℝ)) := by
  intro grid
  let W : ProbabilityMeasure C(ℝ,TropicalRankThreeCoordinates) := tropicalRankThreeBrownianZeroPathLaw
  let P (ε : ℝ) := ((tropicalRankThreeBrownianInitialLaw ε).prod (brownianRankedDriverLaw 2)).map
    tropicalRankThreePackedPath
  let q := rankThreeMarkedGridTest F grid hF hG
  let eval (f : C(ℝ,TropicalRankThreeCoordinates)) (i : Fin (grid.length+1)) :=
    rankThreePathMarkedCoordinates (f (rankThreeGridTimes grid 0 i:ℝ))
  let Q := q.compContinuous (⟨eval,continuous_pi fun i ↦ continuous_rankThreePathMarkedCoordinates.comp
    (continuous_eval_const _)⟩ : C(C(ℝ,TropicalRankThreeCoordinates),_))
  let H (y : Fin 3 → ℝ) := G y * rankThreeBrownianGridFiberTest F rest t y
  have hMeas : Measurable H := G.measurable.mul (measurable_rankThreeBrownianGridFiberTest F rest t)
  have hBound (y : Fin 3 → ℝ) : ‖H y‖ ≤ 1 := by
    have h₀ := hG _ List.mem_cons_self y
    have h₁ := rankThreeBrownianGridFiberTest_mem_Icc F hF rest
      (fun p hp ↦ hG _ (List.mem_cons_of_mem _ hp)) t y
    change ‖G y * rankThreeBrownianGridFiberTest F rest t y‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg h₀.1 h₁.1)]
    exact (mul_le_of_le_one_right h₀.1 h₁.2).trans h₀.2
  have hLeft : Tendsto (fun ε ↦ ∫ f, Q f ∂(P ε : Measure _)) (𝓝[>] 0) (𝓝 (∫ f, Q f ∂(W : Measure _))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_tropicalRankThreeBrownianPathLaw_zero Q
  have hRight := tendsto_integral_brownianDysonEndpointLaw_rankThreeStart ht H hMeas 1 hBound
  have hEq : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ f, Q f ∂(P ε : Measure _)) =
      ∫ y, H y ∂(brownianDysonEndpointLaw ht (brownianDysonRankThreeStart ε) : Measure _) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    let y := brownianDysonRankThreeStart ε
    have hy : StrictMono y := strictMono_brownianDysonRankThreeStart hε0
    have hPos : ∀ i : Fin 3, 0 ≤ y i := fun i ↦ mul_nonneg hε0.le (Nat.cast_nonneg _)
    let a (N : ℕ) := rankThreeStrictStartApproximation N y hy.monotone
    have ha : Tendsto (fun N ↦ poissonDysonCenter N 0 (a N)) atTop (𝓝 y) :=
      tendsto_poissonDysonCenter_rankThreeStrictStartApproximation (fun _ ↦ y)
        (fun _ ↦ hy.monotone) (fun _ ↦ hPos) tendsto_const_nhds
    have hP : P ε = tropicalRankThreeBrownianFiberPathLaw y hy := by
      have hrev : (fun i : Fin 3 ↦ y i.rev) = ![2*ε,ε,0] := by
        funext i
        fin_cases i <;> norm_num [y,brownianDysonRankThreeStart]
        ring
      have hi : tropicalRankThreeBrownianInitialLaw ε =
          (rankThreeContinuumHiddenLaw (show ε < 2*ε from by linarith) hε0).map
            (tropicalRankThreeCoordinatesFromHidden ![2*ε,ε,0]) :=
        dite_eq_left hε0
      unfold P tropicalRankThreeBrownianFiberPathLaw
      rw [hi,hrev]
      apply congrArg (fun ν : ProbabilityMeasure RankThreeHidden ↦
        ((ν.map (tropicalRankThreeCoordinatesFromHidden ![2*ε,ε,0])).prod
          (brownianRankedDriverLaw 2)).map tropicalRankThreePackedPath)
      exact rankThreeContinuumHiddenLaw_congr _ _ _ _
        (by norm_num [y,brownianDysonRankThreeStart]; ring) (by simp [y,brownianDysonRankThreeStart])
        (by simp [y,brownianDysonRankThreeStart])
    have hp : ∀ p ∈ grid, 0 < p.1 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ht
      · exact ht.trans ((List.pairwise_cons.mp hGrid).1 p hp)
    rw [hP]
    change (∫ f, q (eval f) ∂(tropicalRankThreeBrownianFiberPathLaw y hy : Measure _)) = _
    rw [integral_tropicalRankThreeBrownianFiberPathLaw_dysonGrid y hy a ha F hF grid hGrid hp hG]
    change rankThreeBrownianGridFiberTest F ((t,G)::rest) 0 y = _
    rw [rankThreeBrownianGridFiberTest,ite_eq_left ht,coe_brownianDysonEndpointLaw]
    simp only [NNReal.coe_zero,sub_zero,Real.toNNReal_coe]
    rfl
  exact tendsto_nhds_unique (hLeft.congr' hEq) hRight

end HalfSpaceKPZ.Polymer
