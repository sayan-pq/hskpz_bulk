module

public import HalfSpaceKPZ.Polymer.PoissonDriverFloorFdd
public import HalfSpaceKPZ.Probability.BrownianPathVersion

/-! # Poisson cumulative driver laws on sorted finite time windows -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The independent Brownian driving lines, extended by the value at
zero to negative times and viewed in ranked path coordinates. -/
@[expose] def brownianRankedDriver {d : ℕ} (p : Fin (d+1) → C(ℝ≥0,ℝ)) :
    C(Fin (d+1) × ℝ,ℝ) where
  toFun x := p x.1 x.2.toNNReal
  continuous_toFun := continuous_prod_of_discrete_left.mpr
    fun i ↦ (p i).continuous.comp continuous_real_toNNReal

theorem measurable_brownianRankedDriver {d : ℕ} : Measurable (brownianRankedDriver (d := d)) :=
  ContinuousMap.measurable_iff_eval.mpr fun x ↦ by
    change Measurable (fun p : Fin (d+1) → C(ℝ≥0,ℝ) ↦ p x.1 x.2.toNNReal)
    exact (ContinuousMap.measurable_eval x.2.toNNReal).comp (measurable_pi_apply x.1)

/-- The probability law of the independent limiting Brownian drivers. -/
@[expose] def brownianRankedDriverLaw (d : ℕ) : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ) :=
  (ProbabilityMeasure.pi (fun _ : Fin (d+1) ↦
    (⟨brownianPathLaw,inferInstance⟩ : ProbabilityMeasure C(ℝ≥0,ℝ)))).map brownianRankedDriver

/-- Sum adjacent increments to obtain the full finite observation vector. -/
@[expose] def rankedDriverAccumulate {d r : ℕ} (z : Fin (d+1) → Fin r → ℝ) (i : Fin (d+1))
    (j : Fin (r+1)) : ℝ :=
  ∑ k ∈ range j.val, if hk : k < r then z i ⟨k,hk⟩ else 0

theorem continuous_rankedDriverAccumulate {d r : ℕ} :
    Continuous (rankedDriverAccumulate (d := d) (r := r)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro k _
  split_ifs with hk
  · exact (continuous_apply (⟨k,hk⟩ : Fin r)).comp (continuous_apply i)
  · exact continuous_const

theorem rankedDriverAccumulate_diff {d r : ℕ} (x : Fin (d+1) → Fin (r+1) → ℝ) :
    rankedDriverAccumulate (fun i j ↦ x i j.succ-x i j.castSucc) = fun i j ↦ x i j-x i 0 := by
  funext i j
  let f (n : ℕ) : ℝ := if hn : n < r+1 then x i ⟨n,hn⟩ else 0
  calc
    _ = ∑ k ∈ range j.val, (f (k+1)-f k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [dite_eq_left (show k < r by omega)]
      simp only [f,dite_eq_left (show k+1 < r+1 by omega),dite_eq_left (show k < r+1 by omega)]
      rfl
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp only [f,dite_eq_left j.isLt,dite_eq_left (Nat.zero_lt_succ r)]
      rfl

/-- The product Gaussian law of consecutive increments over an ordered time grid. -/
def rankedGaussianGridIncrements (d : ℕ) {r : ℕ} (τ : Fin (r+1) → ℝ≥0) :
    ProbabilityMeasure (Fin (d+1) → Fin r → ℝ) :=
  ProbabilityMeasure.pi (fun _ : Fin (d+1) ↦ ProbabilityMeasure.pi fun j : Fin r ↦
    (⟨gaussianReal 0 (τ j.succ-τ j.castSucc),inferInstance⟩ : ProbabilityMeasure ℝ))

/-- A sorted finite evaluation of the independent Brownian driver law
is the cumulative image of its product Gaussian increments. -/
theorem brownianRankedDriverLaw_map_sorted_grid (d : ℕ) {r : ℕ} (τ : Fin (r+1) → ℝ≥0)
    (hτ : Monotone τ) (h₀ : τ 0 = 0) :
    (brownianRankedDriverLaw d).map (fun f i j ↦ f (i,(τ j:ℝ))) =
      (rankedGaussianGridIncrements d τ).map rankedDriverAccumulate := by
  let X := Fin (d+1) → C(ℝ≥0,ℝ)
  let Q : Measure X := Measure.pi (fun _ ↦ brownianPathLaw)
  let D (p : C(ℝ≥0,ℝ)) (j : Fin r) := p (τ j.succ)-p (τ j.castSucc)
  have mD : Measurable D := Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hD : brownianPathLaw.map D = Measure.pi (fun j : Fin r ↦ gaussianReal 0 (τ j.succ-τ j.castSucc)) := by
    let hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
    calc
      _ = Measure.pi (fun j : Fin r ↦ brownianPathLaw.map (fun p ↦ D p j)) :=
        (hB.hasIndepIncrements r τ hτ).map_fun_eq_pi_map
          (fun j ↦ ((measurable_pi_apply j).comp mD).aemeasurable)
      _ = _ := ?_
    apply congrArg (fun M : Fin r → Measure ℝ ↦ Measure.pi M)
    funext j
    have hdist : nnDist ((τ j.succ:ℝ≥0):ℝ) (τ j.castSucc:ℝ) = τ j.succ-τ j.castSucc := by
      apply NNReal.eq
      have hj : τ j.castSucc ≤ τ j.succ := hτ (Fin.castSucc_le_succ j)
      have hR : (τ j.castSucc:ℝ) ≤ (τ j.succ:ℝ) := hj
      rw [coe_nnDist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hR),NNReal.coe_sub hj]
    exact (hB.hasLaw_sub (τ j.succ) (τ j.castSucc)).map_eq.trans (congrArg (gaussianReal 0) hdist)
  have hProd : Q.map (fun (p : X) i ↦ D (p i)) = (rankedGaussianGridIncrements d τ : Measure _) := by
    change (Measure.pi (fun _ : Fin (d+1) ↦ brownianPathLaw)).map (fun p i ↦ D (p i)) =
      Measure.pi (fun _ : Fin (d+1) ↦ Measure.pi (fun j : Fin r ↦ gaussianReal 0 (τ j.succ-τ j.castSucc)))
    rw [Measure.pi_map_pi (fun _ ↦ mD.aemeasurable)]
    simp only [hD]
  let E (f : C(Fin (d+1) × ℝ,ℝ)) (i : Fin (d+1)) (j : Fin (r+1)) := f (i,(τ j:ℝ))
  have mE : Measurable E := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval _
  have mVec : Measurable (fun (p : X) i ↦ D (p i)) :=
    Measurable.of_eval fun i ↦ mD.comp (measurable_pi_apply i)
  apply ProbabilityMeasure.toMeasure_injective
  change (Q.map brownianRankedDriver).map E = (rankedGaussianGridIncrements d τ : Measure _).map rankedDriverAccumulate
  rw [Measure.map_map mE measurable_brownianRankedDriver,← hProd,
    Measure.map_map continuous_rankedDriverAccumulate.measurable mVec]
  apply Measure.map_congr
  have hStart (i : Fin (d+1)) : ∀ᵐ p : X ∂Q, p i 0 = 0 :=
    (measurePreserving_eval (μ := fun _ : Fin (d+1) ↦ brownianPathLaw) i).quasiMeasurePreserving.ae
      isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [ae_all_iff.mpr hStart] with p hp
  change (fun i j ↦ p i ((τ j:ℝ).toNNReal)) = rankedDriverAccumulate (fun i j ↦ D (p i) j)
  simp only [Real.toNNReal_coe]
  rw [show (fun i j ↦ D (p i) j) = (fun i j ↦ p i (τ j.succ)-p i (τ j.castSucc)) from rfl,
    rankedDriverAccumulate_diff (fun i j ↦ p i (τ j))]
  funext i j
  rw [h₀,hp i,sub_zero]

/-- The number of full microscopic cells before a nonnegative query. -/
@[expose] def poissonDriverVertex (N : ℕ) (t : ℝ≥0) : ℕ := (⌊(N:ℝ)*(t:ℝ)⌋ : ℤ).toNat

/-- The observed array of raw adjacent increments on a sorted grid. -/
@[expose] def rankedPoissonGridIncrements {Ω : Type*} {d r : ℕ} (N : ℕ)
    (Z : Fin (d+1) → ℕ → Ω → ℕ) (τ : Fin (r+1) → ℝ≥0) (ω : Ω)
    (i : Fin (d+1)) (j : Fin r) : ℕ :=
  Z i (poissonDriverVertex N (τ j.succ)) ω-Z i (poissonDriverVertex N (τ j.castSucc)) ω

/-- The exact independent Poisson increment law on a sorted grid. -/
@[expose] def rankedPoissonGridIncrementMeasure (d N : ℕ) {r : ℕ} (τ : Fin (r+1) → ℝ≥0) :
    Measure (Fin (d+1) → Fin r → ℕ) :=
  Measure.pi (fun _ : Fin (d+1) ↦ Measure.pi fun j : Fin r ↦
    poissonMeasure ((poissonDriverVertex N (τ j.succ)-poissonDriverVertex N (τ j.castSucc):ℕ):ℝ≥0))

/-- If the raw cell counts on an ordered finite time grid have their exact
independent Poisson law, the cumulative floor evaluations converge to the
corresponding independent Brownian evaluations. -/
theorem tendsto_poissonCenteredRankedFloor_sorted_grid {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    (μ : ℕ → ProbabilityMeasure Ω) (Z : ℕ → Fin (d+1) → ℕ → Ω → ℕ)
    (mZ : ∀ N i j, Measurable (Z N i j))
    (hZero : ∀ N i, ∀ᵐ ω ∂(μ N : Measure Ω), Z N i 0 ω=0)
    (hMono : ∀ N i, ∀ᵐ ω ∂(μ N : Measure Ω), Monotone (fun j ↦ Z N i j ω))
    (τ : Fin (r+1) → ℝ≥0) (hτ : StrictMono τ) (h₀ : τ 0 = 0)
    (hLaw : ∀ N, HasLaw (rankedPoissonGridIncrements N (Z N) τ)
      (rankedPoissonGridIncrementMeasure d N τ) (μ N : Measure Ω)) :
    Tendsto (fun N ↦ (μ N).map (fun ω i j ↦ poissonCenteredRankedFloor N (Z N) (i,(τ j:ℝ)) ω)) atTop
      (𝓝 ((brownianRankedDriverLaw d).map (fun f i j ↦ f (i,(τ j:ℝ))))) := by
  let k (j : Fin r) (N : ℕ) := poissonDriverVertex N (τ j.succ)-poissonDriverVertex N (τ j.castSucc)
  let P (N : ℕ) := ProbabilityMeasure.pi (fun _ : Fin (d+1) ↦ ProbabilityMeasure.pi
    (fun j : Fin r ↦ poissonCenteredLaw (k j N:ℝ≥0) (√(N:ℝ))⁻¹))
  have hp : Tendsto P atTop (𝓝 (rankedGaussianGridIncrements d τ)) := by
    have he (j : Fin r) : ((τ j.succ:ℝ)-(τ j.castSucc:ℝ)).toNNReal = τ j.succ-τ j.castSucc := by
      apply NNReal.eq
      have hReal : (τ j.castSucc:ℝ) ≤ (τ j.succ:ℝ) := (hτ Fin.castSucc_lt_succ).le
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hReal),NNReal.coe_sub (hτ Fin.castSucc_lt_succ).le]
    have h := tendsto_pi_poissonCenteredLaw_diffusive (k := k)
      (fun j ↦ sub_pos.mpr (hτ Fin.castSucc_lt_succ))
      (fun j ↦ tendsto_poissonGrid_floor_difference_div (τ j.castSucc).coe_nonneg (hτ Fin.castSucc_lt_succ).le)
    apply ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    have hEq : (ProbabilityMeasure.pi (fun j : Fin r ↦
        (⟨gaussianReal 0 ((τ j.succ:ℝ)-(τ j.castSucc:ℝ)).toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ))) =
      ProbabilityMeasure.pi (fun j : Fin r ↦
        (⟨gaussianReal 0 (τ j.succ-τ j.castSucc),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
      apply congrArg (fun Q : Fin r → ProbabilityMeasure ℝ ↦ ProbabilityMeasure.pi Q)
      funext j
      apply ProbabilityMeasure.toMeasure_injective
      exact congrArg (gaussianReal 0) (he j)
    exact hEq ▸ h
  let E (N : ℕ) (ω : Ω) (i : Fin (d+1)) (j : Fin (r+1)) :=
    poissonCenteredRankedFloor N (Z N) (i,(τ j:ℝ)) ω
  let D (N : ℕ) (ω : Ω) (i : Fin (d+1)) (j : Fin r) := E N ω i j.succ-E N ω i j.castSucc
  let W (N : ℕ) (x : Fin (d+1) → Fin r → ℕ) (i : Fin (d+1)) (j : Fin r) : ℝ :=
    (√(N:ℝ))⁻¹*((x i j:ℝ)-(k j N:ℝ))
  have mE (N : ℕ) : Measurable (E N) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_poissonCenteredRankedFloor N (Z N) (mZ N) (i,(τ j:ℝ))
  have mD (N : ℕ) : Measurable (D N) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j.succ).comp ((measurable_pi_apply i).comp (mE N))).sub
      ((measurable_pi_apply j.castSucc).comp ((measurable_pi_apply i).comp (mE N)))
  have mW (N : ℕ) : Measurable (W N) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (√(N:ℝ))⁻¹*((n:ℝ)-(k j N:ℝ)))).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have mRaw (N : ℕ) : Measurable (rankedPoissonGridIncrements N (Z N) τ) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ (mZ N i _).sub (mZ N i _)
  have hConv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P _ hp
    (f := rankedDriverAccumulate) continuous_rankedDriverAccumulate
  rw [← brownianRankedDriverLaw_map_sorted_grid d τ hτ.monotone h₀] at hConv
  apply hConv.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  apply ProbabilityMeasure.toMeasure_injective
  have hScaled : (μ N : Measure Ω).map (D N) = (P N : Measure _) := by
    have hEq : D N =ᵐ[(μ N : Measure Ω)] W N ∘ rankedPoissonGridIncrements N (Z N) τ := by
      filter_upwards [ae_all_iff.mpr (hMono N)] with ω hm
      funext i j
      have hV : poissonDriverVertex N (τ j.castSucc) ≤ poissonDriverVertex N (τ j.succ) :=
        Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left (hτ Fin.castSucc_lt_succ).le (Nat.cast_nonneg N)))
      unfold D E poissonCenteredRankedFloor
      rw [max_eq_right (τ j.succ).coe_nonneg,max_eq_right (τ j.castSucc).coe_nonneg]
      change poissonCenteredGrid N (Z N i) ⌊(N:ℝ)*(τ j.succ:ℝ)⌋ ω -
        poissonCenteredGrid N (Z N i) ⌊(N:ℝ)*(τ j.castSucc:ℝ)⌋ ω = _
      simp only [Function.comp_apply,W,rankedPoissonGridIncrements,poissonCenteredGrid,k]
      rw [Nat.cast_sub hV,Nat.cast_sub (hm i hV)]
      unfold poissonDriverVertex
      ring
    rw [Measure.map_congr hEq,← Measure.map_map (mW N) (mRaw N),(hLaw N).map_eq]
    let g (j : Fin r) (x : ℕ) : ℝ := (√(N:ℝ))⁻¹*((x:ℝ)-(k j N:ℝ))
    let V (x : Fin r → ℕ) (j : Fin r) := g j (x j)
    have mV : Measurable V := Measurable.of_eval fun j ↦
      (Measurable.of_discrete : Measurable (g j)).comp (measurable_pi_apply j)
    have hPN : (P N : Measure _) = Measure.pi (fun _ : Fin (d+1) ↦ Measure.pi fun j : Fin r ↦
        (poissonMeasure (k j N)).map (g j)) := by
      unfold P
      simp only [ProbabilityMeasure.toMeasure_pi]
      rfl
    rw [hPN]
    change ((Measure.pi (fun _ : Fin (d+1) ↦ Measure.pi (fun j : Fin r ↦ poissonMeasure (k j N)))).map
      (fun x i ↦ V (x i))) = Measure.pi (fun _ : Fin (d+1) ↦ Measure.pi fun j : Fin r ↦
        (poissonMeasure (k j N)).map (g j))
    rw [Measure.pi_map_pi (fun _ ↦ mV.aemeasurable)]
    apply congrArg (fun M : Fin (d+1) → Measure (Fin r → ℝ) ↦ Measure.pi M)
    funext i
    change (Measure.pi (fun j : Fin r ↦ poissonMeasure (k j N))).map (fun x j ↦ g j (x j)) = _
    rw [Measure.pi_map_pi (fun j ↦ (Measurable.of_discrete : Measurable (g j)).aemeasurable)]
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,← hScaled,
    Measure.map_map continuous_rankedDriverAccumulate.measurable (mD N)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (hZero N)] with ω hz
  change rankedDriverAccumulate (D N ω) = E N ω
  unfold D
  rw [rankedDriverAccumulate_diff]
  funext i j
  have hE₀ : E N ω i 0 = 0 := by
    unfold E poissonCenteredRankedFloor poissonCenteredGrid
    simp [h₀,hz i]
  rw [hE₀,sub_zero]

end HalfSpaceKPZ.Polymer
