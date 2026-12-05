module

public import HalfSpaceKPZ.Polymer.StationaryGammaProfileLimit
public import HalfSpaceKPZ.Probability.BrownianSuperposition
import Mathlib.MeasureTheory.Function.Floor

/-! # The independent stationary initial profile -/

public section

open Filter MeasureTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The normalized initial profile depends only on the initial edge ratios. -/
@[expose] noncomputable def stationaryRoundedInitialWeight (N : ℕ) (x : ℝ≥0)
    (a : StationaryGammaEdge → ℝ) : ℝ :=
  exp (log (∏ j ∈ Finset.range ⌊(x : ℝ)*sqrt (N : ℝ)/2⌋₊, a (true,j) / a (false,j)))

theorem measurable_stationaryRoundedInitialWeight (N : ℕ) :
    Measurable (Function.uncurry (stationaryRoundedInitialWeight N)) := by
  let F (z : ℕ × (StationaryGammaEdge → ℝ)) :=
    exp (log (∏ j ∈ Finset.range z.1, z.2 (true,j) / z.2 (false,j)))
  have hF : Measurable F := measurable_from_prod_countable_right fun k ↦ by
    change Measurable (fun a : StationaryGammaEdge → ℝ ↦
      exp (log (∏ j ∈ Finset.range k, a (true,j) / a (false,j))))
    exact (Finset.measurable_fun_prod (Finset.range k) fun j _ ↦ (measurable_pi_apply (true,j)).div
      (measurable_pi_apply (false,j))).log.exp
  have hh : Measurable (fun x : ℝ≥0 ↦ ⌊(x : ℝ)*sqrt (N : ℝ)/2⌋₊) :=
    Nat.measurable_floor.comp ((measurable_subtypeVal.mul_const _).div_const _)
  exact hF.comp ((hh.comp measurable_fst).prodMk measurable_snd)

theorem stationaryRoundedInitialWeight_eq (α : ℝ) (N : ℕ) (x : ℝ≥0)
    (z : StationaryGammaSample) :
    stationaryRoundedInitialWeight N x z.1 = exp (stationaryRoundedLogProfile α N 0 x z) := by
  simp [stationaryRoundedInitialWeight,stationaryRoundedLogProfile,
    stationaryGammaLatticeProfile_apply_profileSite,stationaryGammaProfile,stationaryGammaSampleInput]

/-- The actual discrete initial weight converges jointly to the exponential
of Brownian motion with drift `α`. -/
theorem tendstoInDistribution_stationaryRoundedInitialWeight {J : Type*} [Fintype J]
    (α : ℝ) (x : J → ℝ≥0) :
    TendstoInDistribution (fun N a ↦ WithLp.toLp 2 (fun j ↦ stationaryRoundedInitialWeight N (x j) a))
      atTop (fun B : C(ℝ≥0,ℝ) ↦ WithLp.toLp 2 (fun j ↦ brownianInitialWeight (-α) (x j) B))
      (stationaryDiffusiveInitialLaw α) brownianPathLaw := by
  let F (u : PiLp 2 (fun _ : J ↦ ℝ)) := WithLp.toLp 2 (fun j ↦ exp (u j))
  have hF : Continuous F := (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).comp
    (continuous_pi fun j ↦ continuous_exp.comp (PiLp.continuous_apply 2 _ j))
  have ht (N : ℕ) : ¬Odd ((fun _ : ℕ ↦ 0 : ℕ → ℕ) N) := by simp
  have h := (tendstoInDistribution_stationaryRoundedLogProfile α (fun _ ↦ 0) ht x).continuous_comp hF
  let f (N : ℕ) (a : StationaryGammaEdge → ℝ) :=
    WithLp.toLp 2 (fun j ↦ stationaryRoundedInitialWeight N (x j) a)
  have hf (N : ℕ) : Measurable (f N) := by
    have hj (j : J) : Measurable (stationaryRoundedInitialWeight N (x j)) := by
      change Measurable (Function.uncurry (stationaryRoundedInitialWeight N) ∘
        (Prod.mk (x j) : (StationaryGammaEdge → ℝ) → ℝ≥0 × (StationaryGammaEdge → ℝ)))
      exact (measurable_stationaryRoundedInitialWeight N).comp measurable_prodMk_left
    change Measurable ((MeasurableEquiv.toLp 2 (J → ℝ)) ∘
      (fun a : StationaryGammaEdge → ℝ ↦ fun j ↦ stationaryRoundedInitialWeight N (x j) a))
    exact (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp (Measurable.of_eval hj)
  let L (p : C(ℝ≥0,ℝ)) := WithLp.toLp 2 (fun j ↦ brownianInitialWeight (-α) (x j) p)
  have hrow (N : ℕ) (z : StationaryGammaSample) :
      F (WithLp.toLp 2 (fun j ↦ stationaryRoundedLogProfile α N 0 (x j) z)) = f N z.1 := by
    apply congrArg (WithLp.toLp 2)
    funext j
    exact (stationaryRoundedInitialWeight_eq α N (x j) z).symm
  have hlimit (p : C(ℝ≥0,ℝ)) :
      F (WithLp.toLp 2 (fun j ↦ p (x j)+α*(x j : ℝ))) = L p := by
    apply congrArg (WithLp.toLp 2)
    funext j
    simp only [brownianInitialWeight,neg_mul,sub_neg_eq_add]
  have h' : TendstoInDistribution (fun N (z : StationaryGammaSample) ↦ f N z.1) atTop L
      (fun N ↦ stationaryGammaSampleLaw (stationaryDiffusiveTheta α N) α) brownianPathLaw :=
    h.congr (fun N ↦ Eventually.of_forall (hrow N)) (Eventually.of_forall hlimit)
  refine ⟨fun N ↦ (hf N).aemeasurable,h'.aemeasurable_limit,?_⟩
  refine h'.tendsto.congr' (Eventually.of_forall fun N ↦ ?_)
  apply Subtype.ext
  change (stationaryGammaSampleLaw (stationaryDiffusiveTheta α N) α).map (f N ∘ Prod.fst) =
    (stationaryDiffusiveInitialLaw α N).map (f N)
  rw [← Measure.map_map (hf N) measurable_fst, (measurePreserving_stationaryDiffusiveInitial_fst α N).map_eq]

theorem eventually_stationaryRoundedInitialWeight_second (α : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ≥0,
      let μ := stationaryDiffusiveInitialLaw α N
      let f := stationaryRoundedInitialWeight N x
      Integrable (fun z ↦ (f z)^2) μ ∧ (∫ z, (f z)^2 ∂μ) ≤ exp (8*(|α|+1)*(x : ℝ)) := by
  filter_upwards [eventually_stationaryRoundedLogProfile_second α] with N hN
  intro x μ f
  let g (a : StationaryGammaEdge → ℝ) := (f a)^2
  have hg : Measurable g :=
    ((measurable_stationaryRoundedInitialWeight N).comp measurable_prodMk_left).pow_const 2
  let M := measurePreserving_stationaryDiffusiveInitial_fst α N
  have he : (fun z : StationaryGammaSample ↦ exp (stationaryRoundedLogProfile α N 0 x z)^2) =
      g ∘ Prod.fst := funext fun z ↦ by
    change _ = stationaryRoundedInitialWeight N x z.1 ^ 2
    rw [stationaryRoundedInitialWeight_eq α N x z]
  obtain ⟨hi,hb⟩ := hN 0 (by simp) x
  rw [he] at hi hb
  refine ⟨(M.integrable_comp hg.aestronglyMeasurable).mp hi,?_⟩
  change (∫ a, g a ∂stationaryDiffusiveInitialLaw α N) ≤ _
  rw [← M.map_eq, integral_map M.measurable.aemeasurable hg.aestronglyMeasurable]
  exact hb

end HalfSpaceKPZ.Polymer
