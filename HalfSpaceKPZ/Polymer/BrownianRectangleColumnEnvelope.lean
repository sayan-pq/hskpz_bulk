module

public import HalfSpaceKPZ.Polymer.BrownianRectangleSheetCoupling
public import HalfSpaceKPZ.Polymer.AiryTopOscillationTail
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetIncrementOrder
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # A quadratic source envelope for Brownian rectangle sheet limits -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem ae_airyTop_stationary_abs_le_linear :
    ∀ᵐ f ∂airyRankedContinuousPathLaw, ∃ K : ℝ, ∀ x, |f 0 x| ≤ K+2*|x| := by
  obtain ⟨D,hD,hTail⟩ := exists_airyTop_growingWindow_tail_bound
  let E (n : ℕ) : Set (ℕ → C(ℝ,ℝ)) :=
    {f | ∃ x ∈ Icc (-((n:ℝ)+1)) ((n:ℝ)+1), 2*((n:ℝ)+1) < |f 0 x|}
  let α := airyKernel 0 0/2
  have hα : 0 < α := div_pos airyKernel_zero_pos two_pos
  let b (n : ℕ) : ℝ := (n:ℝ)+1
  let g (n : ℕ) := 3*b n*(exp (airyDiagonalExponentialIntegral-b n)+exp (-α*b n)+D/(b n)^8)
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hE (n : ℕ) : airyRankedContinuousPathLaw (E n) ≤ ENNReal.ofReal (g n) := by
    have h := hTail (n+1) (b n) (hb n)
    have hCast : ((n+1:ℕ):ℝ) = b n := by simp [b]
    rw [hCast] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold g
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    change 2*b n+1 ≤ 3*b n
    dsimp only [b]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hS (r : ℝ) (hr : 0 < r) : Summable (fun n ↦ b n*exp (-r*b n)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 1 hr)
    simpa only [b,Nat.cast_add,Nat.cast_one,pow_one] using h
  have hS₁ : Summable (fun n ↦ b n*exp (airyDiagonalExponentialIntegral-b n)) := by
    convert (hS 1 zero_lt_one).mul_left (exp airyDiagonalExponentialIntegral) using 1
    funext n
    rw [sub_eq_add_neg,exp_add,neg_mul,one_mul]
    ring
  have hS₃ : Summable (fun n ↦ b n*(D/(b n)^8)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (7:ℕ)))
    convert h.mul_left D using 1
    funext n
    rw [Nat.cast_add,Nat.cast_one]
    change b n*(D/(b n)^8) = D*(1/(b n)^7)
    field_simp [(hb n).ne']
  have hSummable : Summable g := by
    simpa only [g,mul_add,mul_assoc] using
      ((hS₁.add (hS α hα)).add hS₃).mul_left 3
  have hGood := ae_eventually_notMem (ne_top_of_le_ne_top hSummable.tsum_ofReal_ne_top (tsum_le_tsum hE))
  filter_upwards [hGood] with f hf
  obtain ⟨n,hn⟩ := eventually_atTop.mp hf
  refine ⟨2*((n:ℝ)+2),fun x ↦ ?_⟩
  let m := max n ⌈|x|⌉₊
  have hx : |x| ≤ (m:ℝ)+1 := (Nat.le_ceil _).trans
    ((Nat.cast_le.mpr (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one))
  have hValue : |f 0 x| ≤ 2*((m:ℝ)+1) :=
    le_of_not_gt (fun h ↦ hn m (le_max_left _ _) ⟨x,abs_le.mp hx,h⟩)
  have hSize : (m:ℝ) ≤ (n:ℝ)+|x|+1 := by
    rw [Nat.cast_max]
    apply max_le
    · linarith only [abs_nonneg x]
    · linarith only [Nat.ceil_lt_add_one (abs_nonneg x),Nat.cast_nonneg (α := ℝ) n]
  linarith only [hValue,hSize]

/-- The existence of a quadratic upper envelope is measurable on paths. -/
theorem measurableSet_quadratic_path_envelope (a : ℝ) :
    MeasurableSet {f : C(ℝ,ℝ) | ∃ K : ℝ, ∀ x, f x ≤ K-a*x^2} := by
  have h : {f : C(ℝ,ℝ) | ∃ K : ℝ, ∀ x, f x ≤ K-a*x^2} =
      ⋃ n : ℕ, ⋂ x : ℝ, {f : C(ℝ,ℝ) | f x ≤ (n:ℝ)-a*x^2} := by
    ext f
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨K,hK⟩
      obtain ⟨n,hn⟩ := exists_nat_ge K
      exact ⟨n,fun x ↦ (hK x).trans (sub_le_sub_right hn _)⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,hn⟩
  rw [h]
  exact MeasurableSet.iUnion fun _ ↦ (isClosed_iInter fun x ↦
    isClosed_le (continuous_eval_const x) continuous_const).measurableSet

/-- Every Brownian rectangle sheet cluster has the quadratic bound
needed for the marked stationary variational tests. -/
theorem ae_brownianRectangleColumn_quadratic_of_tendsto {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {ν : ProbabilityMeasure RectangleSheetPaths}
    (hν : Tendsto (standardBrownianRectangleSheetLaw ∘ u) atTop (𝓝 ν)) (y : ℝ) :
    ∀ᵐ f ∂ν.toMeasure, ∃ K : ℝ, ∀ x, f (x,y) ≤ K-x^2/4 := by
  let E := brownianRectangleColumn y
  let G (f : ℕ → C(ℝ,ℝ)) := (f 0).comp ⟨fun x ↦ y-x,continuous_const.sub continuous_id⟩
  have cG : Continuous G := (ContinuousMap.continuous_precomp _).comp (continuous_apply 0)
  have cE : Continuous E := continuous_brownianRectangleColumn y
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν cE
  have hEq := tendsto_nhds_unique h ((tendsto_standardBrownianRectangleSheetLaw_column y).comp hu)
  have he : ν.toMeasure.map E = parabolicAiryRankedPathLaw.map G := by
    simpa only [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
      using congrArg ProbabilityMeasure.toMeasure hEq
  let A : Set C(ℝ,ℝ) := {f | ∃ K : ℝ, ∀ x, f x ≤ K-(1/4:ℝ)*x^2}
  have mA : MeasurableSet A := measurableSet_quadratic_path_envelope _
  have hA : ∀ᵐ f ∂(parabolicAiryRankedPathLaw.map G), f ∈ A := by
    rw [parabolicAiryRankedPathLaw_eq_map,
      Measure.map_map cG.measurable measurable_parabolicAiryRankedPathShift]
    apply (ae_map_iff (p := fun f ↦ f ∈ A)
      (cG.measurable.comp measurable_parabolicAiryRankedPathShift).aemeasurable mA).mpr
    filter_upwards [ae_airyTop_stationary_abs_le_linear] with f hf
    obtain ⟨K,hK⟩ := hf
    refine ⟨K+2+y^2,fun x ↦ ?_⟩
    change parabolicAiryRankedPathShift f 0 (y-x) ≤ _
    rw [parabolicAiryRankedPathShift_apply]
    have h1 : 2*|y-x| ≤ 2+(y-x)^2/2 := by nlinarith only [sq_abs (y-x),sq_nonneg (|y-x|-2)]
    have h2 : x^2/4 ≤ (y-x)^2/2+y^2 := by nlinarith only [sq_nonneg (x-2*y),sq_nonneg y]
    have h3 := (le_abs_self (f 0 (y-x))).trans (hK (y-x))
    linarith only [h1,h2,h3]
  have h' := (ae_map_iff cE.measurable.aemeasurable mA).mp (he.symm ▸ hA)
  filter_upwards [h'] with f hf
  obtain ⟨K,hK⟩ := hf
  refine ⟨K,fun x ↦ ?_⟩
  have hKx := hK x
  change f (x,y) ≤ K-(1/4:ℝ)*x^2 at hKx
  linarith only [hKx]

/-- Ordered increments hold simultaneously at all endpoints in every
Brownian rectangle cluster. -/
theorem ae_brownianRectangle_orderedIncrements_of_tendsto {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {ν : ProbabilityMeasure RectangleSheetPaths}
    (hν : Tendsto (standardBrownianRectangleSheetLaw ∘ u) atTop (𝓝 ν)) :
    ∀ᵐ f ∂ν.toMeasure, HasOrderedUnitSheetIncrements f := by
  let I (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  let D (n : ℕ) := {p : (I n × I n) × (I n × I n) //
    p.1.1.val ≤ p.1.2.val ∧ p.2.1.val ≤ p.2.2.val}
  let V (n : ℕ) (q : D n) : Set RectangleSheetPaths := {f |
    f (q.val.1.1,q.val.2.1)+f (q.val.1.2,q.val.2.2) < f (q.val.1.1,q.val.2.2)+f (q.val.1.2,q.val.2.1)}
  let U (n : ℕ) := ⋃ q : D n, V n q
  have hOpen (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun q ↦ isOpen_lt
    ((continuous_eval_const _).add (continuous_eval_const _))
    ((continuous_eval_const _).add (continuous_eval_const _))
  have hZero (n : ℕ) : ν.toMeasure (U n) = 0 := by
    have hFinite := hu.eventually (eventually_standardBrownianRectangle_fourPoint (n:ℝ) (Nat.cast_nonneg _))
    refine le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (hOpen n)).trans
      (liminf_le_of_frequently_le' ?_)) zero_le
    apply Eventually.frequently
    filter_upwards [hFinite] with m hm
    change (brownianMelonDriverLaw.map (standardBrownianRectangleSheet (u m))) (U n) ≤ 0
    rw [Measure.map_apply (measurable_standardBrownianRectangleSheet _) (hOpen n).measurableSet]
    apply le_of_eq (measure_eq_zero_iff_ae_notMem.mpr ?_)
    apply ae_of_all
    intro p hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp hp
    exact hq.not_ge (hm p _ q.val.1.1.prop _ q.val.1.2.prop _ q.val.2.1.prop _ q.val.2.2.prop
      q.prop.1 q.prop.2)
  filter_upwards [ae_all_iff.mpr fun n ↦ measure_eq_zero_iff_ae_notMem.mp (hZero n)] with f hf
  intro x₁ x₂ y z hx hy
  obtain ⟨n,hn⟩ := exists_nat_ge (max (max |x₁| |x₂|) (max |y| |z|))
  have hX₁ : x₁ ∈ I n := abs_le.mp ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hX₂ : x₂ ∈ I n := abs_le.mp ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hY : y ∈ I n := abs_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hZ : z ∈ I n := abs_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let q : D n := ⟨((⟨x₁,hX₁⟩,⟨x₂,hX₂⟩),(⟨y,hY⟩,⟨z,hZ⟩)),hx,hy⟩
  have hQ : f ∉ V n q := fun h ↦ hf n (mem_iUnion.mpr ⟨q,h⟩)
  change ¬ f (x₁,y)+f (x₂,z) < f (x₁,z)+f (x₂,y) at hQ
  have h := le_of_not_gt hQ
  linarith only [h]

end HalfSpaceKPZ.Polymer
