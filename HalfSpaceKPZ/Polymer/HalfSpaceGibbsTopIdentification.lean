module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsLineProfile
public import HalfSpaceKPZ.Polymer.RobinWallTailLimit
public import HalfSpaceKPZ.Polymer.AlmostSureContinuousMapping
import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # The actual Gibbs top line and the normalized Robin partition -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At the rounded even site, the centered exponentiated top line is
one half of the manuscript's exact normalized partition. -/
theorem ae_halfSpaceIntermediateTopProfile_exp_eq_roundedKernel {N : ℕ} (hN : 0 < N) (α : ℝ)
    (hα : 0 < latticeTheta N + α) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hReach : ⌊x*sqrt N/2⌋₊ ≤ ⌊t*N/2⌋₊) :
    let j := ⌊x*sqrt N/2⌋₊
    ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      2*exp (halfSpaceIntermediateLineProfile N α t 0 ω ((sqrt N)⁻¹*(2*j:ℕ))) =
        roundedRobinWallKernel N α t x ω := by
  intro j
  let T : ℕ := ⌊t*N/2⌋₊
  let θ := latticeTheta N
  let c := ((T+1:ℕ):ℝ)*log N
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hδ : 0 < (sqrt (N:ℝ))⁻¹ := inv_pos.mpr (sqrt_pos.mpr hNr)
  have hθ : 0 < θ := by dsimp [θ,latticeTheta]; positivity
  have hj : j ≤ T := hReach
  have htCast : (T:ℤ) = ⌊t*(N:ℝ)/2⌋ := by
    dsimp only [T]
    rw [← Int.floor_toNat,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
  have hxCast : (j:ℤ) = ⌊x*sqrt (N:ℝ)/2⌋ := by
    dsimp only [j]
    rw [← Int.floor_toNat,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
  have hStart : (approximateEvenSite N (0,0)).val = (0,0) := by simp [approximateEvenSite]
  have hEnd : (approximateEvenSite N (x,t)).val = ((T:ℤ)+j,(T:ℤ)-j) := by
    simp only [approximateEvenSite,htCast,hxCast]
  have hSteps : stepCount ((0,0):Site) ((T:ℤ)+j,(T:ℤ)-j) / 2 + 1 = T+1 := by
    unfold stepCount time
    simp only [zero_add,sub_zero]
    omega
  filter_upwards [ae_halfSpaceGibbsLines_exp_top_eq_partition T hθ hα] with ω hTop
  change 2*exp (halfSpaceGibbsLineProfile T θ α c (sqrt N)⁻¹ 0 ω ((sqrt N)⁻¹*(2*j:ℕ))) = _
  rw [halfSpaceGibbsLineProfile_apply_grid T θ α c hδ (2*j) 0 (by omega),
    halfSpaceGibbsCenteredSite_eq T θ α c (2*j) 0 ω (by omega),
    ite_eq_left (by omega : (2*j)%2 = 0),sub_zero,exp_add,
    show 2*(_*exp c) = exp c*(2*_) by ring,hTop j hj]
  unfold roundedRobinWallKernel normalizedLogGammaPartition
  rw [hStart,hEnd,hSteps,show exp c = (N:ℝ)^(T+1) by simp only [c,exp_natCast_mul,exp_log hNr]]

private theorem eventually_halfSpaceRoundedTopSite_reachable {t : ℝ} (ht : 0 < t) (x : ℝ≥0) :
    ∀ᶠ N : ℕ in atTop, ⌊(x:ℝ)*sqrt N/2⌋₊ ≤ ⌊t*N/2⌋₊ := by
  have hS : Tendsto (fun N : ℕ ↦ sqrt (N:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hS.eventually_ge_atTop ((x:ℝ)/t)] with N hN
  have h := (div_le_iff₀ ht).mp hN
  have h' := mul_le_mul_of_nonneg_right h (sqrt_nonneg (N:ℝ))
  rw [mul_comm (sqrt (N:ℝ)) t,mul_assoc,← sq,sq_sqrt (Nat.cast_nonneg N)] at h'
  exact Nat.floor_mono (by linarith)

/-- The exponentiated staggered top line at jointly rounded even sites
converges to the actual continuum Robin profile on the common noise. -/
theorem tendstoInDistribution_halfSpaceIntermediateTopAtRoundedEven {I : Type*} [Fintype I]
    (α : ℝ) {t : ℝ} (ht : 0 < t) (x : I → ℝ≥0)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun i ↦
      2*exp (halfSpaceIntermediateLineProfile N α t 0 ω
        ((sqrt (N:ℝ))⁻¹*(2*⌊(x i:ℝ)*sqrt N/2⌋₊:ℕ))))) atTop
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ stationaryRobinSHEKernel ht R 0 (x i) ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let d (i : I) : WalkLimitInput :=
    ⟨.reflected,α,(fun N ↦ approximateEvenSite N (0,0)),(fun N ↦ approximateEvenSite N (x i,t)),
      (0,0),(x i,t),ht,tendsto_scaled_approximateEvenSite _,tendsto_scaled_approximateEvenSite _,Or.inr le_rfl,
      Or.inr (x i).property,Eventually.of_forall fun N ↦
        ⟨Or.inr (position_approximateEvenSite_nonneg N (a := (0,0)) le_rfl),
          Or.inr (position_approximateEvenSite_nonneg N (a := (x i,t)) (x i).property)⟩⟩
  have hLaw := tendstoInDistribution_jointLogGammaPolymer d
  have hLimit : (fun ω ↦ WithLp.toLp 2 (fun i ↦ (d i).she ω)) =ᵐ[whiteNoiseLaw]
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ stationaryRobinSHEKernel ht R 0 (x i) ω)) := by
    have hSame (i : I) : (fun ω ↦ (d i).she ω) =ᵐ[whiteNoiseLaw]
        (fun ω ↦ stationaryRobinSHEKernel ht R 0 (x i) ω) := by
      rw [(d i).she_reflected rfl le_rfl (x i).property]
      exact R.ae_eq ⟨((0,0),((x i:ℝ),t)),le_rfl,(x i).property,ht⟩
    filter_upwards [eventually_all.mpr hSame] with ω hω
    exact congrArg (WithLp.toLp 2) (funext hω)
  have hLimitLaw := hLaw.congr (fun _ ↦ EventuallyEq.rfl) hLimit
  refine ⟨fun N ↦ ?_,hLimitLaw.aemeasurable_limit,hLimitLaw.tendsto.congr' ?_⟩
  · refine (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp_aemeasurable (Measurable.of_eval fun i ↦ ?_).aemeasurable
    exact (((ContinuousMap.measurable_eval _).comp (measurable_halfSpaceIntermediateLineProfile N α t 0)).exp).const_mul _
  · have hθ : ∀ᶠ N : ℕ in atTop, 0 < latticeTheta N+α := by
      filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (-α)] with N hN
      change -α < sqrt (N:ℝ) at hN
      unfold latticeTheta
      linarith
    have hSites : ∀ᶠ N : ℕ in atTop, ∀ i : I, ⌊(x i:ℝ)*sqrt N/2⌋₊ ≤ ⌊t*N/2⌋₊ :=
      eventually_all.mpr (fun i ↦ eventually_halfSpaceRoundedTopSite_reachable ht (x i))
    filter_upwards [eventually_gt_atTop (0:ℕ),hθ,hSites] with N hN hαN hs
    apply Subtype.ext
    apply Measure.map_congr
    have hGrid (i : I) := ae_halfSpaceIntermediateTopProfile_exp_eq_roundedKernel hN α hαN ht.le (x i).property (hs i)
    filter_upwards [eventually_all.mpr hGrid] with ω hω
    exact congrArg (WithLp.toLp 2) (funext fun i ↦ (hω i).symm)

/-- The log height under the centered staggered top profile has the
joint rounded-grid limit `log Z - log 2`, including points at the wall. -/
theorem tendstoInDistribution_halfSpaceIntermediateTopLogAtRoundedEven {I : Type*} [Fintype I]
    (α : ℝ) {t : ℝ} (ht : 0 < t) (x : I → ℝ≥0)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun i ↦
      halfSpaceIntermediateLineProfile N α t 0 ω
        ((sqrt (N:ℝ))⁻¹*(2*⌊(x i:ℝ)*sqrt N/2⌋₊:ℕ)))) atTop
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ log (stationaryRobinSHEKernel ht R 0 (x i) ω)-log 2))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let E := WithLp 2 (I → ℝ)
  let G (u : E) := WithLp.toLp 2 (fun i ↦ log (u i)-log 2)
  have mG : Measurable G := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.log).sub_const _)
  have cG (u : E) (hu : ∀ i, 0 < u i) : ContinuousAt G u := by
    apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    have hEval : ContinuousAt (fun z : E ↦ z i) u :=
      (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).continuousAt
    have hLog : ContinuousAt (fun z : E ↦ log (z i)) u := ContinuousAt.comp' (continuousAt_log (hu i).ne') hEval
    exact hLog.sub continuousAt_const
  have h := tendstoInDistribution_comp_of_ae_continuousAt
    (tendstoInDistribution_halfSpaceIntermediateTopAtRoundedEven α ht x R) mG ?_
  · refine h.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
    unfold Function.comp
    apply congrArg (WithLp.toLp 2)
    funext i
    change log (2*exp _) - log 2 = _
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,add_sub_cancel_left]
  · filter_upwards [R.ae_pos_robin α] with ω hω
    exact cG _ (fun i ↦ hω ⟨((0,0),((x i:ℝ),t)),le_rfl,(x i).property,ht⟩)

end HalfSpaceKPZ.Polymer
