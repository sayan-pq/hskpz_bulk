module

public import HalfSpaceKPZ.Polymer.KPZRankedHardGibbsLimit
public import HalfSpaceKPZ.Probability.BrownianHardBridgeLocalLimit
public import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromInitialProfiles
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Local Brownian increments of a strictly ordered hard Gibbs top curve -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BoundedContinuousFunction NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- A hard Gibbs top curve has variance-two two-sided Brownian local
increments at each deterministic point where its lower gap is positive. -/
theorem tendstoInDistribution_kpzHardTop_localBrownian {I : Type*} [Fintype I]
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (a : ℝ)
    (hGap : ∀ᵐ p ∂μ.toMeasure, p 1 a < p 0 a)
    (hGibbs : ∀ (b : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior 0 b T
      μ.toMeasure.map (fun p ↦ (E p, oySpatialTopBlockWindow 0 b T p)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel 0 b hT))
    (s : I → ℝ) {r : ℕ → ℝ≥0} (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n (p : ℕ → C(ℝ,ℝ)) i ↦ (r n:ℝ)⁻¹*(p 0 (a+(r n:ℝ)^2*s i)-p 0 a)) atTop
      (fun p i ↦ √2*twoSidedBrownianPath p (s i)) (fun _ ↦ μ.toMeasure) brownianPathPairLaw := by
  let W (n : ℕ) (p : ℕ → C(ℝ,ℝ)) (i : I) := (r n:ℝ)⁻¹*(p 0 (a+(r n:ℝ)^2*s i)-p 0 a)
  let V (p : BrownianPathPair) (i : I) := √2*twoSidedBrownianPath p (s i)
  have mW n : Measurable (W n) := Measurable.of_eval fun i ↦
    (((ContinuousMap.measurable_eval (a+(r n:ℝ)^2*s i)).comp (measurable_pi_apply (0:ℕ))).sub
      ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply (0:ℕ)))).const_mul _
  have mV : Measurable V := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval (s i)).comp measurable_twoSidedBrownianPath).const_mul _
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (mW n).aemeasurable) mV.aemeasurable).mpr
  intro f
  let T (n : ℕ) : ℝ≥0 := 2*r n
  have hT n : 0 < T n := mul_pos (by norm_num) (hr n)
  let b (n : ℕ) := a-(r n:ℝ)
  let E (n : ℕ) := oySpatialTopBlockExterior 0 (b n) (T n)
  let J (n : ℕ) := oySpatialTopBlockWindow 0 (b n) (T n)
  let K (n : ℕ) := kpzHardKernel 0 (b n) (hT n)
  let P (n : ℕ) (p : ℕ → C(ℝ,ℝ)) :=
    oySpatialPrefixParameters 0 0 (b n) (T n) (prefixProductProjection 1 (E n p))
  let F (n : ℕ) (g : Fin 1 → C(Iic (T n),ℝ)) := f (brownianCompactBridgeLocalIncrements s (r n) g)
  let G (n : ℕ) (e : OYSpatialTopBlockExterior 0 (b n) (T n)) := ∫ g, F n g ∂K n e
  have mE (n : ℕ) : Measurable (E n) := measurable_oySpatialTopBlockExterior 0 (b n) (T n)
  have mJ (n : ℕ) : Measurable (J n) := (continuous_oySpatialTopBlockWindow 0 (b n) (T n)).measurable
  have mF (n : ℕ) : Measurable (F n) :=
    (f.continuous.comp (continuous_brownianCompactBridgeLocalIncrements s (r n))).measurable
  have mG (n : ℕ) : Measurable (G n) := (mF n).stronglyMeasurable.integral_kernel.measurable
  have hG (n : ℕ) (p : ℕ → C(ℝ,ℝ)) :
      K n (E n p) = brownianHardNearestLowerCompactKernel 0 (√2) (hT n) (P n p) := by
    exact (kpzHardKernel_apply_eq_prefix 0 0 (b n) (hT n) (E n p)).trans
      (kpzHardPrefixKernel_apply 0 0 (b n) (hT n) _)
  have hBound (n : ℕ) (g : Fin 1 → C(Iic (T n),ℝ)) : ‖F n g‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have hFormula (n : ℕ) : (∫ p, F n (J n p) ∂μ.toMeasure) = ∫ p, G n (E n p) ∂μ.toMeasure := by
    let H : OYSpatialTopBlockExterior 0 (b n) (T n) × (Fin 1 → C(Iic (T n),ℝ)) → ℝ := F n ∘ Prod.snd
    have mH : Measurable H := (mF n).comp measurable_snd
    have hI : Integrable H ((μ.toMeasure.map (E n)).compProd (K n)) :=
      Integrable.of_bound mH.aestronglyMeasurable ‖f‖ (ae_of_all _ fun p ↦ hBound n p.2)
    have hMap := integral_map (μ := μ.toMeasure) ((mE n).prodMk (mJ n)).aemeasurable mH.aestronglyMeasurable
    change (∫ v, H v ∂μ.toMeasure.map (fun p ↦ (E n p,J n p))) = _ at hMap
    rw [hGibbs (b n) (T n) (hT n), Measure.integral_compProd hI] at hMap
    change (∫ e, G n e ∂μ.toMeasure.map (E n)) = _ at hMap
    exact hMap.symm.trans (integral_map (mE n).aemeasurable (mG n).aestronglyMeasurable)
  let Q := ∫ p, f (V p) ∂brownianPathPairLaw
  have hrR : Tendsto (fun n ↦ (r n:ℝ)) atTop (𝓝 0) := NNReal.continuous_coe.continuousAt.tendsto.comp hr₀
  have hB : Tendsto b atTop (𝓝 a) := by simpa only [b, sub_zero] using tendsto_const_nhds.sub hrR
  have hEnd (n : ℕ) : b n+(T n:ℝ) = a+(r n:ℝ) := by
    dsimp [b,T]
    ring
  have hEndL : Tendsto (fun n ↦ b n+(T n:ℝ)) atTop (𝓝 a) := by
    simp only [hEnd]
    simpa only [add_zero] using tendsto_const_nhds.add hrR
  have hPoint : ∀ᵐ p ∂μ.toMeasure, Tendsto (fun n ↦ G n (E n p)) atTop (𝓝 Q) := by
    filter_upwards [hGap] with p hp
    obtain ⟨c, hpc, hcz⟩ := exists_between hp
    have hx : Tendsto (fun n ↦ (P n p).1.1 0) atTop (𝓝 (p 0 a)) :=
      (p 0).continuous.continuousAt.tendsto.comp hB
    have hy : Tendsto (fun n ↦ (P n p).1.2 0) atTop (𝓝 (p 0 a)) :=
      (p 0).continuous.continuousAt.tendsto.comp hEndL
    have hWall : ∀ᶠ n in atTop, ∀ u, (P n p).2 u ≤ c := by
      obtain ⟨δ,hδ,hC⟩ := Metric.mem_nhds_iff.mp ((p 1).continuous.continuousAt (Iio_mem_nhds hpc))
      filter_upwards [hrR.eventually_lt_const hδ] with n hn u
      have hu : (u.val:ℝ) ≤ 2*(r n:ℝ) := by exact_mod_cast u.2
      change p 1 (b n+(u.val:ℝ)) ≤ c
      apply (hC ?_).le
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hu₀ : 0 ≤ (u.val:ℝ) := u.val.coe_nonneg
      dsimp [b]
      constructor <;> linarith only [hu, hu₀, hn]
    have h := tendsto_integral_brownianHardBridgeLocalIncrements (σ := √2) (by positivity)
      s hr hr₀ (fun n ↦ P n p) hcz hx hy hWall f
    refine h.congr' (Eventually.of_forall fun n ↦ ?_)
    change (∫ g, F n g ∂brownianHardNearestLowerCompactKernel 0 (√2) (hT n) (P n p)) = G n (E n p)
    rw [← hG]
  have hInt : Tendsto (fun n ↦ ∫ p, G n (E n p) ∂μ.toMeasure) atTop (𝓝 Q) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (tendsto_integral_of_dominated_convergence (μ := μ.toMeasure) (F := fun n p ↦ G n (E n p))
        (f := fun _ ↦ Q) (fun _ ↦ ‖f‖)
        (fun n ↦ ((mG n).comp (mE n)).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun p ↦ by
          change ‖∫ g, F n g ∂K n (E n p)‖ ≤ ‖f‖
          simpa only [probReal_univ, mul_one] using
            (norm_integral_le_of_norm_le_const (μ := K n (E n p)) (ae_of_all _ (hBound n)))) hPoint)
  have hTimes : ∀ᶠ n in atTop, ∀ i, |(r n:ℝ)*s i| < 1 := by
    rw [eventually_all]
    intro i
    have h : Tendsto (fun n ↦ (r n:ℝ)*s i) atTop (𝓝 0) := by simpa only [zero_mul] using hrR.mul_const (s i)
    have hAbs := h.abs
    rw [abs_zero] at hAbs
    exact hAbs.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  refine hInt.congr' ?_
  filter_upwards [hTimes] with n hn
  rw [← hFormula n]
  congr 1
  funext p
  change f (brownianCompactBridgeLocalIncrements s (r n) (J n p)) = f (W n p)
  apply congrArg (fun w : I → ℝ ↦ f w)
  funext i
  let u := (r n:ℝ)+(r n:ℝ)^2*s i
  have hR : 0 ≤ (r n:ℝ) := (r n).coe_nonneg
  have h1 : 0 ≤ u := by
    have h := mul_le_mul_of_nonneg_left (abs_lt.mp (hn i)).1.le hR
    dsimp [u]
    nlinarith only [h]
  have h2 : u.toNNReal ≤ T n := by
    apply Real.toNNReal_le_iff_le_coe.mpr
    have h := mul_le_mul_of_nonneg_left (abs_lt.mp (hn i)).2.le hR
    dsimp [u, T]
    nlinarith only [h]
  have hMid : r n ≤ T n := by change r n ≤ 2*r n; rw [two_mul]; exact le_add_of_nonneg_right zero_le
  change (r n:ℝ)⁻¹*(p 0 (b n+((min u.toNNReal (T n):ℝ≥0):ℝ))-
    p 0 (b n+((min (r n) (T n):ℝ≥0):ℝ))) = _
  rw [min_eq_left h2, min_eq_left hMid, Real.coe_toNNReal _ h1]
  have hArg : b n+u = a+(r n:ℝ)^2*s i := by dsimp [b,u]; ring
  have hC : b n+(r n:ℝ) = a := by dsimp [b]; ring
  rw [hArg, hC]

/-- Every actual large-duration ranked cluster has the exact variance-two
finite-dimensional local Brownian limit, before identifying its global law. -/
theorem tendstoInDistribution_oyLargeDurationRankedCluster_topLocalBrownian {I : Type*} [Fintype I]
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n)
    (hScale : Tendsto τ atTop atTop) (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) (a : ℝ)
    (s : I → ℝ) {r : ℕ → ℝ≥0} (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n (p : ℕ → C(ℝ,ℝ)) i ↦ (r n:ℝ)⁻¹*(p 0 (a+(r n:ℝ)^2*s i)-p 0 a)) atTop
      (fun p i ↦ √2*twoSidedBrownianPath p (s i)) (fun _ ↦ μ.toMeasure) brownianPathPairLaw := by
  obtain ⟨hOrdered, hGibbs⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  exact tendstoInDistribution_kpzHardTop_localBrownian μ a
    (hOrdered.mono fun _ hp ↦ hp a Nat.zero_lt_one) (hGibbs 0) s hr hr₀

end HalfSpaceKPZ.Polymer
