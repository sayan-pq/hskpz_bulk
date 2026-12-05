module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong continuity of weighted pullbacks on L² -/

noncomputable section

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- Strong convergence of isometries extends from points arbitrarily close
to the intended argument. -/
theorem tendsto_isometry_apply_of_approximations {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T : ℕ → X → Y) (U : X → Y) (hT : ∀ N, Isometry (T N)) (hU : Isometry U) (f : X)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ g : X, dist f g ≤ ε ∧ Tendsto (fun N ↦ T N g) atTop (𝓝 (U g))) :
    Tendsto (fun N ↦ T N f) atTop (𝓝 (U f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/4 := div_pos hε (by norm_num)
  obtain ⟨g,hg,hLim⟩ := hApprox (ε/4) hε'
  filter_upwards [Metric.tendsto_nhds.mp hLim (ε/4) hε'] with N hAt
  calc
    dist (T N f) (U f) ≤ dist (T N f) (T N g) + (dist (T N g) (U g) + dist (U g) (U f)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε := by rw [(hT N).dist_eq,hU.dist_eq,dist_comm g f]; linarith

/-- Weighted pullbacks that act isometrically on L² converge strongly if the
maps and weights converge pointwise and their preimages of compact sets
are eventually in a common compact set. -/
theorem tendsto_weightedPullback_L2 {X : Type*} [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [WeaklyLocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.Regular]
    (T : ℕ → Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) (U : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (e : ℕ → X → X) (u : X → X) (s : ℕ → ℝ) (v : ℝ) (he : ∀ N,Continuous (e N)) (hu : Continuous u)
    (hPoint : ∀ x,Tendsto (fun N ↦ e N x) atTop (𝓝 (u x))) (hWeight : Tendsto s atTop (𝓝 v))
    (hCompact : ∀ K : Set X, IsCompact K → ∃ B : Set X, IsCompact B ∧ u ⁻¹' K ⊆ B ∧
      ∀ᶠ N in atTop,(e N) ⁻¹' K ⊆ B)
    (hT : ∀ (N : ℕ) (g : X → ℝ) (hg : MemLp g 2 μ),
      ⇑(T N (hg.toLp g)) =ᵐ[μ] fun x ↦ s N*g (e N x))
    (hU : ∀ (g : X → ℝ) (hg : MemLp g 2 μ), ⇑(U (hg.toLp g)) =ᵐ[μ] fun x ↦ v*g (u x))
    (f : Lp ℝ 2 μ) : Tendsto (fun N ↦ T N f) atTop (𝓝 (U f)) := by
  have hDense (g : X → ℝ) (hm : MemLp g 2 μ) (hc : Continuous g) (hK : HasCompactSupport g) :
      Tendsto (fun N ↦ T N (hm.toLp g)) atTop (𝓝 (U (hm.toLp g))) := by
    let K := tsupport g
    obtain ⟨B,hB,hU₀,hB₀⟩ := hCompact K hK
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    let C := max M 0
    have hg (x : X) : |g x| ≤ C := by
      by_cases hx : x ∈ K
      · exact (show |g x| ≤ M by simpa only [Real.norm_eq_abs] using hM x hx).trans (le_max_left _ _)
      · have hz : g x = 0 := notMem_support.mp (fun hx' ↦ hx (subset_closure hx'))
        rw [hz,abs_zero]
        exact le_max_right _ _
    let W := |v|+1
    have hS : ∀ᶠ N in atTop, |s N| ≤ W :=
      (((continuous_abs.continuousAt.tendsto).comp hWeight).eventually_lt_const (lt_add_one _)).mono
        fun _ h ↦ h.le
    let G (N : ℕ) (x : X) := (s N*g (e N x)-v*g (u x))^2
    have hGI : Tendsto (fun N ↦ ∫ x,G N x ∂μ) atTop (𝓝 0) := by
      have hBμ : μ B ≠ ∞ := hB.measure_lt_top.ne
      have hBI : Integrable (B.indicator (fun _ ↦ (2*W*C)^2)) μ :=
        (integrableOn_const hBμ).integrable_indicator hB.measurableSet
      have hM' (N : ℕ) : Continuous (G N) :=
        (((hc.comp (he N)).const_mul _).sub ((hc.comp hu).const_mul _)).pow 2
      have hDom : ∀ᶠ N : ℕ in atTop, ∀ᵐ x ∂μ, ‖G N x‖ ≤ B.indicator (fun _ ↦ (2*W*C)^2) x := by
        filter_upwards [hS,hB₀] with N hSN hBN
        apply ae_of_all
        intro x
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx,Real.norm_of_nonneg (sq_nonneg _)]
          let a := s N*g (e N x)-v*g (u x)
          change a^2 ≤ _
          have hAbs : |a| ≤ 2*W*C := by
            unfold a
            apply (abs_sub _ _).trans
            rw [abs_mul,abs_mul]
            nlinarith [mul_le_mul hSN (hg (e N x)) (abs_nonneg _) (by positivity : 0 ≤ W),
              mul_le_mul (show |v| ≤ W from le_add_of_nonneg_right zero_le_one) (hg (u x))
                (abs_nonneg _) (by positivity : 0 ≤ W)]
          rw [← sq_abs a]
          exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
        · have he₀ : g (e N x) = 0 := notMem_support.mp (fun h ↦ hx (hBN (subset_closure h)))
          have hu₀ : g (u x) = 0 := notMem_support.mp (fun h ↦ hx (hU₀ (subset_closure h)))
          simp [G,he₀,hu₀,indicator_of_notMem hx]
      have hLim : ∀ᵐ x ∂μ, Tendsto (fun N ↦ G N x) atTop (𝓝 ((fun _ : X ↦ (0:ℝ)) x)) := by
        apply ae_of_all
        intro x
        have hC' : Tendsto (fun _ : ℕ ↦ v*g (u x)) atTop (𝓝 (v*g (u x))) := tendsto_const_nhds
        have hg' : Tendsto (fun N ↦ g (e N x)) atTop (𝓝 (g (u x))) :=
          hc.continuousAt.tendsto.comp (hPoint x)
        simpa only [G,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
          ((hWeight.mul hg').sub hC').pow 2
      simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
        (B.indicator (fun _ ↦ (2*W*C)^2)) (Eventually.of_forall fun N ↦ (hM' N).stronglyMeasurable.aestronglyMeasurable)
        hDom hBI hLim
    have hEq (N : ℕ) : ‖T N (hm.toLp g)-U (hm.toLp g)‖^2 = ∫ x,G N x ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (T N (hm.toLp g)) (U (hm.toLp g)),hT N g hm,hU g hm] with x hx hxT hxU
      rw [Real.inner_apply,hx,Pi.sub_apply,hxT,hxU]
      exact (pow_two _).symm
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h : Tendsto (fun N ↦ Real.sqrt (‖T N (hm.toLp g)-U (hm.toLp g)‖^2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (hGI.congr fun N ↦ (hEq N).symm)
    simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at h
    exact h
  apply tendsto_isometry_apply_of_approximations _ _ (fun N ↦ (T N).isometry) U.isometry f
  intro ε hε
  obtain ⟨g,hK,hApprox,hc,hm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ∞) (ENNReal.ofReal_pos.mpr hε).ne'
  let F := hm.toLp g
  refine ⟨F,?_,hDense g hm hc hK⟩
  show dist f F ≤ ε
  rw [dist_eq_norm,Lp.norm_def]
  have hEq : eLpNorm (⇑(f-F)) 2 μ = eLpNorm (⇑f-g) 2 μ :=
    eLpNorm_congr_ae ((Lp.coeFn_sub f F).trans (EventuallyEq.rfl.sub (MemLp.coeFn_toLp hm)))
  rw [hEq,← ENNReal.toReal_ofReal hε.le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hApprox

end HalfSpaceKPZ.Polymer
