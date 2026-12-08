import AggarwalHuang.DysonEmpiricalConvergence
import AggarwalHuang.DysonHeightGraphExistence

/-!
# Convergence of the regularized reciprocal moment
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private def dysonReciprocalDistance (h s y : ℝ) : ℝ := (dysonDistanceSq (s-y) h)⁻¹

private theorem dysonReciprocalDistance_nonneg (h s y : ℝ) :
    0 ≤ dysonReciprocalDistance h s y := by
  unfold dysonReciprocalDistance dysonDistanceSq
  positivity

private theorem dysonReciprocalDistance_le {h : ℝ} (hh : 0 < h) (s y : ℝ) :
    dysonReciprocalDistance h s y ≤ (h^2)⁻¹ :=
  inv_anti₀ (sq_pos_of_pos hh) (le_add_of_nonneg_left (sq_nonneg _))

private theorem continuous_dysonReciprocalDistance {h : ℝ} (hh : 0 < h) (s : ℝ) :
    Continuous (dysonReciprocalDistance h s) := by
  unfold dysonReciprocalDistance dysonDistanceSq
  exact ((((continuous_const.sub continuous_id).pow 2).add continuous_const).inv₀ fun y =>
    (add_pos_of_nonneg_of_pos (sq_nonneg (s-y)) (sq_pos_of_pos hh)).ne')

private theorem abs_dysonReciprocalDistance_sub_le {h : ℝ} (hh : 0 < h) (y s r : ℝ) :
    |dysonReciprocalDistance h s y-dysonReciprocalDistance h r y| ≤ (h^3)⁻¹*|s-r| := by
  let f (s : ℝ) := dysonReciprocalDistance h s y
  let D (s : ℝ) := dysonDistanceSq (s-y) h
  have hD (s : ℝ) : 0 < D s := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hh)
  have hdf (s : ℝ) : HasDerivAt f (-(2*(s-y))/(D s)^2) s := by
    have h := (((hasDerivAt_id s).sub_const y).pow 2).add_const (h^2)
    convert h.inv (hD s).ne' using 1
    · rfl
    · norm_num [D, dysonDistanceSq, id_eq]
  have hNorm (s : ℝ) : ‖-(2*(s-y))/(D s)^2‖ ≤ (h^3)⁻¹ := by
    have hS : 2 * |s-y| * h ≤ D s := by
      dsimp only [D,dysonDistanceSq]
      nlinarith only [sq_nonneg (|s-y|-h),sq_abs (s-y)]
    have hD' : h^2 ≤ D s := le_add_of_nonneg_left (sq_nonneg _)
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_pos (sq_pos_of_pos (hD s)),inv_eq_one_div,div_le_div_iff₀
      (sq_pos_of_pos (hD s)) (pow_pos hh _),one_mul]
    calc
      _ = (2 * |s-y| * h)*h^2 := by ring
      _ ≤ D s*h^2 := mul_le_mul_of_nonneg_right hS (sq_nonneg _)
      _ ≤ _ := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hD' (hD s).le
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun s => -(2*(s-y))/(D s)^2)
    (fun s _ => (hdf s).hasDerivWithinAt) (fun s _ => hNorm s) (mem_univ r) (mem_univ s)
  simpa only [f,Real.norm_eq_abs] using h

theorem abs_dysonHeightMass_div_sub_le {n : ℕ} (x : Fin (n+1) → ℝ)
    {h : ℝ} (hh : 0 < h) (s r : ℝ) :
    |dysonHeightMass x s h/criticalCount n-dysonHeightMass x r h/criticalCount n| ≤
      (h^3)⁻¹*|s-r| := by
  have hN := criticalCount_pos n
  rw [← sub_div,abs_div,abs_of_pos hN,div_le_iff₀ hN]
  unfold dysonHeightMass
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    abs_dysonReciprocalDistance_sub_le hh (x i) s r).trans_eq ?_)
  simp [criticalCount,nsmul_eq_mul,mul_comm]

theorem squareRootEdgeRegularizedMoment_eq_ofReal_integral {h : ℝ} (hh : 0 < h) (s : ℝ) :
    squareRootEdgeRegularizedMoment s h =
      ENNReal.ofReal (∫ y, dysonReciprocalDistance h s y ∂squareRootEdgeMeasure) := by
  have hI : Integrable (dysonReciprocalDistance h s) squareRootEdgeMeasure := by
    refine Integrable.of_bound (continuous_dysonReciprocalDistance hh s).aestronglyMeasurable
      (h^2)⁻¹ (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (dysonReciprocalDistance_nonneg h s y)]
    exact dysonReciprocalDistance_le hh s y
  exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (dysonReciprocalDistance_nonneg h s))).symm

theorem tendsto_squareRootDysonHeightMass {m : ℕ → ℕ} {η : ℕ → ℝ}
    (x : ∀ j, Fin (m j+1) → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {h : ℝ} (hh : 0 < h) (s : ℝ) :
    Tendsto (fun j => dysonHeightMass (fun i => x j i/criticalCount (m j)) s h /
      criticalCount (m j)) atTop (𝓝 (squareRootEdgeRegularizedMoment s h).toReal) := by
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_dysonReciprocalDistance hh s)
      ((h^2)⁻¹) fun y => by
        rw [Real.norm_of_nonneg (dysonReciprocalDistance_nonneg h s y)]
        exact dysonReciprocalDistance_le hh s y
  have hWeak := tendsto_squareRootDysonEmpiricalLaw x hη hx
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hR : (∫ y, f y ∂squareRootEdgeMeasure) = (squareRootEdgeRegularizedMoment s h).toReal := by
    have hNonneg : 0 ≤ ∫ y, dysonReciprocalDistance h s y ∂squareRootEdgeMeasure :=
      integral_nonneg (dysonReciprocalDistance_nonneg h s)
    rw [squareRootEdgeRegularizedMoment_eq_ofReal_integral hh,ENNReal.toReal_ofReal hNonneg]
    rfl
  change Tendsto _ atTop (𝓝 (∫ y, f y ∂squareRootEdgeMeasure)) at hT
  rw [hR] at hT
  apply hT.congr
  intro j
  rw [integral_dysonEmpiricalLaw _ f.continuous.measurable]
  rfl

/-- The finite height graph stays uniformly above the real axis on a
fixed neighborhood of the support. -/
theorem eventually_squareRootDysonHeightMass_gt_near_support
    {m : ℕ → ℕ} {η : ℕ → ℝ} (x : ∀ j, Fin (m j+1) → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {t : ℝ} (ht : 0 < t) :
    ∃ h > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ s : ℝ,
      (∃ y ∈ squareRootEdgeMeasure.support, |s-y| ≤ δ) →
      t⁻¹ < dysonHeightMass (fun i => x j i/criticalCount (m j)) s h / criticalCount (m j) := by
  let K := squareRootEdgeMeasure.support
  have hK : IsCompact K := by rw [show K = _ from squareRootEdgeMeasure_support]; exact isCompact_Icc
  let C := t⁻¹+2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLarge := squareRootEdge_regularizedMoment_uniform (ENNReal.ofReal C) ENNReal.ofReal_lt_top
  have hPos : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨h,hh,hH⟩ := (hPos.and hLarge).exists
  have hh₀ : 0 < h := hh
  let δ := h^3/4
  have hδ : 0 < δ := div_pos (pow_pos hh₀ _) (by norm_num)
  have hCover : K ⊆ ⋃ p ∈ K, Metric.ball p δ := by
    intro p hp
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,Metric.mem_ball_self hδ⟩⟩
  obtain ⟨F,hFK,hFinite,hF⟩ := hK.elim_finite_subcover_image
    (fun p _ => Metric.isOpen_ball (x := p) (ε := δ)) hCover
  letI := hFinite.fintype
  have hLower (p : F) : t⁻¹+1 < (squareRootEdgeRegularizedMoment p h).toReal := by
    have hi := hH p (hFK p.property)
    have hTop : squareRootEdgeRegularizedMoment p h ≠ ⊤ := by
      rw [squareRootEdgeRegularizedMoment_eq_ofReal_integral hh₀]
      exact ENNReal.ofReal_ne_top
    have hI := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hTop).mpr hi
    rw [ENNReal.toReal_ofReal hC] at hI
    dsimp only [C] at hI
    linarith
  have hJ : ∀ᶠ j in atTop, ∀ p : F,
      t⁻¹+1 < dysonHeightMass (fun i => x j i/criticalCount (m j)) p h / criticalCount (m j) :=
    eventually_all.mpr fun p => (tendsto_squareRootDysonHeightMass x hη hx hh₀ p).eventually
      (Ioi_mem_nhds (hLower p))
  refine ⟨h,hh₀,δ,hδ,?_⟩
  filter_upwards [hJ] with j hj s hs
  obtain ⟨y,hy,hyS⟩ := hs
  obtain ⟨p,hp,hyB⟩ := mem_iUnion₂.mp (hF hy)
  have hyP : |y-p| < δ := by simpa only [Metric.mem_ball,Real.dist_eq] using hyB
  have hSP : |s-p| ≤ 2*δ := by
    have hTri := abs_sub_le s y p
    linarith
  have hL := abs_dysonHeightMass_div_sub_le (fun i => x j i/criticalCount (m j)) hh₀ s p
  have hD : (h^3)⁻¹*(2*δ) = 1/2 := by dsimp only [δ]; field_simp [hh₀.ne']; ring
  have hDiff := (abs_le.mp (hL.trans ((mul_le_mul_of_nonneg_left hSP (by positivity :
    0 ≤ (h^3)⁻¹)).trans_eq hD))).1
  have hT := hj ⟨p,hp⟩
  linarith only [hDiff,hT]

end

end AggarwalHuang
