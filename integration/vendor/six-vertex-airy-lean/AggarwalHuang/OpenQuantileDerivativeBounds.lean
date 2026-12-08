import AggarwalHuang.QuantileDerivativeBounds

/-!
# Uniform smooth actual quantiles on an open positive-density set

The positive-density set need not be an interval. A local inverse is
identified with the actual upper-tail quantile by global monotonicity
and strict decrease only on a small spatial interval. Uniform inverse
density and autonomous-equation bounds then apply on arbitrary open sets.
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem upperTailQuantile_eq_of_positive_density_open
    {F ρ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hAnti : Antitone F)
    (hContinuous : ContinuousOn F U)
    (hD : ∀ x ∈ U,HasDerivAt F (-ρ x) x) (hPositive : ∀ x ∈ U,0 < ρ x)
    {x r : ℝ} (hx : x ∈ U) (hInverse : F x=r) : upperTailQuantile F r=x := by
  obtain ⟨a,b,hxI,hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  have hStrict : StrictAntiOn F (Ioo a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo a b) (hContinuous.mono hSub)
    intro z hz
    rw [isOpen_Ioo.interior_eq] at hz
    rw [(hD z (hSub hz)).deriv]
    exact neg_lt_zero.mpr (hPositive z (hSub hz))
  exact upperTailQuantile_eq_of_strictAntiOn hAnti hStrict hxI hInverse

theorem contDiffAt_upperTailQuantile_of_positive_density_open
    {k : WithTop ℕ∞} (hk : 1 ≤ k) {F ρ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hAnti : Antitone F) (hF : ContDiffOn ℝ k F U)
    (hD : ∀ x ∈ U,HasDerivAt F (-ρ x) x) (hPositive : ∀ x ∈ U,0 < ρ x)
    {y : ℝ} (hMap : upperTailQuantile F y ∈ U) (hInverse : F (upperTailQuantile F y)=y) :
    ContDiffAt ℝ k (upperTailQuantile F) y := by
  let x := upperTailQuantile F y
  have hC := hF.contDiffAt (hU.mem_nhds hMap)
  have hFD := (hD x hMap).hasFDerivAt_equiv (neg_ne_zero.mpr (hPositive x hMap).ne')
  let G := hC.toOpenPartialHomeomorph F hFD (ne_of_gt (zero_lt_one.trans_le hk))
  have hG : y ∈ G.target := hInverse ▸ hC.image_mem_toOpenPartialHomeomorph_target hFD (ne_of_gt (zero_lt_one.trans_le hk))
  have hGx : G.symm y=x := by
    rw [← hInverse]
    exact G.left_inv (hC.mem_toOpenPartialHomeomorph_source hFD (ne_of_gt (zero_lt_one.trans_le hk)))
  have hGI : ContDiffAt ℝ k G.symm y := by
    apply G.contDiffAt_symm_deriv (neg_ne_zero.mpr (hPositive x hMap).ne') hG
    · rw [hGx]
      exact hD x hMap
    · rw [hGx]
      exact hC
  have hNear : ∀ᶠ z in 𝓝 y,G.symm z ∈ U := by
    apply hGI.continuousAt.preimage_mem_nhds
    rw [hGx]
    exact hU.mem_nhds hMap
  have hEq : upperTailQuantile F =ᶠ[𝓝 y] G.symm := by
    filter_upwards [G.open_target.mem_nhds hG,hNear] with z hz hUz
    exact upperTailQuantile_eq_of_positive_density_open hU hAnti hF.continuousOn hD hPositive
      hUz (G.right_inv hz)
  exact hGI.congr_of_eventuallyEq hEq

theorem contDiffOn_upperTailQuantile_of_positive_density_open
    {k : WithTop ℕ∞} (hk : 1 ≤ k) {F ρ : ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hAnti : Antitone F) (hF : ContDiffOn ℝ k F U)
    (hD : ∀ x ∈ U,HasDerivAt F (-ρ x) x) (hPositive : ∀ x ∈ U,0 < ρ x)
    (hMap : MapsTo (upperTailQuantile F) V U)
    (hInverse : ∀ y ∈ V,F (upperTailQuantile F y)=y) :
    ContDiffOn ℝ k (upperTailQuantile F) V := by
  intro y hy
  exact (contDiffAt_upperTailQuantile_of_positive_density_open hk hU hAnti hF hD hPositive
    (hMap hy) (hInverse y hy)).contDiffWithinAt

theorem deriv_upperTailQuantile_of_positive_density_open
    {k : WithTop ℕ∞} (hk : 1 ≤ k) {F ρ : ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hAnti : Antitone F) (hF : ContDiffOn ℝ k F U)
    (hD : ∀ x ∈ U,HasDerivAt F (-ρ x) x) (hPositive : ∀ x ∈ U,0 < ρ x)
    (hMap : MapsTo (upperTailQuantile F) V U)
    (hInverse : ∀ y ∈ V,F (upperTailQuantile F y)=y) {y : ℝ} (hy : y ∈ V) :
    deriv (upperTailQuantile F) y=-(ρ (upperTailQuantile F y))⁻¹ := by
  have hγ := (contDiffAt_upperTailQuantile_of_positive_density_open hk hU hAnti hF hD hPositive
    (hMap hy) (hInverse y hy)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hk))
  have hChain := (hD (upperTailQuantile F y) (hMap hy)).comp y hγ.hasDerivAt
  have hEvent : ∀ᶠ z in 𝓝 y,z ∈ V := hV.mem_nhds hy
  have hEq : F ∘ upperTailQuantile F =ᶠ[𝓝 y] id :=
    hEvent.mono fun z hz => hInverse z hz
  have hOne := (hChain.congr_of_eventuallyEq hEq.symm).unique (hasDerivAt_id y)
  have hNonzero : ρ (upperTailQuantile F y) ≠ 0 := (hPositive _ (hMap hy)).ne'
  apply mul_left_cancel₀ (show -ρ (upperTailQuantile F y) ≠ 0 from neg_ne_zero.mpr hNonzero)
  rw [hOne,neg_mul_neg,mul_inv_cancel₀ hNonzero]

/-- The bound depends only on the number of derivatives, density
derivative bound, and lower density. No spatial connectedness is used. -/
theorem exists_uniform_upperTailQuantile_derivative_bound_open (n : ℕ) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C > 0,∀ {ρ F : ℝ → ℝ} {U V : Set ℝ},IsOpen U → IsOpen V → Antitone F →
      HasBoundedDerivatives n B ρ U → (∀ x ∈ U,η ≤ ρ x) →
      (∀ x ∈ U,HasDerivAt F (-ρ x) x) → MapsTo (upperTailQuantile F) V U →
      (∀ y ∈ V,F (upperTailQuantile F y)=y) →
      ContDiffOn ℝ ((n:WithTop ℕ∞)+1) (upperTailQuantile F) V ∧
        ∀ j ≤ n,∀ y ∈ V,|iteratedDeriv (j+1) (upperTailQuantile F) y| ≤ C := by
  let W := inverseDensityDerivativeBound B η n
  have hW : 0 ≤ W := inverseDensityDerivativeBound_nonneg B hη n
  let M := ∑ j ∈ Finset.range (n+1),autonomousDerivativeBound W j 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => autonomousDerivativeBound_nonneg hW j 0
  refine ⟨1+M,by linarith only [hM],?_⟩
  intro ρ F U V hU hV hAnti hρ hLower hD hMap hInverse
  have hF : ContDiffOn ℝ ((n:WithTop ℕ∞)+1) F U := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen hU).mpr
    refine ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    exact hρ.1.neg.congr (fun x hx => (hD x hx).deriv)
  have hk : (1:WithTop ℕ∞) ≤ (n:WithTop ℕ∞)+1 := le_add_of_nonneg_left (by positivity)
  have hPositive (x : ℝ) (hx : x ∈ U) : 0 < ρ x := hη.trans_le (hLower x hx)
  have hγ := contDiffOn_upperTailQuantile_of_positive_density_open hk hU hAnti hF hD hPositive hMap hInverse
  have hEq (y : ℝ) (hy : y ∈ V) : deriv (upperTailQuantile F) y=-(ρ (upperTailQuantile F y))⁻¹ :=
    deriv_upperTailQuantile_of_positive_density_open hk hU hV hAnti hF hD hPositive hMap hInverse hy
  have hSD := hasBoundedDerivatives_neg_inv hB hη hU hLower hρ
  refine ⟨hγ,?_⟩
  intro j hj y hy
  have hDiff (x : ℝ) (hx : x ∈ V) : DifferentiableAt ℝ (upperTailQuantile F) x :=
    (hγ.contDiffAt (hV.mem_nhds hx)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hk))
  have hBD := abs_iteratedDeriv_of_autonomous_ode_le hW hV hU
    (hSD.mono_order hj) hMap hDiff hEq y hy
  have hTerm : autonomousDerivativeBound W j 0 ≤ M :=
    Finset.single_le_sum (fun i _ => autonomousDerivativeBound_nonneg hW i 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact hBD.trans (hTerm.trans (le_add_of_nonneg_left zero_le_one))

/-- A lower density bound only on the quantile image suffices. The
spatial set is the actual open positivity superlevel set. -/
theorem exists_uniform_upperTailQuantile_derivative_bound_of_image_lower
    (n : ℕ) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C > 0,∀ {ρ F : ℝ → ℝ} {V : Set ℝ},Continuous ρ → IsOpen V → Antitone F →
      HasBoundedDerivatives n B ρ {x | η/2 < ρ x} →
      (∀ x,η/2 < ρ x → HasDerivAt F (-ρ x) x) →
      (∀ y ∈ V,η ≤ ρ (upperTailQuantile F y)) →
      (∀ y ∈ V,F (upperTailQuantile F y)=y) →
      ContDiffOn ℝ ((n:WithTop ℕ∞)+1) (upperTailQuantile F) V ∧
        ∀ j ≤ n,∀ y ∈ V,|iteratedDeriv (j+1) (upperTailQuantile F) y| ≤ C := by
  obtain ⟨C,hC,hBound⟩ := exists_uniform_upperTailQuantile_derivative_bound_open n hB (half_pos hη)
  refine ⟨C,hC,?_⟩
  intro ρ F V hContinuous hV hAnti hρ hD hLower hInverse
  apply hBound (isOpen_lt continuous_const hContinuous) hV hAnti hρ
    (fun _ hx => hx.le) (fun x hx => hD x hx) _ hInverse
  intro y hy
  have h := hLower y hy
  change η/2 < ρ (upperTailQuantile F y)
  linarith only [h,hη]

end
end AggarwalHuang
