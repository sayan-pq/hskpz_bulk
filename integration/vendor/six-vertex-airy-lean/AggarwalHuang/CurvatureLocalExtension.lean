import AggarwalHuang.CurvatureFiniteGluing

/-!
# Global extensions of local curvature profiles
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def curvatureLocalCutoff (η t : ℝ) : ℝ :=
  Real.smoothTransition (8*(t+11*η/8)/η)*Real.smoothTransition (8*(11*η/8-t)/η)

theorem contDiff_curvatureLocalCutoff (η : ℝ) : ContDiff ℝ 2 (curvatureLocalCutoff η) := by
  unfold curvatureLocalCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem curvatureLocalCutoff_eq_one {η t : ℝ} (hη : 0 < η)
    (ht : t ∈ Icc (-5*η/4) (5*η/4)) : curvatureLocalCutoff η t = 1 := by
  have hLeft : 1 ≤ 8*(t+11*η/8)/η := by
    apply (le_div_iff₀ hη).mpr
    linarith only [ht.1]
  have hRight : 1 ≤ 8*(11*η/8-t)/η := by
    apply (le_div_iff₀ hη).mpr
    linarith only [ht.2]
  rw [curvatureLocalCutoff,Real.smoothTransition.one_of_one_le hLeft,
    Real.smoothTransition.one_of_one_le hRight,mul_one]

theorem curvatureLocalCutoff_eq_zero_of_eleven_eighths {η t : ℝ} (hη : 0 < η)
    (ht : t ≤ -11*η/8 ∨ 11*η/8 ≤ t) : curvatureLocalCutoff η t = 0 := by
  rcases ht with h | h
  · have hArg : 8*(t+11*η/8)/η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hη.le
    rw [curvatureLocalCutoff,Real.smoothTransition.zero_of_nonpos hArg,zero_mul]
  · have hArg : 8*(11*η/8-t)/η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hη.le
    rw [curvatureLocalCutoff,Real.smoothTransition.zero_of_nonpos hArg,mul_zero]

theorem curvatureLocalCutoff_eq_zero {η t : ℝ} (hη : 0 < η)
    (ht : t ≤ -3*η/2 ∨ 3*η/2 ≤ t) : curvatureLocalCutoff η t = 0 := by
  apply curvatureLocalCutoff_eq_zero_of_eleven_eighths hη
  rcases ht with ht | ht
  · left; linarith only [ht,hη]
  · right; linarith only [ht,hη]

theorem contDiff_curvatureLocalExtension_of_three_halves {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioo (-3*η/2) (3*η/2))) :
    ContDiff ℝ 2 (fun t => curvatureLocalCutoff η t*g t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t ∈ Ioo (-3*η/2) (3*η/2)
  · exact (contDiff_curvatureLocalCutoff η).contDiffAt.mul (hg.contDiffAt (isOpen_Ioo.mem_nhds ht))
  · have hOutside : t < -11*η/8 ∨ 11*η/8 < t := by
      by_cases h : -3*η/2 < t
      · have h' : 3*η/2 ≤ t := le_of_not_gt (fun h' => ht ⟨h,h'⟩)
        right
        linarith only [h',hη]
      · left
        have h' : t ≤ -3*η/2 := le_of_not_gt h
        linarith only [h',hη]
    have hZero : (fun s => curvatureLocalCutoff η s*g s) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
      rcases hOutside with h | h
      · filter_upwards [eventually_lt_nhds h] with s hs
        rw [curvatureLocalCutoff_eq_zero_of_eleven_eighths hη (Or.inl hs.le),zero_mul]
      · filter_upwards [eventually_gt_nhds h] with s hs
        rw [curvatureLocalCutoff_eq_zero_of_eleven_eighths hη (Or.inr hs.le),zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => (0:ℝ)) t).congr_of_eventuallyEq hZero

theorem contDiff_curvatureLocalExtension {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioo (-2*η) (2*η))) :
    ContDiff ℝ 2 (fun t => curvatureLocalCutoff η t*g t) := by
  apply contDiff_curvatureLocalExtension_of_three_halves hη
  exact hg.mono (fun t ht => ⟨by linarith only [ht.1,hη],by linarith only [ht.2,hη]⟩)

theorem curvatureLocalExtension_eventuallyEq {η t : ℝ} (hη : 0 < η) (g : ℝ → ℝ)
    (ht : t ∈ Icc (-η) η) : (fun s => curvatureLocalCutoff η s*g s) =ᶠ[𝓝 t] g := by
  have hNear : Ioo (-5*η/4) (5*η/4) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith only [ht.1,hη]) (by linarith only [ht.2,hη])
  filter_upwards [hNear] with s hs
  rw [curvatureLocalCutoff_eq_one hη ⟨hs.1.le,hs.2.le⟩,one_mul]

theorem exists_global_curvatureProfile_extension {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioo (-2*η) (2*η))) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ ∀ t ∈ Icc (-η) η,
      G t = g t ∧ deriv G t = deriv g t ∧ deriv (deriv G) t = deriv (deriv g) t := by
  refine ⟨fun t => curvatureLocalCutoff η t*g t,contDiff_curvatureLocalExtension hη hg,fun t ht => ?_⟩
  have hEq := curvatureLocalExtension_eventuallyEq hη g ht
  exact ⟨hEq.self_of_nhds,hEq.deriv_eq,hEq.deriv.deriv_eq⟩

theorem exists_global_curvatureProfile_extension_of_three_halves {η : ℝ} (hη : 0 < η)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioo (-3*η/2) (3*η/2))) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ ∀ t ∈ Icc (-η) η,
      G t = g t ∧ deriv G t = deriv g t ∧ deriv (deriv G) t = deriv (deriv g) t := by
  refine ⟨fun t => curvatureLocalCutoff η t*g t,
    contDiff_curvatureLocalExtension_of_three_halves hη hg,fun t ht => ?_⟩
  have hEq := curvatureLocalExtension_eventuallyEq hη g ht
  exact ⟨hEq.self_of_nhds,hEq.deriv_eq,hEq.deriv.deriv_eq⟩

end

end AggarwalHuang
