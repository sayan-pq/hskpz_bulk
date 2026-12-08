import AggarwalHuang.DysonContourArcs

/-!
# Exact integrals under a local modification of a native contour

Only a primitive on the region where the contour changes is needed. A local
potential difference vanishes outside that region, so the right FTC proves
the exact identity without a global homotopy-invariance black box.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem DysonContourArc.integral_eq_of_local_primitive {a b : ℝ} (hab : a ≤ b)
    (γ δ : DysonContourArc a b) {K U : Set ℂ} (hK : IsClosed K)
    (hOutside : ∀ q : ℝ,γ.path q ∉ K → δ.path q=γ.path q)
    (hInside : ∀ q ∈ Icc a b,γ.path q ∈ K → γ.path q ∈ U ∧ δ.path q ∈ U)
    (hA : δ.path a=γ.path a) (hB : δ.path b=γ.path b)
    {f P : ℂ → ℂ} (hP : ∀ z ∈ U,HasDerivAt P (f z) z)
    (hfγ : ContinuousOn f (γ.path '' Icc a b))
    (hfδ : ContinuousOn f (δ.path '' Icc a b)) : δ.integral f=γ.integral f := by
  let H (q : ℝ) := P (δ.path q)-P (γ.path q)
  have hCont : ContinuousOn H (Icc a b) := by
    intro q hq
    by_cases hqK : γ.path q ∈ K
    · obtain ⟨hγ,hδ⟩ := hInside q hq hqK
      exact ((hP _ hδ).continuousAt.comp_continuousWithinAt (δ.continuousOn_path q hq)).sub
        ((hP _ hγ).continuousAt.comp_continuousWithinAt (γ.continuousOn_path q hq))
    · have hO : ∀ᶠ r in 𝓝[Icc a b] q,γ.path r ∉ K :=
        (γ.continuousOn_path q hq).tendsto.eventually (hK.isOpen_compl.mem_nhds hqK)
      have hEq : H =ᶠ[𝓝[Icc a b] q] (fun _ => (0:ℂ)) := hO.mono (fun r hr => by
        dsimp only [H]
        rw [hOutside r hr,sub_self])
      exact continuousWithinAt_const.congr_of_eventuallyEq hEq (by
        dsimp only [H]
        rw [hOutside q hqK,sub_self])
  have hD (q : ℝ) (hq : q ∈ Ioo a b) :
      HasDerivWithinAt H (δ.velocity q*f (δ.path q)-γ.velocity q*f (γ.path q)) (Ioi q) q := by
    by_cases hqK : γ.path q ∈ K
    · obtain ⟨hγ,hδ⟩ := hInside q ⟨hq.1.le,hq.2.le⟩ hqK
      exact ((hP _ hδ).scomp_hasDerivWithinAt q (δ.hasDerivWithinAt_path q hq)).sub
        ((hP _ hγ).scomp_hasDerivWithinAt q (γ.hasDerivWithinAt_path q hq))
    · have hCγ : ContinuousAt γ.path q :=
        γ.continuousOn_path.continuousAt (Icc_mem_nhds hq.1 hq.2)
      have hO : ∀ᶠ r in 𝓝 q,γ.path r ∉ K := hCγ.tendsto.eventually
        (hK.isOpen_compl.mem_nhds hqK)
      have hEq : δ.path =ᶠ[𝓝 q] γ.path := hO.mono (fun r hr => hOutside r hr)
      have hDγ : HasDerivWithinAt δ.path (γ.velocity q) (Ioi q) q :=
        (γ.hasDerivWithinAt_path q hq).congr_of_eventuallyEq
          (hEq.filter_mono nhdsWithin_le_nhds) (hOutside q hqK)
      have hV : δ.velocity q=γ.velocity q :=
        UniqueDiffWithinAt.eq_deriv (Ioi q) (uniqueDiffWithinAt_Ioi q)
          (δ.hasDerivWithinAt_path q hq) hDγ
      have hHEq : H =ᶠ[𝓝 q] (fun _ => (0:ℂ)) := hEq.mono (fun r hr => by
        dsimp only [H]
        rw [hr,sub_self])
      have hHq : H q=0 := by dsimp only [H]; rw [hOutside q hqK,sub_self]
      have hZero : HasDerivWithinAt H 0 (Ioi q) q :=
        (hasDerivWithinAt_const q (Ioi q) (0:ℂ)).congr_of_eventuallyEq
          (hHEq.filter_mono nhdsWithin_le_nhds) hHq
      simpa only [hV,hOutside q hqK,sub_self] using hZero
  have hIγ := γ.intervalIntegrable_integrand hab hfγ
  have hIδ := δ.intervalIntegrable_integrand hab hfδ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hCont hD (hIδ.sub hIγ)
  apply sub_eq_zero.mp
  unfold DysonContourArc.integral
  rw [←intervalIntegral.integral_sub hIδ hIγ]
  simpa only [H,hA,hB,sub_self] using hFTC

/-- For a holomorphic function the local primitive is constructed on the patch
disk, while the rest of either contour is subject only to continuity. -/
theorem DysonContourArc.integral_eq_of_local_holomorphic {a b : ℝ} (hab : a ≤ b)
    (γ δ : DysonContourArc a b) {K : Set ℂ} (hK : IsClosed K) (s : ℂ) (r : ℝ)
    (hOutside : ∀ q : ℝ,γ.path q ∉ K → δ.path q=γ.path q)
    (hInside : ∀ q ∈ Icc a b,γ.path q ∈ K →
      γ.path q ∈ Metric.ball s r ∧ δ.path q ∈ Metric.ball s r)
    (hA : δ.path a=γ.path a) (hB : δ.path b=γ.path b)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball s r))
    (hfγ : ContinuousOn f (γ.path '' Icc a b))
    (hfδ : ContinuousOn f (δ.path '' Icc a b)) : δ.integral f=γ.integral f := by
  obtain ⟨P,hP⟩ := hf.isExactOn_ball
  exact γ.integral_eq_of_local_primitive hab δ hK hOutside hInside hA hB hP hfγ hfδ

end
end AggarwalHuang
