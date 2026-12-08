import AggarwalHuang.DysonContourArcs

/-!
# Native subarcs and path-only equality of their integrals
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable section

def DysonContourArc.subarc {a b c d : ℝ} (γ : DysonContourArc a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : DysonContourArc c d where
  path := γ.path
  velocity := γ.velocity
  continuousOn_path := γ.continuousOn_path.mono (Icc_subset_Icc hac hdb)
  hasDerivWithinAt_path q hq := γ.hasDerivWithinAt_path q
    ⟨hac.trans_lt hq.1,hq.2.trans_le hdb⟩
  intervalIntegrable_velocity := γ.intervalIntegrable_velocity.mono_set (by
    rw [uIcc_of_le hcd,uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb)

@[simp] theorem DysonContourArc.subarc_path {a b c d : ℝ} (γ : DysonContourArc a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (γ.subarc hac hcd hdb).path=γ.path := rfl

@[simp] theorem DysonContourArc.subarc_velocity {a b c d : ℝ} (γ : DysonContourArc a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (γ.subarc hac hcd hdb).velocity=γ.velocity := rfl

theorem DysonContourArc.velocity_eq_of_path_eqOn {a b : ℝ} (γ δ : DysonContourArc a b)
    (hPath : EqOn δ.path γ.path (Icc a b)) {q : ℝ} (hq : q ∈ Ioo a b) :
    δ.velocity q=γ.velocity q := by
  have hMem : ∀ᶠ r in 𝓝 q,r ∈ Icc a b := Icc_mem_nhds hq.1 hq.2
  have hEq : δ.path =ᶠ[𝓝 q] γ.path := hMem.mono (fun r hr => hPath hr)
  have hD : HasDerivWithinAt δ.path (γ.velocity q) (Ioi q) q :=
    (γ.hasDerivWithinAt_path q hq).congr_of_eventuallyEq
      (hEq.filter_mono nhdsWithin_le_nhds) (hPath ⟨hq.1.le,hq.2.le⟩)
  exact UniqueDiffWithinAt.eq_deriv (Ioi q) (uniqueDiffWithinAt_Ioi q)
    (δ.hasDerivWithinAt_path q hq) hD

/-- The native contour integral depends only on the specified path on the
parameter interval; different right-derivative representatives at endpoints
have no effect. -/
theorem DysonContourArc.integral_eq_of_path_eqOn {a b : ℝ} (hab : a ≤ b)
    (γ δ : DysonContourArc a b) (hPath : EqOn δ.path γ.path (Icc a b)) (f : ℂ → ℂ) :
    δ.integral f=γ.integral f := by
  unfold DysonContourArc.integral
  apply intervalIntegral.integral_congr_ae
  have hAE : ∀ᵐ q : ℝ ∂volume,q ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hAE] with q hqb hq
  rw [uIoc_of_le hab] at hq
  have hInterior : q ∈ Ioo a b := ⟨hq.1,lt_of_le_of_ne hq.2 hqb⟩
  rw [γ.velocity_eq_of_path_eqOn δ hPath hInterior,hPath ⟨hq.1.le,hq.2⟩]

theorem DysonContourArc.integral_eq_add_subarcs {a b c : ℝ} (γ : DysonContourArc a b)
    (hac : a ≤ c) (hcb : c ≤ b) {f : ℂ → ℂ}
    (hf : ContinuousOn f (γ.path '' Icc a b)) :
    γ.integral f=(γ.subarc le_rfl hac hcb).integral f+
      (γ.subarc hac hcb le_rfl).integral f := by
  have hI := γ.intervalIntegrable_integrand (hac.trans hcb) hf
  have hLeft : IntervalIntegrable (fun q => γ.velocity q*f (γ.path q)) volume a c :=
    hI.mono_set (by rw [uIcc_of_le hac,uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_right hcb)
  have hRight : IntervalIntegrable (fun q => γ.velocity q*f (γ.path q)) volume c b :=
    hI.mono_set (by rw [uIcc_of_le hcb,uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_left hac)
  exact (intervalIntegral.integral_add_adjacent_intervals hLeft hRight).symm

end
end AggarwalHuang
