import AggarwalHuang.TallRectangleEmpirical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth inverse quantiles on intervals with positive density
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem upperTailQuantile_eq_of_strictAntiOn {F : ℝ → ℝ} {a b x r : ℝ}
    (hF : Antitone F) (hStrict : StrictAntiOn F (Ioo a b)) (hx : x ∈ Ioo a b)
    (hFx : F x = r) : upperTailQuantile F r = x := by
  have hMem : x ∈ {z : ℝ | r ≤ F z} := hFx.ge
  have hU : x ∈ upperBounds {z : ℝ | r ≤ F z} := by
    intro z hz
    by_contra! hZ
    obtain ⟨w,hw₀,hw₁⟩ := exists_between (lt_min hZ hx.2)
    have hw : w ∈ Ioo a b := ⟨hx.1.trans hw₀,hw₁.trans_le (min_le_right _ _)⟩
    have hh := (hF (hw₁.le.trans (min_le_left _ _))).trans_lt (hStrict hx hw hw₀)
    exact (not_lt_of_ge (show r ≤ F z from hz)) (hh.trans_eq hFx)
  exact le_antisymm (csSup_le ⟨x,hMem⟩ hU) (le_csSup ⟨x,hU⟩ hMem)

theorem contDiffOn_quantile_of_positive_density
    {k : WithTop ℕ∞} (hk : 1 ≤ k) {F ρ γ : ℝ → ℝ} {a b c d : ℝ}
    (hF : ContDiffOn ℝ k F (Ioo a b))
    (hD : ∀ x ∈ Ioo a b, HasDerivAt F (-ρ x) x)
    (hρ : ∀ x ∈ Ioo a b, 0 < ρ x)
    (hMap : MapsTo γ (Ioo c d) (Ioo a b))
    (hInverse : ∀ y ∈ Ioo c d, F (γ y) = y) :
    ContDiffOn ℝ k γ (Ioo c d) := by
  have hAnti : StrictAntiOn F (Ioo a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo a b) hF.continuousOn
    intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    rw [(hD x hx).deriv]
    exact neg_lt_zero.mpr (hρ x hx)
  intro y hy
  let x := γ y
  have hx := hMap hy
  have hyx : F x = y := hInverse y hy
  have hC := hF.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hFD := (hD x hx).hasFDerivAt_equiv (neg_ne_zero.mpr (hρ x hx).ne')
  let G := hC.toOpenPartialHomeomorph F hFD (ne_of_gt (zero_lt_one.trans_le hk))
  have hG : y ∈ G.target := hyx ▸ hC.image_mem_toOpenPartialHomeomorph_target hFD (ne_of_gt (zero_lt_one.trans_le hk))
  have hGx : G.symm y = x := by
    rw [← hyx]
    exact G.left_inv (hC.mem_toOpenPartialHomeomorph_source hFD (ne_of_gt (zero_lt_one.trans_le hk)))
  have hGI : ContDiffAt ℝ k G.symm y := by
    apply G.contDiffAt_symm_deriv (neg_ne_zero.mpr (hρ x hx).ne') hG
    · rw [hGx]
      exact hD x hx
    · rw [hGx]
      exact hC
  have hNear : ∀ᶠ z in 𝓝 y, G.symm z ∈ Ioo a b := by
    apply hGI.continuousAt.preimage_mem_nhds
    rw [hGx]
    exact isOpen_Ioo.mem_nhds hx
  have hEq : G.symm =ᶠ[𝓝 y] γ := by
    filter_upwards [G.open_target.mem_nhds hG,isOpen_Ioo.mem_nhds hy,hNear] with z hGz hz hGz'
    exact hAnti.injOn hGz' (hMap hz) ((G.right_inv hGz).trans (hInverse z hz).symm)
  exact (hGI.congr_of_eventuallyEq hEq.symm).contDiffWithinAt

theorem deriv_quantile_of_positive_density
    {k : WithTop ℕ∞} (hk : 1 ≤ k) {F ρ γ : ℝ → ℝ} {a b c d y : ℝ}
    (hF : ContDiffOn ℝ k F (Ioo a b))
    (hD : ∀ x ∈ Ioo a b, HasDerivAt F (-ρ x) x)
    (hρ : ∀ x ∈ Ioo a b, 0 < ρ x)
    (hMap : MapsTo γ (Ioo c d) (Ioo a b))
    (hInverse : ∀ y ∈ Ioo c d, F (γ y) = y) (hy : y ∈ Ioo c d) :
    deriv γ y = -(ρ (γ y))⁻¹ := by
  have hG := (contDiffOn_quantile_of_positive_density hk hF hD hρ hMap hInverse).contDiffAt
    (isOpen_Ioo.mem_nhds hy)
  have hγ : DifferentiableAt ℝ γ y := hG.differentiableAt (ne_of_gt (zero_lt_one.trans_le hk))
  have hChain := (hD (γ y) (hMap hy)).comp y hγ.hasDerivAt
  have hIy : ∀ᶠ z in 𝓝 y, z ∈ Ioo c d := isOpen_Ioo.mem_nhds hy
  have hEq : F ∘ γ =ᶠ[𝓝 y] id := hIy.mono fun z hz => hInverse z hz
  have he := (hChain.congr_of_eventuallyEq hEq.symm).unique (hasDerivAt_id y)
  have hnz : ρ (γ y) ≠ 0 := (hρ _ (hMap hy)).ne'
  apply (mul_left_cancel₀ (show -ρ (γ y) ≠ 0 from neg_ne_zero.mpr hnz))
  rw [he,neg_mul_neg,mul_inv_cancel₀ hnz]

end

end AggarwalHuang
