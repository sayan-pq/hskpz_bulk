import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Two finite nets for a rectangular operator norm
-/

namespace AggarwalHuang

open Set
open scoped InnerProductSpace

noncomputable section

private theorem norm_apply_as_unit_inner {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] U) (v : V) (h : T v ≠ 0) :
    ∃ u : U, ‖u‖ = 1 ∧ ‖⟪u,T v⟫_ℂ‖ = ‖T v‖ := by
  let q := ‖T v‖
  let u : U := ((q:ℂ)⁻¹) • T v
  have hq : 0 < q := norm_pos_iff.mpr h
  refine ⟨u,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hq.le,inv_mul_cancel₀ hq.ne']
  · suffices hE : ⟪u,T v⟫_ℂ = (q:ℂ) by rw [hE,Complex.norm_real,Real.norm_of_nonneg hq.le]
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K]
    change star ((q:ℂ)⁻¹)*(q:ℂ)^2 = (q:ℂ)
    have hStar : star (q:ℂ) = (q:ℂ) := Complex.conj_ofReal q
    rw [star_inv₀,hStar]
    change (q:ℂ)⁻¹*(q:ℂ)^2 = (q:ℂ)
    have hC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp

/-- Testing a linear operator on two unit nets loses at most twice
their common radius times the operator norm. -/
theorem opNorm_le_of_two_unitNets {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] U) (F : Finset U) (G : Finset V) {d B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hF : ∀ u ∈ F, ‖u‖ = 1)
    (hFn : ∀ u : U, ‖u‖ = 1 → ∃ u₀ ∈ F, dist u u₀ ≤ d)
    (hGn : ∀ v : V, ‖v‖ = 1 → ∃ v₀ ∈ G, dist v v₀ ≤ d)
    (hTest : ∀ u ∈ F, ∀ v ∈ G, ‖⟪u,T v⟫_ℂ‖ ≤ B) :
    ‖T‖ ≤ B+2*d*‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  by_cases hZ : T v = 0
  · rw [hZ,norm_zero]
    positivity
  obtain ⟨u,hu,hEq⟩ := norm_apply_as_unit_inner T v hZ
  obtain ⟨u₀,hu₀,hdu⟩ := hFn u hu
  obtain ⟨v₀,hv₀,hdv⟩ := hGn v hv
  rw [dist_eq_norm] at hdu hdv
  have h₁ : ‖⟪u-u₀,T v⟫_ℂ‖ ≤ d*‖T‖ := by
    have hT := T.le_opNorm v
    rw [hv,mul_one] at hT
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hdu hT (norm_nonneg _) hd)
  have h₂ : ‖⟪u₀,T (v-v₀)⟫_ℂ‖ ≤ d*‖T‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hF _ hu₀,one_mul,mul_comm d]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdv (norm_nonneg _))
  have hDecomp : ⟪u,T v⟫_ℂ =
        ⟪u₀,T v₀⟫_ℂ+⟪u-u₀,T v⟫_ℂ+⟪u₀,T (v-v₀)⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [← hEq,hDecomp]
  have hTri := (norm_add_le (⟪u₀,T v₀⟫_ℂ+⟪u-u₀,T v⟫_ℂ) ⟪u₀,T (v-v₀)⟫_ℂ).trans
    (add_le_add_left (norm_add_le _ _) _)
  linarith only [hTri,hTest _ hu₀ _ hv₀,h₁,h₂]

end
end AggarwalHuang
