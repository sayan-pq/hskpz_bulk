import AggarwalHuang.DyadicShellLogIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Two-dimensional pole shells localized by their actual distance -/

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem twoCoordinatePole_shell_integrable_integral_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {S : Set (ℝ×ℝ)} (hS : MeasurableSet S) (D : ℝ×ℝ → ℝ)
    {A C r : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 < r)
    {F : ℝ×ℝ → 𝔼}
    (hM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict S))
    (hRadius : ∀ p ∈ S, r ≤ D p ∧ D p ≤ 2*r)
    (hCoord : ∀ p ∈ S, |p.1| ≤ C*D p ∧ |p.2| ≤ C*D p)
    (hDom : ∀ p ∈ S, ‖F p‖ ≤ A/(D p)^2) :
    IntegrableOn F S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S, ‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 16*A*C^2 := by
  let L := 2*C*r
  let T := Icc (-L) L ×ˢ Icc (-L) L
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  have hL : 0 ≤ L := by dsimp only [L];positivity
  have hSub : S ⊆ T := by
    intro p hp
    have h := mul_le_mul_of_nonneg_left (hRadius p hp).2 hC
    have h₁ := (hCoord p hp).1.trans h
    have h₂ := (hCoord p hp).2.trans h
    have hEq : C*(2*r)=L := by dsimp only [L];ring
    rw [hEq] at h₁ h₂
    exact ⟨abs_le.mp h₁,abs_le.mp h₂⟩
  have hConst : IntegrableOn (fun _ : ℝ×ℝ => A/r^2) T μ :=
    integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hDom' : ∀ p ∈ S, ‖F p‖ ≤ A/r^2 := by
    intro p hp
    have hD : 0 < D p := hr.trans_le (hRadius p hp).1
    have hSq : r^2 ≤ (D p)^2 := sq_le_sq₀ hr.le hD.le |>.mpr (hRadius p hp).1
    exact (hDom p hp).trans (div_le_div_of_nonneg_left hA (sq_pos_of_pos hr) hSq)
  have hI : IntegrableOn F S μ :=
    (hConst.mono_set hSub).mono' hM ((ae_restrict_mem hS).mono hDom')
  have hCompare := integral_mono_ae hI.norm (hConst.mono_set hSub)
    ((ae_restrict_mem hS).mono hDom')
  have hSetCompare := setIntegral_mono_set hConst
    (ae_of_all _ (fun _ => div_nonneg hA (sq_nonneg r))) (show S ≤ᵐ[μ] T from ae_of_all μ fun p hp => hSub hp)
  have hExact : (∫ _ : ℝ×ℝ in T, A/r^2 ∂μ)=16*A*C^2 := by
    rw [integral_const]
    simp only [μ,T,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      measureReal_prod_prod,Real.volume_real_Icc_of_le (neg_le_self hL),smul_eq_mul]
    dsimp only [L]
    field_simp
    ring
  exact ⟨hI,hCompare.trans (hSetCompare.trans_eq hExact)⟩

theorem twoCoordinatePole_integrable_integral_norm_le_log
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {S : Set (ℝ×ℝ)} (hS : MeasurableSet S) (D : ℝ×ℝ → ℝ) (hD : Measurable D)
    {A C δ R : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 < δ) (hδR : δ ≤ R)
    {F : ℝ×ℝ → 𝔼}
    (hM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict S))
    (hRadius : ∀ p ∈ S, δ ≤ D p ∧ D p ≤ R)
    (hCoord : ∀ p ∈ S, |p.1| ≤ C*D p ∧ |p.2| ≤ C*D p)
    (hDom : ∀ p ∈ S, ‖F p‖ ≤ A/(D p)^2) :
    IntegrableOn F S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S, ‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        (16*A*C^2)*(2+Real.log (R/δ)/Real.log 2) := by
  let μ := ((volume : Measure ℝ).prod volume).restrict S
  have hShell (i : ℕ) :
      IntegrableOn (fun p => ‖F p‖) (dyadicShell D δ i) μ ∧
        (∫ p in dyadicShell D δ i, ‖F p‖ ∂μ) ≤ 16*A*C^2 := by
    let T := S ∩ dyadicShell D δ i
    have hT : MeasurableSet T := hS.inter (measurableSet_dyadicShell hD δ i)
    have hEq : μ.restrict (dyadicShell D δ i)=((volume : Measure ℝ).prod volume).restrict T := by
      dsimp only [μ,T]
      rw [Measure.restrict_restrict (measurableSet_dyadicShell hD δ i),inter_comm]
    have hMT : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) :=
      hM.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    obtain ⟨hI,hB⟩ := twoCoordinatePole_shell_integrable_integral_norm_le hT D hA hC
      (by positivity : 0 < δ*(2:ℝ)^i) hMT
      (fun p hp => ⟨hp.2.1,by
        have h := hp.2.2.le
        change D p ≤ 2*(δ*2^i)
        calc
          D p ≤ δ*2^(i+1) := h
          _ = _ := by rw [pow_succ];ring⟩)
      (fun p hp => hCoord p hp.1) (fun p hp => hDom p hp.1)
    change Integrable _ (μ.restrict _) ∧ _
    rw [hEq]
    exact ⟨hI.norm,hB⟩
  obtain ⟨hI,hB⟩ := integrable_and_integral_le_log_of_dyadic_shell_bounds μ D hD
    hδ hδR (by positivity : 0 ≤ 16*A*C^2)
    ((ae_restrict_mem hS).mono hRadius) (fun i _ => (hShell i).1) (fun i _ => (hShell i).2)
  exact ⟨(integrable_norm_iff hM).mp hI,hB⟩

end
end AggarwalHuang
