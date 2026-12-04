module

public import HalfSpaceKPZ.Probability.SHEChaos
import Mathlib.Tactic.Positivity

/-! # Square integrability of the random-field SHE convolution integrand -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

theorem sheKernelEnvelope_mono_time (C : ℝ) {d T : ℝ} (hd : 0 < d) (hdT : d ≤ T) :
    sheKernelEnvelope C d ≤ sheKernelEnvelope C T := by
  have hT : 0 < T := hd.trans_le hdT
  unfold sheKernelEnvelope
  apply add_le_add_right
  refine ((summable_nat_add_iff 1).mpr (summable_chaosEnvelope C hd)).tsum_le_tsum ?_
    ((summable_nat_add_iff 1).mpr (summable_chaosEnvelope C hT))
  intro n
  rw [chaosEnvelope_eq_mul_rpow C hd, chaosEnvelope_eq_mul_rpow C hT]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdT (by positivity))
    (chaosEnvelope_nonneg _ _ _)

/-- Restrict a Gaussian comparison to a smaller horizon without changing
its constant. -/
@[expose] def GaussianKernelBound.of_le {p : ℝ → ℝ → ℝ → ℝ} {d T : ℝ} (h : GaussianKernelBound p T)
    (hdT : d ≤ T) : GaussianKernelBound p d where
  measurable := h.measurable
  nonneg := h.nonneg
  constant := h.constant
  constant_nonneg := h.constant_nonneg
  le_mul_full s x y hs hsd := h.le_mul_full s x y hs (hsd.trans hdT)

/-- The pointwise random-field integrand of the mild equation formed from a
jointly measurable kernel version. -/
@[expose] def sheMildIntegrand (p : ℝ → ℝ → ℝ → ℝ)
    (Z : DirectedEndpoints × (NoiseTests → ℝ) → ℝ) (a b : SpaceTime)
    (q : SpaceTime × (NoiseTests → ℝ)) : ℝ :=
  if ht : a.2 < q.1.2 then
    if q.1.2 < b.2 then p (b.2-q.1.2) q.1.1 b.1 * Z (⟨(a,q.1),ht⟩,q.2) else 0
  else 0

theorem measurable_sheMildIntegrand {p : ℝ → ℝ → ℝ → ℝ}
    (hp : Measurable (fun z : ℝ × ℝ × ℝ ↦ p z.1 z.2.1 z.2.2))
    {Z : DirectedEndpoints × (NoiseTests → ℝ) → ℝ} (hZ : Measurable Z) (a b : SpaceTime) :
    Measurable (sheMildIntegrand p Z a b) := by
  let S := {q : SpaceTime × (NoiseTests → ℝ) | a.2 < q.1.2}
  have hs : MeasurableSet S :=
    measurableSet_lt measurable_const measurable_fst.snd
  let G (q : S) := if q.val.1.2 < b.2 then p (b.2-q.val.1.2) q.val.1.1 b.1 *
      Z (⟨(a,q.val.1),q.property⟩,q.val.2) else 0
  have hG : Measurable G := by
    apply Measurable.ite (measurableSet_lt measurable_subtypeVal.fst.snd measurable_const) _ measurable_const
    refine (hp.comp ((measurable_const.sub measurable_subtypeVal.fst.snd).prodMk
      (measurable_subtypeVal.fst.fst.prodMk measurable_const))).mul ?_
    exact hZ.comp (((measurable_const.prodMk measurable_subtypeVal.fst).subtype_mk).prodMk
      measurable_subtypeVal.snd)
  exact Measurable.dite hG measurable_const hs

/-- The mild integrand of each delta-to-delta kernel is square integrable
in space, time and noise, with its ordered-chaos coefficients defined
separately in the Itô construction. -/
theorem integrable_sq_sheMildIntegrand {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) {a b : SpaceTime} (hab : a.2 < b.2)
    {Z : DirectedEndpoints × (NoiseTests → ℝ) → ℝ} (hm : Measurable Z)
    (hZ : ∀ e : DirectedEndpoints, (fun ω ↦ Z (e,ω)) =ᵐ[whiteNoiseLaw]
      ⇑(sheChaosKernel (H (e.val.2.2-e.val.1.2)) e.property)) :
    Integrable (fun w ↦ sheMildIntegrand p Z a b w ^ 2) (volume.prod whiteNoiseLaw) := by
  classical
  let h := H (b.2-a.2)
  let C := h.constant * sheKernelEnvelope h.constant (b.2-a.2)
  let F (z : SpaceTime) := kernelChain fullChainKernel 1 a b (fun _ ↦ z)
  have hF : Integrable (fun w ↦ F w ^ 2) := by
    have h := (integrable_sq_kernelChain_full 1 a b hab).1
    exact (measurePreserving_finOne_const.integrable_comp_emb
      (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ SpaceTime)).symm.measurableEmbedding).2 h
  have hM := (measurable_sheMildIntegrand h.measurable hm a b).pow_const 2
  let W := Ioo a.2 b.2
  have hInner (w : SpaceTime) (hw : w.2 ∈ W) :
      (fun ω ↦ sheMildIntegrand p Z a b (w,ω)) =ᵐ[whiteNoiseLaw]
        ⇑(p (b.2-w.2) w.1 b.1 • sheChaosKernel (H (w.2-a.2)) hw.1) := by
    filter_upwards [hZ ⟨(a,w),hw.1⟩, Lp.coeFn_smul (p (b.2-w.2) w.1 b.1)
      (sheChaosKernel (H (w.2-a.2)) hw.1)] with ω hω hS
    rw [hS, Pi.smul_apply, smul_eq_mul]
    simpa only [sheMildIntegrand, dite_eq_left hw.1, ite_eq_left hw.2] using
      congrArg (p (b.2-w.2) w.1 b.1 * ·) hω
  have hInt (w : SpaceTime) : Integrable (fun ω ↦ sheMildIntegrand p Z a b (w,ω) ^ 2) whiteNoiseLaw := by
    by_cases hw : w.2 ∈ W
    · exact ((Lp.memLp _).integrable_sq).congr ((hInner w hw).mono fun _ heq ↦ congrArg (·^2) heq.symm)
    · by_cases hw₁ : a.2 < w.2
      · have hw₂ : ¬ w.2 < b.2 := fun hh ↦ hw ⟨hw₁,hh⟩
        simp only [sheMildIntegrand, dite_eq_left hw₁, ite_eq_right hw₂, zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact integrable_zero _ _ _
      · simp only [sheMildIntegrand, dite_eq_right hw₁, zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact integrable_zero _ _ _
  refine (integrable_prod_iff hM.aestronglyMeasurable).2 ⟨ae_of_all _ hInt,?_⟩
  refine (hF.const_mul (C^2)).mono'
    hM.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  simp_rw [Real.norm_of_nonneg (sq_nonneg (sheMildIntegrand p Z a b (w,_)))]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  by_cases hw : w.2 ∈ W
  · rw [integral_congr_ae ((hInner w hw).mono fun _ h ↦ congrArg (·^2) h), ← norm_sq_L2_eq_integral_sq]
    let hW := h.of_le (show w.2-a.2 ≤ b.2-a.2 from sub_le_sub_right hw.2.le _)
    rw [sheChaosKernel_congr_bound (h' := hW) hw.1, norm_smul, Real.norm_of_nonneg
      (h.nonneg _ _ _ (sub_pos.mpr hw.2))]
    have h₁ := h.le_mul_full (b.2-w.2) w.1 b.1 (sub_pos.mpr hw.2) (sub_le_sub_left hw.1.le _)
    have h₂ := (norm_sheChaosKernel_le hW hw.1).trans (mul_le_mul_of_nonneg_right
      (sheKernelEnvelope_mono_time h.constant (sub_pos.mpr hw.1) (sub_le_sub_right hw.2.le _))
      (heatKernel_nonneg _ _))
    have hh := mul_le_mul h₁ h₂ (norm_nonneg _)
      (mul_nonneg h.constant_nonneg (heatKernel_nonneg _ _))
    have hE : p (b.2-w.2) w.1 b.1 * ‖sheChaosKernel hW hw.1‖ ≤ C * F w := by
      refine hh.trans_eq ?_
      rw [show F w = fullChainKernel (w.2-a.2) a.1 w.1 * fullChainKernel (b.2-w.2) w.1 b.1 by
        simp only [F,kernelChain,ite_eq_left (show w.2 ∈ Ioo a.2 b.2 from hw)]]
      simp only [fullChainKernel,C]
      ring
    exact (pow_le_pow_left₀ (mul_nonneg (h.nonneg _ _ _ (sub_pos.mpr hw.2)) (norm_nonneg _)) hE 2).trans_eq
      (mul_pow _ _ _)
  · by_cases hw₁ : a.2 < w.2
    · have hw₂ : ¬ w.2 < b.2 := fun hh ↦ hw ⟨hw₁,hh⟩
      simp only [sheMildIntegrand,dite_eq_left hw₁,ite_eq_right hw₂,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
      positivity
    · simp only [sheMildIntegrand,dite_eq_right hw₁,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
      positivity

end HalfSpaceKPZ
