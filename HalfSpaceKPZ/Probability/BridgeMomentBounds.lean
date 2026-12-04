module

public import HalfSpaceKPZ.Probability.BridgeDensity
public import HalfSpaceKPZ.Probability.HeatKernelMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bridge increment moments away from the terminal time -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

private theorem integrable_and_integral_heatKernel_mul_increment {v : ℝ≥0} (hv : v ≠ 0)
    (m : ℕ) (x : ℝ) :
    Integrable (fun y ↦ heatKernel v (y-x) * (y-x)^(2*m)) ∧
    (∫ y, heatKernel v (y-x) * (y-x)^(2*m)) = (v:ℝ)^m * standardGaussianEvenMoment m := by
  let e := MeasurableEquiv.addRight (-x)
  have he := measurePreserving_add_right (volume : Measure ℝ) (-x)
  have h := integrable_heatKernel_mul_evenPow m hv
  refine ⟨?_,?_⟩
  · rw [show (fun y ↦ heatKernel v (y-x) * (y-x)^(2*m)) =
        (fun y ↦ heatKernel v y * y^(2*m)) ∘ (· + -x) by rfl]
    exact (he.integrable_comp_emb e.measurableEmbedding).2 h.1
  · have heq := he.integral_comp e.measurableEmbedding (fun z ↦ heatKernel v z * z^(2*m))
    simpa only [← sub_eq_add_neg] using heq.trans h.2

private theorem kernelChain_two_pos {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}
    {u v : ℝ} (hau : a.2 < u) (huv : u < v) (hvb : v < b.2) (z : Fin 2 → ℝ) :
    bridgePositionDensity p a b (![u,v] : Fin 2 → ℝ) z =
      p (u-a.2) a.1 (z 0) * p (v-u) (z 0) (z 1) * p (b.2-v) (z 1) b.1 := by
  let w (i : Fin 2) := (z i, (![u,v] : Fin 2 → ℝ) i)
  change kernelChain p 2 a b w = _
  have hu : (w 0).2 ∈ Ioo a.2 b.2 := by simpa [w] using
    (show u ∈ Ioo a.2 b.2 from ⟨hau,huv.trans hvb⟩)
  have hv : ((w ∘ Fin.succ) 0).2 ∈ Ioo (w 0).2 b.2 := by simpa [w] using
    (show v ∈ Ioo u b.2 from ⟨huv,hvb⟩)
  rw [kernelChain, ite_eq_left hu, kernelChain, ite_eq_left hv, kernelChain]
  simp only [w, Function.comp_apply, Matrix.cons_val_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, mul_assoc]

/-- Bridge increments have Gaussian moment scaling on every compact
subinterval away from the terminal time. The constant uses only the
Gaussian comparison and the fixed endpoint normalization. -/
theorem integrable_evenPow_bridgeIncrement_le {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}
    (h : GaussianKernelBound p (b.2-a.2)) {u v ε : ℝ}
    (hau : a.2 < u) (huv : u < v) (hε : 0 < ε) (hεv : ε ≤ b.2-v)
    (hpos : 0 < p (b.2-a.2) a.1 b.1) (m : ℕ) :
    let ν := bridgeSkeletonLaw (p := p) a b (![u,v] : Fin 2 → ℝ)
    Integrable (fun z ↦ (z 1-z 0)^(2*m)) ν ∧
      (∫ z, (z 1-z 0)^(2*m) ∂ν) ≤
        (h.constant^3 * (√(2*Real.pi*ε))⁻¹ / p (b.2-a.2) a.1 b.1) *
          standardGaussianEvenMoment m * (v-u)^m := by
  let τ : Fin 2 → ℝ := ![u,v]
  let P := bridgePositionDensity p a b τ
  let c := p (b.2-a.2) a.1 b.1
  let C := h.constant^3 * (√(2*Real.pi*ε))⁻¹ / c
  let A (z : Fin 2 → ℝ) := (P z / c) * (z 1-z 0)^(2*m)
  let F (z : Fin 2 → ℝ) := C * (heatKernel (u-a.2).toNNReal (z 0-a.1) *
    (heatKernel (v-u).toNNReal (z 1-z 0) * (z 1-z 0)^(2*m)))
  have hvb : v < b.2 := sub_pos.mp (hε.trans_le hεv)
  have hp (z : Fin 2 → ℝ) : 0 ≤ P z := kernelChain_nonneg h.nonneg (hau.trans (huv.trans hvb)) _
  have hPm : Measurable P := (measurable_kernelChain h.measurable 2).comp
    (measurable_const.prodMk (measurable_const.prodMk (Measurable.of_eval fun j ↦
      (measurable_pi_apply j).prodMk measurable_const)))
  have hAm : Measurable A := (hPm.div_const c).mul (((measurable_pi_apply 1).sub (measurable_pi_apply 0)).pow_const _)
  have hA₀ (z : Fin 2 → ℝ) : 0 ≤ A z := mul_nonneg (div_nonneg (hp z) hpos.le)
    (by rw [pow_mul]; positivity)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (pow_nonneg h.constant_nonneg _) (by positivity)) hpos.le
  have hDom (z : Fin 2 → ℝ) : A z ≤ F z := by
    have h₁ := h.le_mul_full (u-a.2) a.1 (z 0) (sub_pos.mpr hau) (sub_le_sub_right (huv.trans hvb).le _)
    have h₂ := h.le_mul_full (v-u) (z 0) (z 1) (sub_pos.mpr huv) (by linarith only [hau,hvb])
    have h₃ := h.le_mul_full (b.2-v) (z 1) b.1 (sub_pos.mpr hvb) (sub_le_sub_left (hau.trans huv).le _)
    have h₃' := h₃.trans (mul_le_mul_of_nonneg_left (heatKernel_le_inv_sqrt_of_time_ge hε
      (by rwa [Real.coe_toNNReal _ (sub_nonneg.mpr hvb.le)]) (b.1-z 1)) h.constant_nonneg)
    have h₀ := mul_le_mul (mul_le_mul h₁ h₂ (h.nonneg _ _ _ (sub_pos.mpr huv))
        (mul_nonneg h.constant_nonneg (heatKernel_nonneg _ _)))
      h₃' (h.nonneg _ _ _ (sub_pos.mpr hvb)) (mul_nonneg
        (mul_nonneg h.constant_nonneg (heatKernel_nonneg _ _)) (mul_nonneg h.constant_nonneg (heatKernel_nonneg _ _)))
    rw [← kernelChain_two_pos hau huv hvb] at h₀
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₀ hpos.le)
      (by rw [pow_mul]; positivity)).trans_eq (by dsimp only [F,C,fullChainKernel]; ring)
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have he := (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm e
  let G (z : ℝ × ℝ) := C * (heatKernel (u-a.2).toNNReal (z.1-a.1) *
    (heatKernel (v-u).toNNReal (z.2-z.1) * (z.2-z.1)^(2*m)))
  have hFG : F ∘ e.symm = G := rfl
  have hGm : Measurable G := by
    unfold G heatKernel
    fun_prop
  have hGa (x : ℝ) := integrable_and_integral_heatKernel_mul_increment
    (Real.toNNReal_pos.mpr (sub_pos.mpr huv)).ne' m x
  have hG₁ (x : ℝ) : (∫ y, G (x,y)) =
      C * heatKernel (u-a.2).toNNReal (x-a.1) * ((v-u)^m * standardGaussianEvenMoment m) := by
    change (∫ y, C * (heatKernel (u-a.2).toNNReal (x-a.1) *
      (heatKernel (v-u).toNNReal (y-x) * (y-x)^(2*m)))) = _
    rw [integral_const_mul, integral_const_mul, (hGa x).2,
      Real.coe_toNNReal _ (sub_nonneg.mpr huv.le), mul_assoc]
  have hG₀ (z : ℝ × ℝ) : 0 ≤ G z := by
    have hPow : 0 ≤ (z.2-z.1)^(2*m) := by rw [pow_mul]; positivity
    exact mul_nonneg hC (mul_nonneg (heatKernel_nonneg _ _) (mul_nonneg (heatKernel_nonneg _ _) hPow))
  have hi₁ : Integrable (fun x ↦ heatKernel (u-a.2).toNNReal (x-a.1)) :=
    ((measurePreserving_add_right (volume : Measure ℝ) (-a.1)).integrable_comp_emb
      (MeasurableEquiv.addRight (-a.1)).measurableEmbedding).2 (integrable_heatKernel _)
  have hi₂ : (∫ x, heatKernel (u-a.2).toNNReal (x-a.1)) = 1 := by
    have hp := (measurePreserving_add_right (volume : Measure ℝ) (-a.1)).integral_comp
      (MeasurableEquiv.addRight (-a.1)).measurableEmbedding (heatKernel (u-a.2).toNNReal)
    exact hp.trans (integral_heatKernel (Real.toNNReal_pos.mpr (sub_pos.mpr hau)).ne')
  have hGi : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun x ↦ ((hGa x).1.const_mul (heatKernel (u-a.2).toNNReal (x-a.1))).const_mul C,?_⟩
    simp_rw [Real.norm_of_nonneg (hG₀ _),hG₁]
    exact (hi₁.const_mul C).mul_const _
  have hFi : Integrable F := (he.integrable_comp_emb e.symm.measurableEmbedding).mp (hFG ▸ hGi)
  have hFi' : (∫ z, F z) = C * standardGaussianEvenMoment m * (v-u)^m := by
    rw [← he.integral_comp', show (fun q ↦ F (e.symm q)) = G from hFG]
    change (∫ z, G z ∂volume.prod volume) = _
    rw [integral_prod G hGi]
    simp_rw [hG₁]
    rw [integral_mul_const,integral_const_mul,hi₂,mul_one]
    ring
  have hAi : Integrable A := hFi.mono' hAm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by simpa only [Real.norm_of_nonneg (hA₀ z)] using hDom z)
  let D (z : Fin 2 → ℝ) := ENNReal.ofReal (P z/c)
  have hDm : Measurable D := (hPm.div_const c).ennreal_ofReal
  have hDlt : ∀ᵐ z ∂volume, D z < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hDreal (z : Fin 2 → ℝ) : (D z).toReal = P z / c :=
    ENNReal.toReal_ofReal (div_nonneg (hp z) hpos.le)
  change Integrable (fun z : Fin 2 → ℝ ↦ (z 1-z 0)^(2*m)) (volume.withDensity D) ∧ _
  refine ⟨(integrable_withDensity_iff_integrable_smul' hDm hDlt).mpr ?_,?_⟩
  · simpa only [hDreal,smul_eq_mul,A] using hAi
  · change (∫ z : Fin 2 → ℝ, (z 1-z 0)^(2*m) ∂volume.withDensity D) ≤ _
    rw [integral_withDensity_eq_integral_toReal_smul hDm hDlt]
    have hLe := integral_mono hAi hFi hDom
    simpa only [hDreal,smul_eq_mul,A,hFi'] using hLe

end HalfSpaceKPZ
