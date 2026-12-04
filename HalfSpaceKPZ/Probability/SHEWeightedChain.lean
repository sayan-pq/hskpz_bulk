module

public import HalfSpaceKPZ.Probability.BridgeDensity
public import HalfSpaceKPZ.Heat.TimeSimplexProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Squared Gaussian chains with a power of the terminal gap -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- The final time gap before the terminal endpoint of a chain. -/
@[expose] def terminalChainGap (n : ℕ) (s t : ℝ) (τ : Fin n → ℝ) : ℝ :=
  match n with
  | 0 => t - s
  | n+1 => t - τ (Fin.last n)

theorem terminalChainGap_succ (n : ℕ) (s t : ℝ) (τ : Fin (n+1) → ℝ) :
    terminalChainGap (n+1) s t τ = terminalChainGap n (τ 0) t (τ ∘ Fin.succ) := by
  cases n with
  | zero => rfl
  | succ n => simp only [terminalChainGap, Function.comp_apply, Fin.succ_last]

theorem measurable_terminalChainGap (n : ℕ) (s t : ℝ) :
    Measurable (terminalChainGap n s t) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_const.sub (measurable_pi_apply _)

/-- The full-line heat kernel with a constant diffusion coefficient. -/
@[expose] def scaledFullChainKernel (κ : ℝ≥0) (d x y : ℝ) : ℝ :=
  heatKernel (κ * d.toNNReal) (y - x)

theorem measurable_scaledFullChainKernel (κ : ℝ≥0) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ scaledFullChainKernel κ q.1 q.2.1 q.2.2) :=
  measurable_heatKernel.comp
    ((measurable_const.mul measurable_fst.real_toNNReal).prodMk (measurable_snd.snd.sub measurable_snd.fst))

theorem hasHeatSemigroup_scaledFullChainKernel {κ : ℝ≥0} (hκ : 0 < κ) :
    HasHeatSemigroup (scaledFullChainKernel κ) := by
  intro s t x y hs ht
  have h₁ : κ * s.toNNReal ≠ 0 := (mul_pos hκ (Real.toNNReal_pos.mpr hs)).ne'
  have h₂ : κ * t.toNNReal ≠ 0 := (mul_pos hκ (Real.toNNReal_pos.mpr ht)).ne'
  simp only [scaledFullChainKernel]
  rw [integral_heatKernel_between h₁ h₂, ← mul_add, Real.toNNReal_add hs.le ht.le]

private theorem scaledFullChainKernel_nonneg (κ : ℝ≥0) (d x y : ℝ) :
    0 ≤ scaledFullChainKernel κ d x y := heatKernel_nonneg _ _

private theorem integrable_scaledFull_chainPair {κ : ℝ≥0} (hκ : 0 < κ)
    (s t x y : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun w ↦ scaledFullChainKernel κ s x w * scaledFullChainKernel κ t w y) :=
  integrable_heatKernel_between (mul_pos hκ (Real.toNNReal_pos.mpr hs)).ne'
    (mul_pos hκ (Real.toNNReal_pos.mpr ht)).ne' x y

private theorem scaledFullChainKernel_sq {κ : ℝ≥0} (hκ : 0 < κ) {d : ℝ}
    (hd : 0 < d) (x y : ℝ) :
    scaledFullChainKernel κ d x y ^ 2 =
      heatKernelSquareMass κ * d ^ ((1/2:ℝ)-1) * scaledFullChainKernel (κ/2) d x y := by
  have hκd : κ * d.toNNReal ≠ 0 := (mul_pos hκ (Real.toNNReal_pos.mpr hd)).ne'
  simp only [scaledFullChainKernel]
  rw [heatKernel_sq hκd, show (κ * d.toNNReal) / 2 = κ / 2 * d.toNNReal by ring]
  congr 1
  rw [heatKernelSquareMass, heatKernelSquareMass, NNReal.coe_mul, Real.coe_toNNReal _ hd.le,
    ← mul_assoc, Real.sqrt_mul (by positivity), ← mul_assoc, mul_inv, show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num,
    Real.rpow_neg hd.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow d]

private theorem weighted_sq_bridgePositionDensity {κ : ℝ≥0} (hκ : 0 < κ) (β : ℝ)
    (n : ℕ) (a b : SpaceTime) (hab : a.2 < b.2) (τ : Fin n → ℝ) (x : Fin n → ℝ) :
    gapPower (β - 1/2) (terminalChainGap n a.2 b.2 τ) *
        bridgePositionDensity (scaledFullChainKernel κ) a b τ x ^ 2 =
      heatKernelSquareMass κ ^ (n+1) * timeGapChain β n a.2 b.2 τ *
        bridgePositionDensity (scaledFullChainKernel (κ/2)) a b τ x := by
  induction n generalizing a with
  | zero =>
    simp only [terminalChainGap, bridgePositionDensity, kernelChain, zero_add, pow_one]
    rw [gapPower_eq _ (sub_pos.mpr hab), scaledFullChainKernel_sq hκ (sub_pos.mpr hab),
      timeGapChain_zero _ _ _ hab]
    have hpow : (b.2-a.2) ^ (β-1/2) * (b.2-a.2) ^ ((1/2:ℝ)-1) = (b.2-a.2) ^ (β-1) := by
      rw [← Real.rpow_add (sub_pos.mpr hab), show β - 1/2 + ((1/2:ℝ)-1) = β-1 by ring]
    calc
      _ = heatKernelSquareMass κ * ((b.2-a.2) ^ (β-1/2) * (b.2-a.2) ^ ((1/2:ℝ)-1)) *
          scaledFullChainKernel (κ/2) (b.2-a.2) a.1 b.1 := by ring
      _ = _ := by rw [hpow]
  | succ n ih =>
    by_cases hτ : τ 0 ∈ Ioo a.2 b.2
    · rw [terminalChainGap_succ, timeGapChain_succ _ _ _ _ _ hτ]
      simp only [bridgePositionDensity, kernelChain, ite_eq_left hτ, mul_pow]
      change gapPower (β-1/2) (terminalChainGap n (τ 0) b.2 (τ ∘ Fin.succ)) *
          (scaledFullChainKernel κ (τ 0-a.2) a.1 (x 0) ^ 2 *
            bridgePositionDensity (scaledFullChainKernel κ) (x 0, τ 0) b (τ ∘ Fin.succ) (x ∘ Fin.succ) ^ 2) = _
      rw [mul_left_comm, ih (x 0, τ 0) hτ.2 (τ ∘ Fin.succ) (x ∘ Fin.succ),
        scaledFullChainKernel_sq hκ (sub_pos.mpr hτ.1), pow_succ]
      change _ = _ * _ * (scaledFullChainKernel (κ/2) (τ 0-a.2) a.1 (x 0) *
        bridgePositionDensity (scaledFullChainKernel (κ/2)) (x 0, τ 0) b (τ ∘ Fin.succ) (x ∘ Fin.succ))
      ring
    · simp only [bridgePositionDensity, kernelChain, ite_eq_right hτ, zero_pow (by decide : (2:ℕ) ≠ 0),
        mul_zero]

private theorem integral_weighted_sq_bridgePositionDensity {κ : ℝ≥0} (hκ : 0 < κ) (β : ℝ)
    (n : ℕ) (a b : SpaceTime) (hab : a.2 < b.2) (τ : Fin n → ℝ) :
    Integrable (fun x ↦ gapPower (β - 1/2) (terminalChainGap n a.2 b.2 τ) *
      bridgePositionDensity (scaledFullChainKernel κ) a b τ x ^ 2) ∧
    (∫ x, gapPower (β - 1/2) (terminalChainGap n a.2 b.2 τ) *
      bridgePositionDensity (scaledFullChainKernel κ) a b τ x ^ 2) =
      heatKernelSquareMass κ ^ (n+1) * timeGapChain β n a.2 b.2 τ *
        scaledFullChainKernel (κ/2) (b.2-a.2) a.1 b.1 := by
  have hκ₂ : 0 < κ / 2 := by positivity
  by_cases ht : StrictMono τ ∧ ∀ i, τ i ∈ Ioo a.2 b.2
  · have h := integrable_bridgePositionDensity_of_semigroup
      (hasHeatSemigroup_scaledFullChainKernel hκ₂) (measurable_scaledFullChainKernel _)
      (fun d x y _ ↦ scaledFullChainKernel_nonneg _ d x y)
      (integrable_scaledFull_chainPair hκ₂) a b hab τ ht.1 ht.2
    simp_rw [weighted_sq_bridgePositionDensity hκ β n a b hab τ]
    exact ⟨h.1.const_mul _, (integral_const_mul _ _).trans (congrArg (_ * ·) h.2)⟩
  · have htzero : timeGapChain β n a.2 b.2 τ = 0 := by
      induction n generalizing a with
      | zero => exact False.elim (ht ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩)
      | succ n ih =>
        by_cases hτ : τ 0 ∈ Ioo a.2 b.2
        · rw [timeGapChain_succ _ _ _ _ _ hτ, ih (0, τ 0) hτ.2]
          · exact mul_zero _
          · intro ⟨hmono, hall⟩
            apply ht
            refine ⟨?_, Fin.cases hτ (fun i ↦ ⟨hτ.1.trans (hall i).1, (hall i).2⟩)⟩
            intro i
            refine Fin.cases ?_ (fun i ↦ ?_) i
            · intro j
              exact Fin.cases (fun h ↦ False.elim ((lt_irrefl _) h)) (fun j _ ↦ (hall j).1) j
            · intro j
              exact Fin.cases (fun h ↦ False.elim (Fin.not_lt_zero _ h))
                (fun j h ↦ hmono (Fin.succ_lt_succ_iff.mp h)) j
        · rw [timeGapChain, ite_eq_right hτ]
    have hzero (c : ℝ≥0) (x : Fin n → ℝ) :
        bridgePositionDensity (scaledFullChainKernel c) a b τ x = 0 := by
      by_contra h
      exact ht (kernelChain_nonzero_timeOrder h)
    simp only [hzero, htzero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, integral_zero]
    exact ⟨integrable_zero _ _ _, trivial⟩

/-- A squared Gaussian chain with an extra terminal-gap factor is integrable
when the resulting gap exponent is greater than minus one. The integral is
a scaled Gaussian times the exact Gamma integral over the ordered times. -/
theorem integrable_weighted_sq_scaledFullChain {κ : ℝ≥0} (hκ : 0 < κ) {β : ℝ} (hβ : 0 < β)
    (n : ℕ) (a b : SpaceTime) (hab : a.2 < b.2) :
    let F (z : Fin n → SpaceTime) := gapPower (β-1/2) (terminalChainGap n a.2 b.2 (fun i ↦ (z i).2)) *
      kernelChain (scaledFullChainKernel κ) n a b z ^ 2
    Integrable F ∧ (∫ z, F z) =
      heatKernelSquareMass κ ^ (n+1) * scaledFullChainKernel (κ/2) (b.2-a.2) a.1 b.1 *
        timeGapIntegral β (List.replicate n (1/2)) (b.2-a.2) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm e
  let F (z : Fin n → SpaceTime) := gapPower (β-1/2) (terminalChainGap n a.2 b.2 (fun i ↦ (z i).2)) *
      kernelChain (scaledFullChainKernel κ) n a b z ^ 2
  let G (w : (Fin n → ℝ) × (Fin n → ℝ)) :=
    gapPower (β-1/2) (terminalChainGap n a.2 b.2 w.2) *
      bridgePositionDensity (scaledFullChainKernel κ) a b w.2 w.1 ^ 2
  have hG : F ∘ e.symm = G := rfl
  have hFm : Measurable F :=
    ((measurable_gapPower _).comp ((measurable_terminalChainGap n a.2 b.2).comp
      (Measurable.of_eval fun i ↦ (measurable_pi_apply i).snd))).mul
      (((measurable_kernelChain (measurable_scaledFullChainKernel κ) n).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).pow_const 2)
  have hGm : Measurable G := hG ▸ hFm.comp e.symm.measurable
  have hInner (w : Fin n → ℝ) := integral_weighted_sq_bridgePositionDensity hκ β n a b hab w
  have hPos (w : (Fin n → ℝ) × (Fin n → ℝ)) : 0 ≤ G w :=
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hInt : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff' hGm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun w ↦ (hInner w).1, ?_⟩
    simp_rw [Real.norm_of_nonneg (hPos _), show (fun w : Fin n → ℝ ↦ ∫ x, G (x,w)) =
      fun w ↦ heatKernelSquareMass κ ^ (n+1) * timeGapChain β n a.2 b.2 w *
        scaledFullChainKernel (κ/2) (b.2-a.2) a.1 b.1 from funext fun w ↦ (hInner w).2]
    exact ((integrable_timeGapChain hβ n hab).1.const_mul _).mul_const _
  change Integrable F ∧ _
  refine ⟨(he.integrable_comp_emb e.symm.measurableEmbedding).mp (hG ▸ hInt), ?_⟩
  rw [← he.integral_comp']
  change integral (volume.prod volume) (F ∘ e.symm) = _
  rw [hG, integral_prod_symm G hInt]
  simp_rw [show (fun w : Fin n → ℝ ↦ ∫ x, G (x,w)) =
    fun w ↦ heatKernelSquareMass κ ^ (n+1) * timeGapChain β n a.2 b.2 w *
      scaledFullChainKernel (κ/2) (b.2-a.2) a.1 b.1 from funext fun w ↦ (hInner w).2]
  rw [integral_mul_const, integral_const_mul, (integrable_timeGapChain hβ n hab).2]
  ring

end HalfSpaceKPZ
