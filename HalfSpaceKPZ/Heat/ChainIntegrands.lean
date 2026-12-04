module

public import HalfSpaceKPZ.Heat.SpaceTimeConvolution
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Deterministic heat-kernel chains on finite space-time products -/

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- The deterministic chain between space-time endpoints `a` and `b`, with one
heat-kernel factor between every two successive points. It vanishes outside the
strict time ordering. -/
@[expose] noncomputable def kernelChain (p : ℝ → ℝ → ℝ → ℝ) :
    (n : ℕ) → (ℝ × ℝ) → (ℝ × ℝ) → (Fin n → ℝ × ℝ) → ℝ
  | 0, a, b, _ => p (b.2 - a.2) a.1 b.1
  | n + 1, a, b, z =>
    if (z 0).2 ∈ Ioo a.2 b.2 then
      p ((z 0).2 - a.2) a.1 (z 0).1 * kernelChain p n (z 0) b (z ∘ Fin.succ)
    else 0

theorem measurable_kernelChain {p : ℝ → ℝ → ℝ → ℝ}
    (hp : Measurable (fun u : ℝ × ℝ × ℝ ↦ p u.1 u.2.1 u.2.2)) (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (Fin n → ℝ × ℝ) ↦
      kernelChain p n q.1 q.2.1 q.2.2) := by
  induction n with
  | zero =>
    simp only [kernelChain]
    exact hp.comp ((measurable_snd.fst.snd.sub measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk measurable_snd.fst.fst))
  | succ n ih =>
    simp only [kernelChain]
    have hm : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) ↦ q.2.2 0) :=
      (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
    have htail : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) ↦
        q.2.2 ∘ Fin.succ) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i.succ).comp
        (measurable_snd.comp measurable_snd)
    refine Measurable.ite ((measurableSet_lt measurable_fst.snd hm.snd).inter
      (measurableSet_lt hm.snd measurable_snd.fst.snd)) ?_ measurable_const
    exact (hp.comp ((hm.snd.sub measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk hm.fst))).mul
      (ih.comp (hm.prodMk (measurable_snd.fst.prodMk htail)))

/-- A nonzero chain uses strictly ordered insertion times between the two endpoint times. -/
theorem kernelChain_nonzero_timeOrder {p : ℝ → ℝ → ℝ → ℝ} {n : ℕ}
    {a b : ℝ × ℝ} {z : Fin n → ℝ × ℝ} (h : kernelChain p n a b z ≠ 0) :
    StrictMono (fun i ↦ (z i).2) ∧ ∀ i, (z i).2 ∈ Ioo a.2 b.2 := by
  induction n generalizing a b with
  | zero =>
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    by_cases hz : (z 0).2 ∈ Ioo a.2 b.2
    · rw [kernelChain, ite_eq_left hz, mul_ne_zero_iff] at h
      obtain ⟨hmono, htime⟩ := ih h.2
      refine ⟨?_, Fin.cases hz (fun i ↦ ⟨hz.1.trans (htime i).1, (htime i).2⟩)⟩
      intro i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · intro j
        exact Fin.cases (fun h ↦ False.elim ((lt_irrefl _) h)) (fun j _ ↦ (htime j).1) j
      · intro j
        exact Fin.cases (fun h ↦ False.elim (Fin.not_lt_zero _ h))
          (fun j h ↦ hmono (Fin.succ_lt_succ_iff.mp h)) j
    · exact False.elim (h (by rw [kernelChain, ite_eq_right hz]))

/-- Expose the final integration point of a time-ordered chain. -/
theorem kernelChain_snoc (p : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (a b w : ℝ × ℝ)
    (z : Fin n → ℝ × ℝ) :
    kernelChain p (n + 1) a b (Fin.snoc z w) =
      if w.2 ∈ Ioo a.2 b.2 then kernelChain p n a w z * p (b.2 - w.2) w.1 b.1 else 0 := by
  induction n generalizing a b with
  | zero =>
    simp only [kernelChain, Fin.snoc_zero]
    rfl
  | succ n ih =>
    by_cases hw : w.2 ∈ Ioo a.2 b.2
    · rw [ite_eq_left hw]
      by_cases hz : (z 0).2 ∈ Ioo a.2 w.2
      · have hzb : (z 0).2 ∈ Ioo a.2 b.2 := ⟨hz.1, hz.2.trans hw.2⟩
        have htail : Fin.snoc z w ∘ Fin.succ = Fin.snoc (z ∘ Fin.succ) w := by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Function.comp_def, Fin.succ_last, Fin.snoc_last]
          · simp only [Function.comp_def, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        rw [kernelChain, Fin.snoc_apply_zero, ite_eq_left hzb, htail,
          ih (z 0) b (z ∘ Fin.succ), ite_eq_left (show w.2 ∈ Ioo (z 0).2 b.2 from ⟨hz.2, hw.2⟩),
          kernelChain, ite_eq_left hz, mul_assoc]
      · have hzero : kernelChain p (n + 1) a w z = 0 := by
          rw [kernelChain, ite_eq_right hz]
        rw [hzero, zero_mul]
        by_contra! hne
        obtain ⟨hmono, htime⟩ := kernelChain_nonzero_timeOrder hne
        have h₁ := htime ((0 : Fin (n + 1)).castSucc)
        have h₂ := hmono (Fin.castSucc_lt_last (0 : Fin (n + 1)))
        simp only [Fin.snoc_castSucc] at h₁
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at h₂
        exact hz ⟨h₁.1, h₂⟩
    · rw [ite_eq_right hw]
      by_contra! hne
      exact hw (by simpa only [Fin.snoc_last] using (kernelChain_nonzero_timeOrder hne).2 (Fin.last (n + 1)))

/-- The full-space heat kernel as a function of a time gap and two positions. -/
@[expose] noncomputable def fullChainKernel (d x y : ℝ) : ℝ :=
  heatKernel d.toNNReal (y - x)

theorem measurable_fullChainKernel :
    Measurable (fun u : ℝ × ℝ × ℝ ↦ fullChainKernel u.1 u.2.1 u.2.2) := by
  simp only [fullChainKernel, heatKernel_apply, Real.coe_toNNReal']
  fun_prop

theorem kernelChain_nonneg {p : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ d x y, 0 < d → 0 ≤ p d x y) {n : ℕ} {a b : ℝ × ℝ}
    (hab : a.2 < b.2) (z : Fin n → ℝ × ℝ) :
    0 ≤ kernelChain p n a b z := by
  induction n generalizing a b with
  | zero => exact hp _ _ _ (sub_pos.mpr hab)
  | succ n ih =>
    rw [kernelChain]
    split
    next h => exact mul_nonneg (hp _ _ _ (sub_pos.mpr h.1)) (ih h.2 _)
    next => exact le_rfl

/-- A pointwise heat-kernel bound on a fixed time horizon multiplies along the chain. -/
theorem kernelChain_le_pow_mul_full {p : ℝ → ℝ → ℝ → ℝ} {C T : ℝ} (hC : 0 ≤ C)
    (hp : ∀ d x y, 0 < d → 0 ≤ p d x y)
    (hpC : ∀ d x y, 0 < d → d ≤ T → p d x y ≤ C * fullChainKernel d x y)
    {n : ℕ} {a b : ℝ × ℝ} (hab : a.2 < b.2) (hT : b.2 - a.2 ≤ T)
    (z : Fin n → ℝ × ℝ) :
    kernelChain p n a b z ≤ C ^ (n + 1) * kernelChain fullChainKernel n a b z := by
  induction n generalizing a b with
  | zero =>
    simp only [kernelChain, zero_add, pow_one]
    exact hpC _ _ _ (sub_pos.mpr hab) hT
  | succ n ih =>
    simp only [kernelChain]
    split
    next h =>
      calc
        _ ≤ (C * fullChainKernel ((z 0).2 - a.2) a.1 (z 0).1) *
            (C ^ (n + 1) * kernelChain fullChainKernel n (z 0) b (z ∘ Fin.succ)) :=
          mul_le_mul (hpC _ _ _ (sub_pos.mpr h.1) (by linarith [h.2]))
            (ih h.2 (by linarith [h.1]) _) (kernelChain_nonneg hp h.2 _)
            (mul_nonneg hC (heatKernel_nonneg _ _))
        _ = _ := by rw [pow_succ C (n + 1)]; ring
    next => simp

private theorem kernelChain_cons_square (n : ℕ) (a b : ℝ × ℝ)
    (w : (ℝ × ℝ) × (Fin n → ℝ × ℝ)) :
    kernelChain fullChainKernel (n + 1) a b (Fin.cons w.1 w.2) ^ 2 =
      if w.1.2 ∈ Ioo a.2 b.2 then
        heatKernel (w.1.2 - a.2).toNNReal (w.1.1 - a.1) ^ 2 *
          kernelChain fullChainKernel n w.1 b w.2 ^ 2
      else 0 := by
  rw [kernelChain]
  have hcons : Fin.cons w.1 w.2 ∘ Fin.succ = w.2 := funext fun i ↦ Fin.cons_succ _ _ _
  simp only [Fin.cons_zero, hcons, fullChainKernel]
  split <;> simp [mul_pow]

private theorem integral_fullSHEChainSquareStep (n : ℕ) {s t : ℝ} (hst : s < t) (x y : ℝ) :
    (∫ z : ℝ × ℝ, if z.2 ∈ Ioo s t then
      heatKernel (z.2 - s).toNNReal (z.1 - x) ^ 2 *
        fullSHEChainSquareIntegral n (t - z.2) (y - z.1) else 0) =
      fullSHEChainSquareIntegral (n + 1) (t - s) (y - x) := by
  change (∫ z : ℝ × ℝ, (if z.2 ∈ Ioo s t then
      heatKernel (z.2 - s).toNNReal (z.1 - x) ^ 2 *
        fullSHEChainSquareIntegral n (t - z.2) (y - z.1) else 0)
      ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod_symm _ (integrable_fullSHEChainSquareStep n hst x y)]
  let F (u : ℝ) := ∫ w,
    heatKernel u.toNNReal w ^ 2 * fullSHEChainSquareIntegral n (t - s - u) (y - x - w)
  have hchange (u : ℝ) : (∫ w, heatKernel (u - s).toNNReal (w - x) ^ 2 *
      fullSHEChainSquareIntegral n (t - u) (y - w)) = F (u - s) := by
    have hh := (measurePreserving_add_right (volume : Measure ℝ) (-x)).integral_comp
      (MeasurableEquiv.addRight (-x)).measurableEmbedding
      (fun w ↦ heatKernel (u - s).toNNReal w ^ 2 *
        fullSHEChainSquareIntegral n (t - s - (u - s)) (y - x - w))
    simpa only [F, ← sub_eq_add_neg, sub_sub_sub_cancel_right,
      show t - s - (u - s) = t - u by ring] using hh
  have hinner (u : ℝ) : (∫ w : ℝ, if u ∈ Ioo s t then heatKernel (u - s).toNNReal (w - x) ^ 2 *
      fullSHEChainSquareIntegral n (t - u) (y - w) else 0) =
      (Ioo s t).indicator (fun u ↦ F (u - s)) u := by
    by_cases hu : u ∈ Ioo s t
    · simp only [ite_eq_left hu, indicator_of_mem hu, hchange]
    · simp only [ite_eq_right hu, indicator_of_notMem hu, integral_zero]
  simp_rw [hinner]
  change (∫ u, (Ioo s t).indicator (fun u ↦ F (u - s)) u) = _
  rw [integral_indicator measurableSet_Ioo, fullSHEChainSquareIntegral, restrict_Ioo_eq_restrict_Ioc,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hst.le,
    intervalIntegral.integral_comp_sub_right, sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hst.le)]

/-- The full-space chain is square integrable over the product of the space-time
measures, with the same exact integral as the iterated Gaussian and Gamma calculation. -/
theorem integrable_sq_kernelChain_full (n : ℕ) (a b : ℝ × ℝ) (hab : a.2 < b.2) :
    Integrable (fun z ↦ kernelChain fullChainKernel n a b z ^ 2) volume ∧
      (∫ z, kernelChain fullChainKernel n a b z ^ 2) =
        fullSHEChainSquareIntegral n (b.2 - a.2) (b.1 - a.1) := by
  induction n generalizing a b with
  | zero =>
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ × ℝ)) :=
      ⟨Measure.pi_empty_univ (fun _ : Fin 0 ↦ volume)⟩
    simp only [kernelChain, fullChainKernel, fullSHEChainSquareIntegral]
    refine ⟨integrable_const _, ?_⟩
    simp [integral_const, measureReal_def]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0).symm e
    let G (w : (ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
      if w.1.2 ∈ Ioo a.2 b.2 then heatKernel (w.1.2 - a.2).toNNReal (w.1.1 - a.1) ^ 2 *
        kernelChain fullChainKernel n w.1 b w.2 ^ 2 else 0
    have hG : (fun z ↦ kernelChain fullChainKernel (n + 1) a b z ^ 2) ∘ e.symm = G := by
      funext w
      change kernelChain fullChainKernel (n + 1) a b (e.symm w) ^ 2 = G w
      rw [show e.symm w = Fin.cons w.1 w.2 by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]]
      exact kernelChain_cons_square n a b w
    have hm : Measurable G := by
      rw [← hG]
      exact (((measurable_kernelChain measurable_fullChainKernel (n + 1)).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).pow_const 2).comp e.symm.measurable
    have hinner (z : ℝ × ℝ) : (∫ w, G (z, w)) = if z.2 ∈ Ioo a.2 b.2 then
        heatKernel (z.2 - a.2).toNNReal (z.1 - a.1) ^ 2 *
          fullSHEChainSquareIntegral n (b.2 - z.2) (b.1 - z.1) else 0 := by
      by_cases hz : z.2 ∈ Ioo a.2 b.2
      · simp only [G, ite_eq_left hz, integral_const_mul, (ih z b hz.2).2]
      · simp only [G, ite_eq_right hz, integral_zero]
    have hnonneg (w : (ℝ × ℝ) × (Fin n → ℝ × ℝ)) : 0 ≤ G w := by
      dsimp only [G]; split <;> positivity
    have hInt : Integrable G (volume.prod volume) := by
      refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ ?_, ?_⟩
      · intro z
        by_cases hz : z.2 ∈ Ioo a.2 b.2
        · simpa only [G, ite_eq_left hz] using ((ih z b hz.2).1.const_mul
            (heatKernel (z.2 - a.2).toNNReal (z.1 - a.1) ^ 2))
        · simpa only [G, ite_eq_right hz, Pi.zero_def] using
            (integrable_zero (α := Fin n → ℝ × ℝ) ℝ volume)
      · simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _), hinner]
        exact integrable_fullSHEChainSquareStep n hab a.1 b.1
    refine ⟨(he.integrable_comp_emb e.symm.measurableEmbedding).mp (hG ▸ hInt), ?_⟩
    rw [← he.integral_comp', show (fun w ↦ kernelChain fullChainKernel (n + 1) a b (e.symm w) ^ 2)
        = G from hG]
    change (∫ w, G w ∂((volume : Measure (ℝ × ℝ)).prod volume)) = _
    rw [integral_prod G hInt]
    simp_rw [hinner]
    exact integral_fullSHEChainSquareStep n hab a.1 b.1

end HalfSpaceKPZ
