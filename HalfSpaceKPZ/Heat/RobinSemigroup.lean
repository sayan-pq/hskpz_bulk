module

public import HalfSpaceKPZ.Heat.Boundary
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Chapman–Kolmogorov for the Robin heat kernel -/

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

private theorem robinCorrection_convolution {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (a x y : ℝ) :
    Integrable (fun z ↦ robinCorrection a s (x + z) * heatKernel t (y - z)) ∧
      (∫ z, robinCorrection a s (x + z) * heatKernel t (y - z)) =
        robinCorrection a (s + t) (x + y) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (v : ℝ × ℝ) :=
    Real.exp (-a * v.2) * (heatKernel s (x + v.1 + v.2) * heatKernel t (y - v.1))
  have hm : Measurable F := by
    simp only [F, heatKernel_apply]
    fun_prop
  have hsect (w : ℝ) : Integrable (fun z ↦ F (z, w)) := by
    simpa only [F, show ∀ z w : ℝ, x + z + w = z - (-x - w) by intros; ring] using
      (integrable_heatKernel_between hs ht (-x - w) y).const_mul (Real.exp (-a * w))
  have hI (w : ℝ) : (∫ z, F (z, w)) = Real.exp (-a * w) * heatKernel (s + t) (x + y + w) := by
    have heq : (fun z ↦ F (z, w)) = fun z ↦
        Real.exp (-a * w) * (heatKernel s (z - (-x - w)) * heatKernel t (y - z)) := by
      funext z
      dsimp only [F]
      rw [show x + z + w = z - (-x - w) by ring]
    rw [heq, integral_const_mul, integral_heatKernel_between hs ht,
      show y - (-x - w) = x + y + w by ring]
  have hF : Integrable F ((volume : Measure ℝ).prod ν) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ hsect, ?_⟩
    have hnonneg (v : ℝ × ℝ) : 0 ≤ F v :=
      mul_nonneg (Real.exp_nonneg _) (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _), hI]
    exact (integrable_robin_correction (add_ne_zero.mpr (Or.inl hs)) a (x + y)).integrableOn
  have hJ (z : ℝ) : (∫ w, F (z, w) ∂ν) = robinCorrection a s (x + z) * heatKernel t (y - z) := by
    rw [robinCorrection, ← integral_mul_const]
    congr 1
    funext w
    dsimp only [F]
    ring
  refine ⟨by simpa only [hJ] using hF.integral_prod_left, ?_⟩
  simp_rw [← hJ]
  rw [← integral_prod F hF, integral_prod_symm F hF]
  simp_rw [hI]
  rfl

private theorem robinHeatKernelAtReal_convolution {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (α : ℝ) (x : ℝ≥0) (y : ℝ) :
    Integrable (fun z ↦ robinHeatKernelAtReal α s x z * heatKernel t (y - z)) ∧
      (∫ z, robinHeatKernelAtReal α s x z * heatKernel t (y - z)) =
        robinHeatKernelAtReal α (s + t) x y := by
  let a := α - 1 / 2
  have h₁ := integrable_heatKernel_between hs ht x y
  have h₂ : Integrable (fun z ↦ heatKernel s (z + (x : ℝ)) * heatKernel t (y - z)) := by
    simpa only [sub_neg_eq_add] using integrable_heatKernel_between hs ht (-(x : ℝ)) y
  obtain ⟨h₃, h₃'⟩ := robinCorrection_convolution hs ht a x y
  have hEq : (fun z ↦ robinHeatKernelAtReal α s x z * heatKernel t (y - z)) =
      (fun z ↦ heatKernel s (z - x) * heatKernel t (y - z)) +
        (fun z ↦ heatKernel s (z + x) * heatKernel t (y - z)) -
        (fun z ↦ (2 * a) * (robinCorrection a s ((x : ℝ) + z) * heatKernel t (y - z))) := by
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, robinHeatKernelAtReal, a]
    ring
  rw [hEq]
  refine ⟨(h₁.add h₂).sub (h₃.const_mul _), ?_⟩
  rw [integral_sub' (h₁.add h₂) (h₃.const_mul _), integral_add' h₁ h₂, integral_const_mul, h₃',
    integral_heatKernel_between hs ht x y]
  have h₂' := integral_heatKernel_between hs ht (-(x : ℝ)) y
  rw [show y - -(x : ℝ) = y + x from sub_neg_eq_add _ _] at h₂'
  simp only [sub_neg_eq_add] at h₂'
  rw [h₂', robinHeatKernelAtReal, add_comm (x : ℝ) y]

private theorem integrable_weighted_robin_heat {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (α : ℝ) (x y : ℝ≥0) :
    Integrable (fun v : ℝ × ℝ ↦ Real.exp (-(α - 1 / 2) * v.2) *
      (robinHeatKernelAtReal α s x v.1 * heatKernel t ((y : ℝ) + v.1 + v.2)))
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let a := α - 1 / 2
  let C : ℝ := 2 + 2 * |a| * Real.exp (a ^ 2 * (s : ℝ)) * √(Real.pi * (s : ℝ))
  let F (v : ℝ × ℝ) :=
    Real.exp (-a * v.2) * (robinHeatKernelAtReal α s x v.1 * heatKernel t ((y : ℝ) + v.1 + v.2))
  let G (v : ℝ × ℝ) :=
    Real.exp (-a * v.2) * (heatKernel s (v.1 - x) * heatKernel t (-(y : ℝ) - v.2 - v.1))
  have hm : Measurable F := (continuous_const.mul continuous_snd).rexp.measurable.mul
    (((continuous_robinHeatKernelAtReal α hs x).comp continuous_fst).measurable.mul
      (((continuous_heatKernel t).comp
        ((continuous_const.add continuous_fst).add continuous_snd)).measurable))
  have hmG : Measurable G := by
    simp only [G, heatKernel_apply]
    fun_prop
  have hG : Integrable G ((volume : Measure ℝ).prod ν) := by
    refine (integrable_prod_iff' hmG.aestronglyMeasurable).2 ⟨ae_of_all _ ?_, ?_⟩
    · intro w
      exact (integrable_heatKernel_between hs ht x (-(y : ℝ) - w)).const_mul (Real.exp (-a * w))
    · have hn (v : ℝ × ℝ) : 0 ≤ G v :=
        mul_nonneg (Real.exp_nonneg _) (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
      have hI (w : ℝ) : (∫ u, G (u, w)) = Real.exp (-a * w) *
          heatKernel (s + t) ((x : ℝ) + y + w) := by
        simp only [G, integral_const_mul, integral_heatKernel_between hs ht]
        rw [show -(y : ℝ) - w - x = -((x : ℝ) + y + w) by ring, heatKernel_neg]
      simp_rw [hI]
      exact (integrable_robin_correction (add_ne_zero.mpr (Or.inl hs)) a ((x : ℝ) + y)).integrableOn
  change Integrable F (ν.prod ν)
  have hG' : Integrable G (ν.prod ν) :=
    hG.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  apply (hG'.const_mul C).mono' hm.aestronglyMeasurable
  change ∀ᵐ v ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))), _
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    (μ := (volume : Measure ℝ).prod volume)] with v hv
  have hv₁ : 0 ≤ v.1 := (show 0 < v.1 from hv.1).le
  have hK : robinHeatKernelAtReal α s x v.1 = robinHeatKernel α s x v.1.toNNReal := by
    rw [← robinHeatKernelAtReal_coe, Real.coe_toNNReal _ hv₁]
  have hn := (robinHeatKernel_pos hs α x v.1.toNNReal).le
  have hbound := robinHeatKernel_le_mul_full hs α x v.1.toNNReal
  rw [Real.coe_toNNReal _ hv₁] at hbound
  simp only [F, G, hK, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hn (heatKernel_nonneg _ _))),
    show ∀ u w : ℝ, -(y : ℝ) - w - u = -((y : ℝ) + u + w) by intros; ring, heatKernel_neg]
  calc
    _ ≤ Real.exp (-a * v.2) * ((C * heatKernel s (v.1 - x)) *
        heatKernel t ((y : ℝ) + v.1 + v.2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound (heatKernel_nonneg _ _))
        (Real.exp_nonneg _)
    _ = _ := by ring

private theorem robinReflectionCorrection_fubini {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (α : ℝ) (x y : ℝ≥0) :
    let a := α - 1 / 2
    let f (z : ℝ) := Real.exp (-a * z) * heatKernel t ((y : ℝ) + z) *
      (∫ w in 0..z, Real.exp (a * w) * robinHeatKernelAtReal α s x w)
    let g (w : ℝ) := robinHeatKernelAtReal α s x w * robinCorrection a t ((y : ℝ) + w)
    IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), f z) = ∫ w in Ioi (0 : ℝ), g w := by
  intro a f g
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let A : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  let e := (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).trans (MeasurableEquiv.shearSubRight ℝ)
  let H (p : ℝ × ℝ) := Real.exp (-a * p.2) *
    (robinHeatKernelAtReal α s x p.1 * heatKernel t ((y : ℝ) + p.1 + p.2))
  have hA : MeasurableSet A := measurableSet_Ioi.prod measurableSet_Ioi
  have he : MeasurePreserving e μ μ := measurePreserving_prod_sub_swap volume volume
  have hH : IntegrableOn H A μ := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact integrable_weighted_robin_heat hs ht α x y
  let G := (e ⁻¹' A).indicator (H ∘ e)
  have hG : Integrable G μ := IntegrableOn.integrable_indicator
    ((he.integrableOn_comp_preimage e.measurableEmbedding).mpr hH) (e.measurable hA)
  have hGslice (z : ℝ) :
      (∫ w, G (z, w)) = (Ioi (0 : ℝ)).indicator f z := by
    have hGval (w : ℝ) : G (z, w) =
        (Ioo (0 : ℝ) z).indicator
          (fun w ↦ (Real.exp (-a * z) * heatKernel t ((y : ℝ) + z)) *
            (Real.exp (a * w) * robinHeatKernelAtReal α s x w)) w := by
      have hmem : (z, w) ∈ e ⁻¹' A ↔ w ∈ Ioo (0 : ℝ) z := by
        change (0 < w ∧ 0 < z - w) ↔ _
        exact and_congr_right fun _ ↦ sub_pos
      by_cases hw : w ∈ Ioo (0 : ℝ) z
      · dsimp only [G]
        rw [indicator_of_mem (hmem.mpr hw), indicator_of_mem hw]
        change Real.exp (-a * (z - w)) *
            (robinHeatKernelAtReal α s x w * heatKernel t ((y : ℝ) + w + (z - w))) = _
        rw [show -a * (z - w) = -a * z + a * w by ring, Real.exp_add,
          show (y : ℝ) + w + (z - w) = y + z by ring]
        ring
      · dsimp only [G]
        rw [indicator_of_notMem (fun h ↦ hw (hmem.mp h)), indicator_of_notMem hw]
    by_cases hz : z ∈ Ioi (0 : ℝ)
    · simp_rw [hGval]
      rw [indicator_of_mem hz, integral_indicator measurableSet_Ioo, integral_const_mul,
        restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hz)]
    · rw [indicator_of_notMem hz]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ fun w ↦ by
        have hnot : w ∉ Ioo (0 : ℝ) z := fun hw ↦ hz (hw.1.trans hw.2)
        change G (z, w) = 0
        rw [hGval, indicator_of_notMem hnot]
  have hg (w : ℝ) : (∫ r in Ioi (0 : ℝ), H (w, r)) = g w := by
    rw [show g w = robinHeatKernelAtReal α s x w * robinCorrection a t ((y : ℝ) + w) from rfl,
      robinCorrection, ← integral_const_mul]
    congr 1
    funext r
    dsimp only [H]
    ring
  rw [IntegrableOn, ← Measure.prod_restrict] at hH
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp ?_, ?_, ?_⟩
  · simpa only [hGslice] using hG.integral_prod_left
  · simpa only [hg, IntegrableOn] using hH.integral_prod_left
  · calc
      _ = ∫ z, ∫ w, G (z, w) := by simp_rw [hGslice, integral_indicator measurableSet_Ioi]
      _ = ∫ p, G p ∂μ := (integral_prod G hG).symm
      _ = ∫ p in A, H p ∂μ := by
        dsimp only [G]
        rw [integral_indicator (e.measurable hA)]
        exact he.setIntegral_preimage_emb e.measurableEmbedding H A
      _ = _ := by
        rw [← Measure.prod_restrict, integral_prod H hH]
        simp_rw [hg]

/-- The Robin heat kernel satisfies Chapman–Kolmogorov on the half-line for
every real Robin parameter. -/
theorem integral_robinHeatKernel_mul {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (α : ℝ) (x y : ℝ≥0) :
    (∫ z in Ioi (0 : ℝ), robinHeatKernel α s x z.toNNReal *
      robinHeatKernel α t z.toNNReal y) = robinHeatKernel α (s + t) x y := by
  let a := α - 1 / 2
  let H := robinHeatKernelAtReal α s x
  let g (z : ℝ) := H z * heatKernel t ((y : ℝ) - z)
  let f (z : ℝ) := Real.exp (-a * z) * heatKernel t ((y : ℝ) + z) *
    (∫ w in 0..z, Real.exp (a * w) * H w)
  let j (z : ℝ) := H z * robinCorrection a t ((y : ℝ) + z)
  obtain ⟨hg, hh⟩ := robinHeatKernelAtReal_convolution hs ht α x (y : ℝ)
  obtain ⟨hf, hj, hfj⟩ := robinReflectionCorrection_fubini hs ht α x y
  have hgn : Integrable (fun z ↦ g (-z)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hg
  let k (z : ℝ) := H z * heatKernel t ((y : ℝ) + z)
  have hkEq (z : ℝ) : g (-z) = k z - 2 * a * f z := by
    dsimp only [g, H]
    rw [robinHeatKernelAtReal_reflect α hs, sub_neg_eq_add]
    dsimp only [H, f, a, k]
    ring
  have hk : IntegrableOn k (Ioi 0) := by
    have h := hgn.integrableOn.add (hf.const_mul (2 * a))
    refine h.congr (ae_of_all _ fun z ↦ ?_)
    change g (-z) + (2 * a) * f z = k z
    rw [hkEq]
    ring
  have hsplit : (∫ z, g z) = (∫ z in Ioi (0 : ℝ), g z) + ∫ z in Ioi (0 : ℝ), g (-z) := by
    rw [integral_comp_neg_Ioi, neg_zero, add_comm, ← setIntegral_union
      (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg.integrableOn hg.integrableOn,
      Iic_union_Ioi, Measure.restrict_univ]
  rw [← robinHeatKernelAtReal_coe, ← hh, hsplit]
  change _ = (∫ z in Ioi (0 : ℝ), g z) + ∫ z in Ioi (0 : ℝ), g (-z)
  simp_rw [hkEq]
  rw [integral_sub hk (hf.const_mul (2 * a)), integral_const_mul, hfj, ← add_sub_assoc,
    ← integral_add hg.integrableOn hk, ← integral_const_mul]
  have hsum : IntegrableOn (fun z ↦ g z + k z) (Ioi 0) := hg.integrableOn.add hk
  have hj' : IntegrableOn (fun z ↦ 2 * a * j z) (Ioi 0) := hj.const_mul (2 * a)
  change _ = (∫ z in Ioi (0 : ℝ), g z + k z) - ∫ z in Ioi (0 : ℝ), 2 * a * j z
  rw [← integral_sub hsum hj']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hz' : 0 ≤ z := (show 0 < z from hz).le
  change robinHeatKernel α s x z.toNNReal * robinHeatKernel α t z.toNNReal y =
    g z + k z - 2 * a * j z
  rw [← robinHeatKernelAtReal_coe, ← robinHeatKernelAtReal_coe,
    Real.coe_toNNReal z hz']
  dsimp only [g, k, j, H, robinHeatKernelAtReal]
  simp only [Real.coe_toNNReal z hz', add_comm z (y : ℝ), a]
  ring

end HalfSpaceKPZ
