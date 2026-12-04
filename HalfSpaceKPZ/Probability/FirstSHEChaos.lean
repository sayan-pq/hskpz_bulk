module

public import HalfSpaceKPZ.Probability.NoiseSymmetry
public import HalfSpaceKPZ.Heat.SquareConvolution
public import HalfSpaceKPZ.Heat.TimeIntegrability
public import HalfSpaceKPZ.Heat.RobinBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first noise insertion for the three coupled SHE kernels -/

public section

open MeasureTheory Set
open scoped NNReal InnerProductSpace

namespace HalfSpaceKPZ

/-- The order-one deterministic integrand for delta-to-delta full-space SHE. -/
@[expose] noncomputable def firstSHEIntegrand (s x t y : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.2 ∈ Ioo s t then
    heatKernel (z.2 - s).toNNReal (z.1 - x) * heatKernel (t - z.2).toNNReal (y - z.1)
  else 0

private theorem measurable_firstSHEIntegrand (s x t y : ℝ) :
    Measurable (firstSHEIntegrand s x t y) := by
  unfold firstSHEIntegrand
  apply Measurable.ite (measurable_snd measurableSet_Ioo) _ measurable_const
  simp only [heatKernel_apply, Real.coe_toNNReal']
  fun_prop

/-- The order-one chain is square integrable over all intermediate positions and times. -/
theorem memLp_firstSHEIntegrand (s x t y : ℝ) (hst : s < t) :
    MemLp (firstSHEIntegrand s x t y) 2 volume := by
  let f (z : ℝ × ℝ) := firstSHEIntegrand s x t y z ^ 2
  have hm : Measurable (firstSHEIntegrand s x t y) := measurable_firstSHEIntegrand s x t y
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  change Integrable f ((volume : Measure ℝ).prod volume)
  refine (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ Ioo s t
    · let a := (u - s).toNNReal
      let b := (t - u).toNNReal
      have ha : a ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hu.1)).ne'
      have hb : b ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hu.2)).ne'
      have ha₂ : a / 2 ≠ 0 := by positivity
      have hb₂ : b / 2 ≠ 0 := by positivity
      simp only [firstSHEIntegrand, ite_eq_left hu, mul_pow]
      change Integrable (fun z ↦ heatKernel a (z - x) ^ 2 * heatKernel b (y - z) ^ 2)
      simp_rw [heatKernel_sq ha, heatKernel_sq hb,
        mul_mul_mul_comm (heatKernelSquareMass a) _ (heatKernelSquareMass b)]
      exact (integrable_heatKernel_between ha₂ hb₂ x y).const_mul _
    · simpa only [firstSHEIntegrand, ite_eq_right hu, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Pi.zero_def] using (integrable_zero (α := ℝ) ℝ volume)
  · let C := (2 * √Real.pi)⁻¹ ^ 2 * heatKernel ((t - s).toNNReal / 2) (y - x)
    have hC : IntegrableOn (fun u ↦ C * ((√(u - s))⁻¹ * (√(t - u))⁻¹)) (Ioo s t) :=
      (integrableOn_Ioo_inv_sqrt_mul_inv_sqrt hst).const_mul C
    have hbound := hC.integrable_indicator measurableSet_Ioo
    apply hbound.congr
    refine ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ Ioo s t
    · let a := (u - s).toNNReal
      let b := (t - u).toNNReal
      have hau : (a : ℝ) = u - s := Real.coe_toNNReal _ (sub_nonneg.mpr hu.1.le)
      have hbu : (b : ℝ) = t - u := Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le)
      have ha : a ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hu.1)).ne'
      have hb : b ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hu.2)).ne'
      have ha₂ : a / 2 ≠ 0 := by positivity
      have hb₂ : b / 2 ≠ 0 := by positivity
      have huv : a / 2 + b / 2 = (t - s).toNNReal / 2 := by
        apply NNReal.eq
        simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, hau, hbu,
          Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)]
        ring
      simp only [firstSHEIntegrand, ite_eq_left hu, indicator_of_mem hu, Real.norm_eq_abs,
        mul_pow]
      change C * ((√(u - s))⁻¹ * (√(t - u))⁻¹) =
        ∫ z, |heatKernel a (z - x) ^ 2 * heatKernel b (y - z) ^ 2|
      have habs (z : ℝ) : |heatKernel a (z - x) ^ 2 * heatKernel b (y - z) ^ 2| =
          heatKernel a (z - x) ^ 2 * heatKernel b (y - z) ^ 2 := abs_of_nonneg (by positivity)
      simp_rw [habs]
      simp_rw [heatKernel_sq ha, heatKernel_sq hb,
        mul_mul_mul_comm (heatKernelSquareMass a) _ (heatKernelSquareMass b)]
      rw [integral_const_mul, integral_heatKernel_between ha₂ hb₂, huv]
      simp only [C, heatKernelSquareMass, hau, hbu, Real.sqrt_mul Real.pi_pos.le, mul_inv]
      ring
    · simp only [firstSHEIntegrand, ite_eq_right hu, indicator_of_notMem hu,
        zero_pow (by decide : (2 : ℕ) ≠ 0), norm_zero, integral_zero]

/-- The order-one full-space SHE term as a centered Gaussian element of the common `L²`. -/
noncomputable def firstSHEChaos (s x t y : ℝ) (hst : s < t) : Lp ℝ 2 whiteNoiseLaw :=
  whiteNoiseIntegral ((memLp_firstSHEIntegrand s x t y hst).toLp (firstSHEIntegrand s x t y))

theorem integral_firstSHEChaos (s x t y : ℝ) (hst : s < t) :
    ∫ ω, firstSHEChaos s x t y hst ω ∂whiteNoiseLaw = 0 :=
  integral_whiteNoiseIntegral _

/-- The two parabolic factors in an order-one full-space integrand combine to a
single factor depending only on the outer endpoints. -/
theorem firstSHEIntegrand_shear (s x t y v : ℝ) (z : ℝ × ℝ) :
    firstSHEIntegrand s (x + v * s) t (y + v * t) (z.1 + v * z.2, z.2) =
      Real.exp (-v * (y - x) - v ^ 2 * (t - s) / 2) * firstSHEIntegrand s x t y z := by
  by_cases hz : z.2 ∈ Ioo s t
  · simp only [firstSHEIntegrand, ite_eq_left hz]
    let a := (z.2 - s).toNNReal
    let b := (t - z.2).toNNReal
    have hza : (a : ℝ) = z.2 - s := Real.coe_toNNReal _ (sub_nonneg.mpr hz.1.le)
    have hzb : (b : ℝ) = t - z.2 := Real.coe_toNNReal _ (sub_nonneg.mpr hz.2.le)
    have ha : a ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hz.1)).ne'
    have hb : b ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hz.2)).ne'
    change heatKernel a (z.1 + v * z.2 - (x + v * s)) *
      heatKernel b (y + v * t - (z.1 + v * z.2)) = _
    rw [show z.1 + v * z.2 - (x + v * s) = z.1 - x + v * (a : ℝ) by rw [hza]; ring,
      show y + v * t - (z.1 + v * z.2) = y - z.1 + v * (b : ℝ) by rw [hzb]; ring,
      heatKernel_add_drift ha, heatKernel_add_drift hb]
    change Real.exp _ * heatKernel a _ * (Real.exp _ * heatKernel b _) =
      Real.exp _ * (heatKernel a _ * heatKernel b _)
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    rw [hza, hzb]
    ring
  · simp only [firstSHEIntegrand, ite_eq_right hz, mul_zero]

/-- The order-one full-space chaos obeys the parabolic shear law. -/
theorem map_firstSHEChaos_shear (s x t y v : ℝ) (hst : s < t) :
    whiteNoiseLaw.map (⇑(firstSHEChaos s (x + v * s) t (y + v * t) hst)) =
      whiteNoiseLaw.map (fun ω ↦ Real.exp (-v * (y - x) - v ^ 2 * (t - s) / 2) *
        firstSHEChaos s x t y hst ω) := by
  let F := firstSHEIntegrand s x t y
  let G := firstSHEIntegrand s (x + v * s) t (y + v * t)
  let hf : MemLp F 2 volume := memLp_firstSHEIntegrand s x t y hst
  let hg : MemLp G 2 volume := memLp_firstSHEIntegrand s (x + v * s) t (y + v * t) hst
  let f : NoiseTests := hf.toLp F
  let g : NoiseTests := hg.toLp G
  let c := Real.exp (-v * (y - x) - v ^ 2 * (t - s) / 2)
  let e (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + v * z.2, z.2)
  have he : MeasurePreserving e volume volume := measurePreserving_spaceShear (by fun_prop)
  have htest : Lp.compMeasurePreserving e he g = c • f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving g he, Lp.coeFn_smul c f, hf.coeFn_toLp,
      he.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp] with z hez hcz hfz hgz
    rw [hez, hcz]
    change g (e z) = c * f z
    change g (e z) = G (e z) at hgz
    rw [hgz, show f z = F z from hfz]
    exact firstSHEIntegrand_shear s x t y v z
  have hlaw : whiteNoiseLaw.map (fun ω ↦ ω (Lp.compMeasurePreserving e he g)) =
      whiteNoiseLaw.map (fun ω ↦ ω g) := by
    have hm : Measurable (fun (ω : NoiseTests → ℝ) (j : NoiseTests) ↦
        ω (Lp.compMeasurePreserving e he j)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply _
    change whiteNoiseLaw.map ((fun ω : NoiseTests → ℝ ↦ ω g) ∘
      (fun ω j ↦ ω (Lp.compMeasurePreserving e he j))) = _
    rw [← Measure.map_map (measurable_pi_apply g) hm, map_whiteNoiseLaw_compMeasurePreserving he]
  change whiteNoiseLaw.map (⇑(whiteNoiseIntegral g)) =
    whiteNoiseLaw.map (fun ω ↦ c * whiteNoiseIntegral f ω)
  calc
    _ = whiteNoiseLaw.map (fun ω ↦ ω g) := Measure.map_congr (coeFn_whiteNoiseIntegral g)
    _ = whiteNoiseLaw.map (fun ω ↦ ω (c • f)) := by rw [← htest, hlaw]
    _ = whiteNoiseLaw.map (⇑(whiteNoiseIntegral (c • f))) :=
      Measure.map_congr (coeFn_whiteNoiseIntegral (c • f)).symm
    _ = _ := by
      rw [map_smul]
      exact Measure.map_congr (Lp.coeFn_smul c (whiteNoiseIntegral f))

/-- The order-one half-line integrand, extended by zero on negative space. -/
noncomputable def firstHalfSHEIntegrand (p : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ)
    (s t : ℝ) (x y : ℝ≥0) (z : ℝ × ℝ) : ℝ :=
  if z.2 ∈ Ioo s t ∧ 0 ≤ z.1 then
    p (z.2 - s).toNNReal x z.1.toNNReal * p (t - z.2).toNNReal z.1.toNNReal y
  else 0

private theorem memLp_firstHalfSHEIntegrand {p : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ}
    (hp : Measurable (fun q : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ p q.1 q.2.1 q.2.2))
    {s t : ℝ} (hst : s < t) (x y : ℝ≥0) (C : ℝ)
    (hpos : ∀ v a b, 0 < v → 0 ≤ p v a b)
    (hbound : ∀ v a b, 0 < v → v ≤ (t - s).toNNReal →
      p v a b ≤ C * heatKernel v ((b : ℝ) - a)) (hC : 0 ≤ C) :
    MemLp (firstHalfSHEIntegrand p s t x y) 2 volume := by
  have hmeas : Measurable (firstHalfSHEIntegrand p s t x y) := by
    unfold firstHalfSHEIntegrand
    refine Measurable.ite ((measurable_snd measurableSet_Ioo).inter (measurable_fst measurableSet_Ici))
      ?_ measurable_const
    have h₁ : Measurable (fun z : ℝ × ℝ ↦ ((z.2 - s).toNNReal, x, z.1.toNNReal)) := by fun_prop
    have h₂ : Measurable (fun z : ℝ × ℝ ↦ ((t - z.2).toNNReal, z.1.toNNReal, y)) := by fun_prop
    exact (hp.comp h₁).mul (hp.comp h₂)
  have hfull := (memLp_firstSHEIntegrand s (x : ℝ) t (y : ℝ) hst).const_mul (C ^ 2)
  apply hfull.mono' hmeas.aestronglyMeasurable
  refine ae_of_all _ fun z ↦ ?_
  by_cases hzT : z.2 ∈ Ioo s t
  · rw [firstSHEIntegrand, ite_eq_left hzT]
    by_cases hzX : 0 ≤ z.1
    · simp only [firstHalfSHEIntegrand, ite_eq_left (And.intro hzT hzX)]
      let a := (z.2 - s).toNNReal
      let b := (t - z.2).toNNReal
      have ha : 0 < a := Real.toNNReal_pos.mpr (sub_pos.mpr hzT.1)
      have hb : 0 < b := Real.toNNReal_pos.mpr (sub_pos.mpr hzT.2)
      have ha' := hbound a x z.1.toNNReal ha (Real.toNNReal_mono (by linarith [hzT.2]))
      have hb' := hbound b z.1.toNNReal y hb (Real.toNNReal_mono (by linarith [hzT.1]))
      simp only [Real.coe_toNNReal _ hzX] at ha' hb'
      change ‖p a x z.1.toNNReal * p b z.1.toNNReal y‖ ≤
        C ^ 2 * (heatKernel a (z.1 - x) * heatKernel b ((y : ℝ) - z.1))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos _ _ _ ha) (hpos _ _ _ hb))]
      calc
        _ ≤ (C * heatKernel a (z.1 - x)) * (C * heatKernel b ((y : ℝ) - z.1)) :=
          mul_le_mul ha' hb' (hpos _ _ _ hb) (mul_nonneg hC (heatKernel_nonneg _ _))
        _ = _ := by ring
    · rw [firstHalfSHEIntegrand, ite_eq_right (fun hz ↦ hzX hz.2), norm_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
  · have hz : ¬ (z.2 ∈ Ioo s t ∧ 0 ≤ z.1) := fun h ↦ hzT h.1
    simp only [firstHalfSHEIntegrand, firstSHEIntegrand, ite_eq_right hzT,
      ite_eq_right hz, norm_zero, mul_zero, le_refl]

/-- The Dirichlet order-one term is square integrable against the common white noise. -/
theorem memLp_firstDirichletSHEIntegrand (s t : ℝ) (hst : s < t) (x y : ℝ≥0) :
    MemLp (firstHalfSHEIntegrand dirichletHeatKernel s t x y) 2 volume := by
  refine memLp_firstHalfSHEIntegrand ?_ hst x y 1 (fun v a b _ ↦ dirichletHeatKernel_nonneg v a b)
    (fun v a b _ _ ↦ by simpa only [one_mul] using dirichletHeatKernel_le_full v a b) (by norm_num)
  simp only [dirichletHeatKernel, heatKernel_apply]
  fun_prop

/-- The Robin order-one term is square integrable against the common white noise. -/
theorem memLp_firstRobinSHEIntegrand (α s t : ℝ) (hst : s < t) (x y : ℝ≥0) :
    MemLp (firstHalfSHEIntegrand (robinHeatKernel α) s t x y) 2 volume := by
  refine memLp_firstHalfSHEIntegrand (measurable_robinHeatKernel α) hst x y
    (2 + 2 * |α - 1 / 2| * Real.exp ((α - 1 / 2) ^ 2 * (t - s).toNNReal) *
      √(Real.pi * (t - s).toNNReal)) (fun v a b hv ↦ (robinHeatKernel_pos hv.ne' α a b).le)
    (fun v a b hv hle ↦ robinHeatKernel_le_mul_full_of_le hv.ne' hle α a b) (by positivity)

/-- The order-one Dirichlet SHE term on the full-space noise probability space. -/
noncomputable def firstDirichletSHEChaos (s t : ℝ) (hst : s < t) (x y : ℝ≥0) :
    Lp ℝ 2 whiteNoiseLaw := whiteNoiseIntegral ((memLp_firstDirichletSHEIntegrand s t hst x y).toLp
      (firstHalfSHEIntegrand dirichletHeatKernel s t x y))

/-- The order-one Robin SHE term on the full-space noise probability space. -/
noncomputable def firstRobinSHEChaos (α s t : ℝ) (hst : s < t) (x y : ℝ≥0) :
    Lp ℝ 2 whiteNoiseLaw := whiteNoiseIntegral ((memLp_firstRobinSHEIntegrand α s t hst x y).toLp
      (firstHalfSHEIntegrand (robinHeatKernel α) s t x y))

theorem integral_firstDirichletSHEChaos (s t : ℝ) (hst : s < t) (x y : ℝ≥0) :
    ∫ ω, firstDirichletSHEChaos s t hst x y ω ∂whiteNoiseLaw = 0 :=
  integral_whiteNoiseIntegral _

theorem integral_firstRobinSHEChaos (α s t : ℝ) (hst : s < t) (x y : ℝ≥0) :
    ∫ ω, firstRobinSHEChaos α s t hst x y ω ∂whiteNoiseLaw = 0 :=
  integral_whiteNoiseIntegral _

/-- The order-one Dirichlet term vanishes at a wall endpoint. -/
theorem firstDirichletSHEChaos_eq_zero_of_wall {s t : ℝ} (hst : s < t) {x y : ℝ≥0}
    (h : x = 0 ∨ y = 0) : firstDirichletSHEChaos s t hst x y = 0 := by
  have heq : firstHalfSHEIntegrand dirichletHeatKernel s t x y = 0 := by
    ext z
    rcases h with rfl | rfl <;> simp [firstHalfSHEIntegrand]
  unfold firstDirichletSHEChaos
  have hLp : (memLp_firstDirichletSHEIntegrand s t hst x y).toLp
      (firstHalfSHEIntegrand dirichletHeatKernel s t x y) = 0 := by
    apply Lp.ext
    filter_upwards [(memLp_firstDirichletSHEIntegrand s t hst x y).coeFn_toLp,
      Lp.coeFn_zero (μ := (volume : Measure (ℝ × ℝ))) (p := 2) (E := ℝ)] with z hz hzero
    rw [hz, hzero, heq]
  rw [hLp, map_zero]

end HalfSpaceKPZ
