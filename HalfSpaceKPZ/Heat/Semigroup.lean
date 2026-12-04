module

public import HalfSpaceKPZ.Heat.Kernels
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Chapman–Kolmogorov for the two image kernels -/

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

private theorem integral_imageKernels {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (a x y : ℝ) (ha : a ^ 2 = 1) :
    (∫ z in Ioi (0 : ℝ),
        (heatKernel s (z - x) + a * heatKernel s (z + x)) *
        (heatKernel t (y - z) + a * heatKernel t (y + z))) =
      heatKernel (s + t) (y - x) + a * heatKernel (s + t) (y + x) := by
  let f : ℝ → ℝ := fun z ↦ heatKernel s (z - x) + a * heatKernel s (z + x)
  let g : ℝ → ℝ := fun z ↦ f z * heatKernel t (y - z)
  have hreflect (z : ℝ) : f (-z) = a * f z := by
    dsimp only [f]
    rw [show -z - x = -(z + x) by ring, show -z + x = -(z - x) by ring,
      heatKernel_neg, heatKernel_neg]
    calc
      _ = a * heatKernel s (z - x) + a ^ 2 * heatKernel s (z + x) := by
        rw [ha, one_mul, add_comm]
      _ = _ := by ring
  have h₁ := integrable_heatKernel_between hs ht x y
  have h₂ : Integrable (fun z ↦ heatKernel s (z + x) * heatKernel t (y - z)) := by
    simpa only [sub_neg_eq_add] using integrable_heatKernel_between hs ht (-x) y
  have hg : Integrable g := by
    simpa only [g, f, add_mul, mul_assoc, Pi.add_def] using h₁.add (h₂.const_mul a)
  have hgneg : Integrable (fun z ↦ g (-z)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hg
  calc
    _ = ∫ z in Ioi (0 : ℝ), (g z + g (-z)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z _
      dsimp only [g]
      rw [hreflect, sub_neg_eq_add]
      change f z * (heatKernel t (y - z) + a * heatKernel t (y + z)) = _
      ring
    _ = (∫ z in Ioi (0 : ℝ), g z) + (∫ z in Ioi (0 : ℝ), g (-z)) :=
      integral_add hg.integrableOn hgneg.integrableOn
    _ = ∫ z, g z := by
      rw [integral_comp_neg_Ioi, neg_zero, add_comm, ← setIntegral_union
        (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg.integrableOn hg.integrableOn,
        Iic_union_Ioi, Measure.restrict_univ]
    _ = _ := by
      simp only [g, f, add_mul, mul_assoc]
      rw [integral_add h₁ (h₂.const_mul a), integral_const_mul, integral_heatKernel_between hs ht]
      simpa only [sub_neg_eq_add] using congrArg (fun z ↦ heatKernel (s + t) (y - x) + a * z)
        (integral_heatKernel_between hs ht (-x) y)

/-- Chapman–Kolmogorov for the killed half-line kernel. The integration variable is
a real variable restricted to the open half-line. -/
theorem integral_dirichletHeatKernel_mul {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : ℝ≥0) :
    (∫ z in Ioi (0 : ℝ), dirichletHeatKernel s x z.toNNReal *
        dirichletHeatKernel t z.toNNReal y) = dirichletHeatKernel (s + t) x y := by
  have h := integral_imageKernels hs ht (-1) (x : ℝ) (y : ℝ) (by norm_num)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  change _ = heatKernel (s + t) ((y : ℝ) - x) - heatKernel (s + t) ((y : ℝ) + x)
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  simp only [dirichletHeatKernel, Real.coe_toNNReal z (le_of_lt hz)]

/-- Chapman–Kolmogorov for reflection at the wall. -/
theorem integral_neumannHeatKernel_mul {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : ℝ≥0) :
    (∫ z in Ioi (0 : ℝ), neumannHeatKernel s x z.toNNReal *
        neumannHeatKernel t z.toNNReal y) = neumannHeatKernel (s + t) x y := by
  have h := integral_imageKernels hs ht 1 (x : ℝ) (y : ℝ) (one_pow 2)
  simp only [one_mul] at h
  change _ = heatKernel (s + t) ((y : ℝ) - x) + heatKernel (s + t) ((y : ℝ) + x)
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  simp only [neumannHeatKernel, Real.coe_toNNReal z (le_of_lt hz)]

end HalfSpaceKPZ
