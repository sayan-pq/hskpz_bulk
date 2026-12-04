module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Products of square-integrable functions on product spaces -/

noncomputable section

public section

open MeasureTheory
open scoped InnerProductSpace

namespace HalfSpaceKPZ

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite μ] in
theorem norm_sq_L2_eq_integral_sq (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

omit [SFinite μ] [SFinite ν] in
private theorem memLp_l2Tensor (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    MemLp (fun p : X × Y ↦ f p.1 * g p.2) 2 (μ.prod ν) := by
  have hm : Measurable (fun p : X × Y ↦ f p.1 * g p.2) :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simpa only [mul_pow] using ((Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq)

/-- The square-integrable tensor product on a product measure. -/
def l2Tensor (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) : Lp ℝ 2 (μ.prod ν) :=
  (memLp_l2Tensor f g).toLp (fun p ↦ f p.1 * g p.2)

omit [SFinite μ] [SFinite ν] in
theorem coeFn_l2Tensor (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    ⇑(l2Tensor f g) =ᵐ[μ.prod ν] fun p ↦ f p.1 * g p.2 :=
  (memLp_l2Tensor f g).coeFn_toLp

theorem norm_l2Tensor (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    ‖l2Tensor f g‖ = ‖f‖ * ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_L2_eq_integral_sq, mul_pow, norm_sq_L2_eq_integral_sq, norm_sq_L2_eq_integral_sq,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [coeFn_l2Tensor f g] with p h
  rw [h, mul_pow]

omit [SFinite μ] [SFinite ν] in
theorem l2Tensor_add_left (f f' : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2Tensor (f + f') g = l2Tensor f g + l2Tensor f' g := by
  apply Lp.ext
  filter_upwards [coeFn_l2Tensor (f + f') g, coeFn_l2Tensor f g, coeFn_l2Tensor f' g,
    Lp.coeFn_add (l2Tensor f g) (l2Tensor f' g),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_add f f')]
    with p hsum hf hf' hfg hff
  rw [hsum, hfg, Pi.add_apply, hf, hf']
  rw [show (f + f') p.1 = f p.1 + f' p.1 from hff, add_mul]

omit [SFinite μ] [SFinite ν] in
theorem l2Tensor_add_right (f : Lp ℝ 2 μ) (g g' : Lp ℝ 2 ν) :
    l2Tensor f (g + g') = l2Tensor f g + l2Tensor f g' := by
  apply Lp.ext
  filter_upwards [coeFn_l2Tensor f (g + g'), coeFn_l2Tensor f g, coeFn_l2Tensor f g',
    Lp.coeFn_add (l2Tensor f g) (l2Tensor f g'),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_add g g')]
    with p hsum hg hg' hfg hgg
  rw [hsum, hfg, Pi.add_apply, hg, hg']
  rw [show (g + g') p.2 = g p.2 + g' p.2 from hgg, mul_add]

omit [SFinite μ] [SFinite ν] in
theorem l2Tensor_smul_left (c : ℝ) (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2Tensor (c • f) g = c • l2Tensor f g := by
  apply Lp.ext
  filter_upwards [coeFn_l2Tensor (c • f) g, coeFn_l2Tensor f g,
    Lp.coeFn_smul c (l2Tensor f g),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_smul c f)]
    with p hc hfg hs hf
  rw [hc, hs]
  change (c • f) p.1 * g p.2 = c * l2Tensor f g p
  rw [show (c • f) p.1 = c * f p.1 from hf, hfg, mul_assoc]

omit [SFinite μ] [SFinite ν] in
theorem l2Tensor_smul_right (c : ℝ) (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2Tensor f (c • g) = c • l2Tensor f g := by
  apply Lp.ext
  filter_upwards [coeFn_l2Tensor f (c • g), coeFn_l2Tensor f g,
    Lp.coeFn_smul c (l2Tensor f g),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_smul c g)]
    with p hc hfg hs hg
  rw [hc, hs]
  change f p.1 * (c • g) p.2 = c * l2Tensor f g p
  rw [show (c • g) p.2 = c * g p.2 from hg, hfg, mul_left_comm]

/-- Forming an (L²) tensor is continuous and bilinear. -/
@[expose] def l2TensorCLM : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 (μ.prod ν) :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := l2Tensor f
          map_add' := l2Tensor_add_right f
          map_smul' := fun c g ↦ l2Tensor_smul_right c f g }
      map_add' := fun f f' ↦ LinearMap.ext (l2Tensor_add_left f f')
      map_smul' := fun c f ↦ LinearMap.ext (l2Tensor_smul_left c f) }
    1 (fun f g ↦ by
      change ‖l2Tensor f g‖ ≤ 1 * ‖f‖ * ‖g‖
      rw [norm_l2Tensor, one_mul])

theorem l2TensorCLM_apply (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    l2TensorCLM f g = l2Tensor f g := by
  rw [l2TensorCLM, LinearMap.mkContinuous₂_apply]
  rfl

/-- A measure-preserving change on the second factor commutes with tensoring. -/
theorem compMeasurePreserving_l2Tensor_snd {Y' : Type*} [MeasurableSpace Y']
    {ν' : Measure Y'} [SFinite ν'] {e : Y → Y'} (he : MeasurePreserving e ν ν')
    (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν') :
    Lp.compMeasurePreserving _ ((MeasurePreserving.id μ).prod he) (l2Tensor f g) =
      l2Tensor f (Lp.compMeasurePreserving e he g) := by
  let h := (MeasurePreserving.id μ).prod he
  let G := Lp.compMeasurePreserving e he g
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (l2Tensor f g) h,
    h.quasiMeasurePreserving.ae_eq_comp (coeFn_l2Tensor f g), coeFn_l2Tensor f G,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_compMeasurePreserving g he)]
    with z h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans ((congrArg (f z.1 * ·) h₄).symm.trans h₃.symm))

end HalfSpaceKPZ
