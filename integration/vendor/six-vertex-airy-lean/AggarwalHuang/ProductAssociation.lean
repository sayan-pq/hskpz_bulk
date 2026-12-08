import Mathlib.MeasureTheory.Integral.Pi

/-!
# Positive association for independent real variables
-/

namespace AggarwalHuang

open MeasureTheory Set

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Preorder X]

/-- Positive association, tested against increasing functions with values in [0,1]. -/
def IsAssociated (μ : Measure X) : Prop :=
  ∀ f g : X → ℝ, Measurable f → Measurable g → Monotone f → Monotone g →
    (∀ x, f x ∈ Icc 0 1) → (∀ x, g x ∈ Icc 0 1) →
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ

omit [Preorder X] in
private theorem integrable_of_mem_unit {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (h : ∀ x, f x ∈ Icc 0 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2)

private theorem mul_mem_unit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    a*b ∈ Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by simpa only [mul_one] using ha.2)⟩

omit [Preorder X] in
private theorem integral_mem_unit {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (h : ∀ x, f x ∈ Icc 0 1) : (∫ x, f x ∂μ) ∈ Icc 0 1 := by
  refine ⟨integral_nonneg fun x => (h x).1, ?_⟩
  calc
    _ ≤ ∫ _ : X, (1 : ℝ) ∂μ :=
      integral_mono (integrable_of_mem_unit hf h) (integrable_const 1) fun x => (h x).2
    _ = 1 := by simp

set_option maxHeartbeats 1200000 in
theorem isAssociated_real (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsAssociated μ := by
  intro f g hf hg hfm hgm hfI hgI
  have hfi := integrable_of_mem_unit (μ := μ) hf hfI
  have hgi := integrable_of_mem_unit (μ := μ) hg hgI
  have hpi := integrable_of_mem_unit (μ := μ) (hf.mul hg) (fun x => mul_mem_unit (hfI x) (hgI x))
  have hA : Integrable (fun z : ℝ × ℝ => f z.1 * g z.1) (μ.prod μ) := by
    simpa using! hpi.mul_prod (integrable_const (1 : ℝ) (μ := μ))
  have hB : Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) (μ.prod μ) := hfi.mul_prod hgi
  have hC : Integrable (fun z : ℝ × ℝ => g z.1 * f z.2) (μ.prod μ) := hgi.mul_prod hfi
  have hD : Integrable (fun z : ℝ × ℝ => f z.2 * g z.2) (μ.prod μ) := by
    simpa only [Function.comp_def, Prod.fst_swap] using hA.swap
  have h : 0 ≤ ∫ z : ℝ × ℝ, (f z.1 - f z.2) * (g z.1 - g z.2) ∂(μ.prod μ) := by
    apply integral_nonneg
    intro z
    rcases le_total z.1 z.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfm h)) (sub_nonpos.mpr (hgm h))
    · exact mul_nonneg (sub_nonneg.mpr (hfm h)) (sub_nonneg.mpr (hgm h))
  have expand (z : ℝ × ℝ) :
      (f z.1-f z.2)*(g z.1-g z.2) =
        (f z.1*g z.1-f z.1*g z.2) - g z.1*f z.2 + f z.2*g z.2 := by ring
  simp_rw [expand] at h
  rw [integral_add (f := fun z => f z.1*g z.1-f z.1*g z.2-g z.1*f z.2)
        ((hA.sub hB).sub hC) hD,
    integral_sub (f := fun z => f z.1*g z.1-f z.1*g z.2) (hA.sub hB) hC, integral_sub hA hB,
    integral_prod_mul f g, integral_prod_mul g f,
    integral_fun_snd (f := fun x => f x * g x), integral_fun_fst (f := fun x => f x * g x)] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  linarith only [h, mul_comm (∫ x, f x ∂μ) (∫ x, g x ∂μ)]

theorem IsAssociated.prod {Y : Type*} [MeasurableSpace Y] [Preorder Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsAssociated μ) (hν : IsAssociated ν) : IsAssociated (μ.prod ν) := by
  intro f g hf hg hfm hgm hfI hgI
  let F x := ∫ y, f (x,y) ∂ν
  let G x := ∫ y, g (x,y) ∂ν
  have hf' (x : X) := hf.comp (measurable_const (a := x) |>.prodMk measurable_id)
  have hg' (x : X) := hg.comp (measurable_const (a := x) |>.prodMk measurable_id)
  have hFi : ∀ x, F x ∈ Icc 0 1 := fun x => integral_mem_unit (hf' x) fun y => hfI (x,y)
  have hGi : ∀ x, G x ∈ Icc 0 1 := fun x => integral_mem_unit (hg' x) fun y => hgI (x,y)
  have hF : Measurable F := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable G := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hFm : Monotone F := fun x x' h =>
    integral_mono (integrable_of_mem_unit (hf' x) fun y => hfI (x,y))
      (integrable_of_mem_unit (hf' x') fun y => hfI (x',y)) fun y => hfm ⟨h, le_rfl⟩
  have hGm : Monotone G := fun x x' h =>
    integral_mono (integrable_of_mem_unit (hg' x) fun y => hgI (x,y))
      (integrable_of_mem_unit (hg' x') fun y => hgI (x',y)) fun y => hgm ⟨h, le_rfl⟩
  have hFG : Integrable (fun z => f z * g z) (μ.prod ν) := integrable_of_mem_unit (hf.mul hg)
    fun z => mul_mem_unit (hfI z) (hgI z)
  rw [integral_prod f (integrable_of_mem_unit hf hfI), integral_prod g (integrable_of_mem_unit hg hgI),
    integral_prod _ hFG]
  refine (hμ F G hF hG hFm hGm hFi hGi).trans ?_
  apply integral_mono (integrable_of_mem_unit (hF.mul hG) fun x => mul_mem_unit (hFi x) (hGi x))
    hFG.integral_prod_left
  intro x
  exact hν _ _ (hf' x) (hg' x) (fun _ _ h => hfm ⟨le_rfl, h⟩)
    (fun _ _ h => hgm ⟨le_rfl, h⟩) (fun y => hfI (x,y)) fun y => hgI (x,y)

theorem IsAssociated.map {Y : Type*} [MeasurableSpace Y] [Preorder Y]
    {μ : Measure X} (hμ : IsAssociated μ) {p : X → Y} (hp : Measurable p) (hpm : Monotone p) :
    IsAssociated (μ.map p) := by
  intro f g hf hg hfm hgm hfI hgI
  have hFG : AEStronglyMeasurable (fun y => f y * g y) (μ.map p) := (hf.mul hg).aestronglyMeasurable
  rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
    integral_map hp.aemeasurable hg.aestronglyMeasurable,
    integral_map hp.aemeasurable hFG]
  exact hμ (f ∘ p) (g ∘ p) (hf.comp hp) (hg.comp hp) (hfm.comp hpm) (hgm.comp hpm)
    (fun x => hfI (p x)) (fun x => hgI (p x))

theorem isAssociated_fin_real {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsAssociated (Measure.pi μ) := by
  induction n with
  | zero =>
    intro f g hf hg hfm hgm hfI hgI
    let x : Fin 0 → ℝ := Fin.elim0
    have all_const (p : (Fin 0 → ℝ) → ℝ) : p = fun _ => p x :=
      funext fun y => congrArg p (Subsingleton.elim y x)
    rw [all_const f, all_const g]
    simp
  | succ n ih =>
    have h := (isAssociated_real (μ 0)).prod (ih (fun i => μ i.succ))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hmap := ((measurePreserving_piFinSuccAbove μ 0).symm).map_eq
    simp only [Fin.zero_succAbove] at hmap
    rw [← hmap]
    refine h.map e.measurable ?_
    intro x y hxy i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero] using hxy.1
    · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero] using hxy.2 j

end

end AggarwalHuang
