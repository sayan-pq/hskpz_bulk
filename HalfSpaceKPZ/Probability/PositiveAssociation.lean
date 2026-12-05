module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Positive association of independent coordinates -/

public section

open MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ

/-- The correlation inequality for increasing measurable tests with
values in the unit interval. -/
@[expose] def IsPositivelyAssociated {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ f g : Ω → ℝ, Measurable f → Measurable g → Monotone f → Monotone g →
    (∀ x, f x ∈ Icc 0 1) → (∀ x, g x ∈ Icc 0 1) →
    (∫ x, f x ∂μ)*(∫ x, g x ∂μ) ≤ ∫ x, f x*g x ∂μ

private theorem integrable_of_unitInterval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (mf : Measurable f) (hf : ∀ x, f x ∈ Icc 0 1) :
    Integrable f μ := Integrable.of_bound mf.aestronglyMeasurable 1
  (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf x).1]; exact (hf x).2)

private theorem mul_mem_unitInterval {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    x*y ∈ Icc 0 1 := ⟨mul_nonneg hx.1 hy.1,by
      calc
        x*y ≤ 1*y := mul_le_mul_of_nonneg_right hx.2 hy.1
        _ ≤ 1 := by simpa using hy.2⟩

/-- One real-valued ordered coordinate has positive association. -/
theorem isPositivelyAssociated_of_linearOrder {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : IsPositivelyAssociated μ := by
  intro f g mf mg hf hg hfI hgI
  have hiF := integrable_of_unitInterval (μ := μ) mf hfI
  have hiG := integrable_of_unitInterval (μ := μ) mg hgI
  have hiFG : Integrable (fun x ↦ f x*g x) μ :=
    integrable_of_unitInterval (μ := μ) (mf.mul mg) (fun x ↦ mul_mem_unitInterval (hfI x) (hgI x))
  let F := ∫ x, f x ∂μ
  let G := ∫ x, g x ∂μ
  let H := ∫ x, f x*g x ∂μ
  have hx (x : Ω) : 0 ≤ f x*g x-f x*G-F*g x+H := by
    have hNon (y : Ω) : 0 ≤ (f x-f y)*(g x-g y) := by
      rcases le_total x y with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
      · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
    have hTerm (y : Ω) : (f x-f y)*(g x-g y) = f x*g x-f x*g y-f y*g x+f y*g y := by ring
    have h := integral_nonneg (μ := μ) (f := fun y ↦ (f x-f y)*(g x-g y)) hNon
    simp_rw [hTerm] at h
    have hA : Integrable (fun y ↦ f x*g x-f x*g y) μ := (integrable_const _).sub (hiG.const_mul (f x))
    have hB : Integrable (fun y ↦ f x*g x-f x*g y-f y*g x) μ := hA.sub (hiF.mul_const (g x))
    rw [integral_add hB hiFG,integral_sub hA (hiF.mul_const (g x)),
      integral_sub (integrable_const (f x*g x)) (hiG.const_mul (f x)),
      integral_const_mul,integral_mul_const,integral_const] at h
    rw [integral_const_mul] at h
    simpa only [probReal_univ,one_smul] using h
  have h := integral_nonneg (μ := μ) (f := fun x ↦ f x*g x-f x*G-F*g x+H) hx
  have hA : Integrable (fun x ↦ f x*g x-f x*G) μ := hiFG.sub (hiF.mul_const G)
  have hB : Integrable (fun x ↦ f x*g x-f x*G-F*g x) μ := hA.sub (hiG.const_mul F)
  rw [integral_add hB (integrable_const H),integral_sub hA (hiG.const_mul F),
    integral_sub hiFG (hiF.mul_const G),integral_mul_const,integral_const_mul,integral_const,
    probReal_univ,one_smul] at h
  change F*G ≤ H
  change 0 ≤ H-F*G-F*G+H at h
  linarith

theorem IsPositivelyAssociated.map {Ω X : Type*} [Preorder Ω] [Preorder X] [MeasurableSpace Ω]
    [MeasurableSpace X] {μ : Measure Ω} (h : IsPositivelyAssociated μ)
    {T : Ω → X} (mT : Measurable T) (hT : Monotone T) : IsPositivelyAssociated (μ.map T) := by
  intro f g mf mg hf hg hfI hgI
  have mfg : Measurable (fun x ↦ f x*g x) := mf.mul mg
  rw [integral_map mT.aemeasurable mf.aestronglyMeasurable,integral_map mT.aemeasurable mg.aestronglyMeasurable,
    integral_map mT.aemeasurable mfg.aestronglyMeasurable]
  exact h (f ∘ T) (g ∘ T) (mf.comp mT) (mg.comp mT) (hf.comp hT) (hg.comp hT)
    (fun x ↦ hfI (T x)) (fun x ↦ hgI (T x))

/-- Independent positively associated coordinates remain positively
associated in the product order. -/
theorem IsPositivelyAssociated.prod {Ω X : Type*} [Preorder Ω] [Preorder X] [MeasurableSpace Ω]
    [MeasurableSpace X] {μ : Measure Ω} {ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsPositivelyAssociated μ) (hν : IsPositivelyAssociated ν) : IsPositivelyAssociated (μ.prod ν) := by
  intro f g mf mg hf hg hfI hgI
  let F (x : Ω) := ∫ y, f (x,y) ∂ν
  let G (x : Ω) := ∫ y, g (x,y) ∂ν
  let H (x : Ω) := ∫ y, f (x,y)*g (x,y) ∂ν
  have mF : Measurable F := mf.stronglyMeasurable.integral_prod_right'.measurable
  have mG : Measurable G := mg.stronglyMeasurable.integral_prod_right'.measurable
  have mH : Measurable H := (mf.mul mg).stronglyMeasurable.integral_prod_right'.measurable
  have hSec (u : Ω × X → ℝ) (mu : Measurable u) (hu : ∀ z, u z ∈ Icc 0 1) (x : Ω) :
      Integrable (fun y ↦ u (x,y)) ν :=
    integrable_of_unitInterval (mu.comp (measurable_const.prodMk measurable_id)) (fun y ↦ hu (x,y))
  have hMon (u : Ω × X → ℝ) (mu : Measurable u) (hu : ∀ z, u z ∈ Icc 0 1) (h : Monotone u) :
      Monotone (fun x ↦ ∫ y, u (x,y) ∂ν) := fun x z hxz ↦
    integral_mono (hSec u mu hu x) (hSec u mu hu z) (fun y ↦ h (Prod.mk_le_mk.mpr ⟨hxz,le_rfl⟩))
  have hRange (u : Ω × X → ℝ) (mu : Measurable u) (hu : ∀ z, u z ∈ Icc 0 1) (x : Ω) :
      (∫ y, u (x,y) ∂ν) ∈ Icc 0 1 := by
    refine ⟨integral_nonneg (fun y ↦ (hu (x,y)).1),?_⟩
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (hSec u mu hu x) (integrable_const (1:ℝ)) (fun y ↦ (hu (x,y)).2)
  have hUV (x : Ω) : F x*G x ≤ H x := hν (fun y ↦ f (x,y)) (fun y ↦ g (x,y))
    (mf.comp (measurable_const.prodMk measurable_id)) (mg.comp (measurable_const.prodMk measurable_id))
    (fun _ _ h ↦ hf (Prod.mk_le_mk.mpr ⟨le_rfl,h⟩)) (fun _ _ h ↦ hg (Prod.mk_le_mk.mpr ⟨le_rfl,h⟩))
    (fun y ↦ hfI (x,y)) (fun y ↦ hgI (x,y))
  have hI (z : Ω × X) : f z*g z ∈ Icc 0 1 := mul_mem_unitInterval (hfI z) (hgI z)
  rw [integral_prod f (integrable_of_unitInterval mf hfI),integral_prod g (integrable_of_unitInterval mg hgI),
    integral_prod (fun z ↦ f z*g z) (integrable_of_unitInterval (mf.mul mg) hI)]
  exact (hμ F G mF mG (hMon f mf hfI hf) (hMon g mg hgI hg) (hRange f mf hfI) (hRange g mg hgI)).trans
    (integral_mono (integrable_of_unitInterval (mF.mul mG) (fun x ↦
      mul_mem_unitInterval (hRange f mf hfI x) (hRange g mg hgI x)))
      (integrable_of_unitInterval mH (hRange _ (mf.mul mg) hI)) hUV)

/-- Appending a stochastically increasing scalar transition preserves
positive association in the coordinatewise order. -/
theorem IsPositivelyAssociated.compProd_of_monotone {Ω X : Type*} [Preorder Ω] [LinearOrder X]
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : IsPositivelyAssociated μ) (κ : Kernel Ω X) [IsMarkovKernel κ]
    (hκ : ∀ f : X → ℝ, Measurable f → Monotone f → (∀ x, f x ∈ Icc 0 1) →
      Monotone (fun a ↦ ∫ x, f x ∂κ a)) : IsPositivelyAssociated (μ.compProd κ) := by
  intro f g mf mg hf hg hfI hgI
  let F (a : Ω) := ∫ x, f (a,x) ∂κ a
  let G (a : Ω) := ∫ x, g (a,x) ∂κ a
  let H (a : Ω) := ∫ x, f (a,x)*g (a,x) ∂κ a
  have mF : Measurable F := (mf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have mG : Measurable G := (mg.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have mH : Measurable H := ((mf.mul mg).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have mSec (u : Ω × X → ℝ) (mu : Measurable u) (a : Ω) : Measurable (fun x ↦ u (a,x)) :=
    mu.comp (measurable_const.prodMk measurable_id)
  have iSec (u : Ω × X → ℝ) (mu : Measurable u) (hu : ∀ z, u z ∈ Icc 0 1) (a b : Ω) :
      Integrable (fun x ↦ u (a,x)) (κ b) :=
    integrable_of_unitInterval (mSec u mu a) (fun x ↦ hu (a,x))
  have hMon (u : Ω × X → ℝ) (mu : Measurable u) (hu : ∀ z, u z ∈ Icc 0 1) (h : Monotone u) :
      Monotone (fun a ↦ ∫ x, u (a,x) ∂κ a) := by
    intro a b hab
    calc
      (∫ x, u (a,x) ∂κ a) ≤ ∫ x, u (b,x) ∂κ a :=
        integral_mono (iSec u mu hu a a) (iSec u mu hu b a) (fun x ↦ h (Prod.mk_le_mk.mpr ⟨hab,le_rfl⟩))
      _ ≤ _ := hκ (fun x ↦ u (b,x)) (mSec u mu b)
        (fun _ _ hxy ↦ h (Prod.mk_le_mk.mpr ⟨le_rfl,hxy⟩)) (fun x ↦ hu (b,x)) hab
  have hRange (u : Ω × X → ℝ) (mu : Measurable u) (hu : ∀ z, u z ∈ Icc 0 1) (a : Ω) :
      (∫ x, u (a,x) ∂κ a) ∈ Icc 0 1 := by
    refine ⟨integral_nonneg (fun x ↦ (hu (a,x)).1),?_⟩
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (iSec u mu hu a a) (integrable_const (1:ℝ)) (fun x ↦ (hu (a,x)).2)
  have hCond (a : Ω) : F a*G a ≤ H a := isPositivelyAssociated_of_linearOrder (κ a)
    (fun x ↦ f (a,x)) (fun x ↦ g (a,x)) (mSec f mf a) (mSec g mg a)
    (fun _ _ h ↦ hf (Prod.mk_le_mk.mpr ⟨le_rfl,h⟩)) (fun _ _ h ↦ hg (Prod.mk_le_mk.mpr ⟨le_rfl,h⟩))
    (fun x ↦ hfI (a,x)) (fun x ↦ hgI (a,x))
  have hI (z : Ω × X) : f z*g z ∈ Icc 0 1 := mul_mem_unitInterval (hfI z) (hgI z)
  have iFG : Integrable (fun z ↦ f z*g z) (μ.compProd κ) := integrable_of_unitInterval (mf.mul mg) hI
  rw [Measure.integral_compProd (integrable_of_unitInterval mf hfI),
    Measure.integral_compProd (integrable_of_unitInterval mg hgI),
    Measure.integral_compProd iFG]
  exact (hμ F G mF mG (hMon f mf hfI hf) (hMon g mg hgI hg) (hRange f mf hfI) (hRange g mg hgI)).trans
    (integral_mono (integrable_of_unitInterval (mF.mul mG) (fun a ↦
      mul_mem_unitInterval (hRange f mf hfI a) (hRange g mg hgI a)))
      (integrable_of_unitInterval mH (hRange _ (mf.mul mg) hI)) hCond)

/-- Product probability measures on a finite family of linear orders
have positive association in the coordinatewise order. -/
theorem isPositivelyAssociated_pi_fin {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    {n : ℕ} (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] : IsPositivelyAssociated (Measure.pi μ) := by
  induction n with
  | zero =>
    intro f g _ _ _ _ _ _
    let x : Fin 0 → Ω := Fin.elim0
    have hf : f = fun _ ↦ f x := funext fun y ↦ congrArg f (Subsingleton.elim y x)
    have hg : g = fun _ ↦ g x := funext fun y ↦ congrArg g (Subsingleton.elim y x)
    conv_lhs => rw [hf,hg]
    conv_rhs => rw [hf,hg]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Ω) 0
    let ν := Measure.pi (fun i : Fin n ↦ μ ((0 : Fin (n+1)).succAbove i))
    have hν : IsPositivelyAssociated ν := ih _
    have hP := (isPositivelyAssociated_of_linearOrder (μ 0)).prod hν
    have hMon : Monotone e.symm := by
      intro p q hpq
      change ∀ i, e.symm p i ≤ e.symm q i
      apply (Fin.forall_iff_succAbove (P := fun i ↦ e.symm p i ≤ e.symm q i) (0 : Fin (n+1))).mpr
      exact ⟨by simpa [e] using hpq.1,fun i ↦ by simpa [e] using hpq.2 i⟩
    have h := hP.map e.symm.measurable hMon
    have hMP : MeasurePreserving e.symm ((μ 0).prod ν) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    rwa [hMP.map_eq] at h

end HalfSpaceKPZ
