module

public import HalfSpaceKPZ.Probability.WeightedProductSections
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! # Identifying a conditional density from weighted positive shifts -/

noncomputable section
public section

open MeasureTheory Set Function
open scoped ENNReal

namespace HalfSpaceKPZ

private theorem lintegral_positive_add (r : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ c in Ioi 0, f (r+c)) = ∫⁻ q in Ioi r, f q := by
  have h : (fun c : ℝ ↦ r+c) ⁻¹' Ioi r = Ioi 0 := by
    ext c
    simp
  rw [← h]
  exact (measurePreserving_add_left volume r).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft r).measurableEmbedding f (Ioi r)

private theorem lintegral_positive_sub (r : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ c in Ioi 0, f (r-c)) = ∫⁻ q in Iio r, f q := by
  let e := MeasurableEquiv.neg ℝ |>.trans (MeasurableEquiv.addLeft r)
  have hM : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume r).comp (Measure.measurePreserving_neg volume)
  have h : e ⁻¹' Iio r = Ioi 0 := by
    ext c
    change r+(-c) < r ↔ 0 < c
    constructor <;> intro h <;> linarith only [h]
  change (∫⁻ c in Ioi 0, f (e c)) = _
  rw [← h]
  exact hM.setLIntegral_comp_preimage_emb e.measurableEmbedding f (Iio r)

private theorem lintegral_erase_one_point (r : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ q in Ioi r, f q)+(∫⁻ q in Iio r, f q) = ∫⁻ q, f q := by
  have h : Ioi r ∪ Iio r = ({r}:Set ℝ)ᶜ := by
    ext s
    simp only [mem_union,mem_Ioi,mem_Iio,mem_compl_iff,mem_singleton_iff]
    exact ne_iff_lt_or_gt.trans or_comm |>.symm
  have hd : Disjoint (Ioi r) (Iio r) := Set.disjoint_left.mpr fun t ht hs ↦
    (lt_asymm ht hs)
  rw [← lintegral_union measurableSet_Iio hd,h,restrict_compl_singleton]

/-- If positive translations transport a joint law with the ratio of a
candidate normalized density, the conditional law is that density.
The hypothesis is written in cross-multiplied integral form. -/
theorem lintegral_eq_conditional_density_of_weighted_shifts
    {X : Type*} [MeasurableSpace X] (μ : Measure (X × ℝ)) [SFinite μ]
    (P : X × ℝ → ℝ≥0∞) (mP : Measurable P) (hP : ∀ x, (∫⁻ r, P (x,r) ∂(volume : Measure ℝ)) = 1)
    (hShift : ∀ c : ℝ, 0 < c → ∀ F : X × ℝ → ℝ≥0∞, Measurable F →
      (∫⁻ z, F (z.1,z.2+c)*P (z.1,z.2+c) ∂μ) =
        ∫⁻ z, F z*P (z.1,z.2-c) ∂μ)
    (φ : X × ℝ → ℝ≥0∞) (mφ : Measurable φ) :
    (∫⁻ z, φ z ∂μ) = ∫⁻ z, (∫⁻ q, φ (z.1,q)*P (z.1,q)) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let U (z : X × ℝ) := ∫⁻ q in Ioi z.2, φ (z.1,q)*P (z.1,q)
  let L (z : X × ℝ) := ∫⁻ q in Iio z.2, φ (z.1,q)*P (z.1,q)
  let u (z : X × ℝ) := φ z*(∫⁻ q in Ioi z.2, P (z.1,q))
  let l (z : X × ℝ) := φ z*(∫⁻ q in Iio z.2, P (z.1,q))
  have mPlus : Measurable (fun z : (X × ℝ) × ℝ ↦ (z.1.1,z.1.2+z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  have mMinus : Measurable (fun z : (X × ℝ) × ℝ ↦ (z.1.1,z.1.2-z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  have mU : Measurable (fun z : (X × ℝ) × ℝ ↦ φ (z.1.1,z.1.2+z.2)*P (z.1.1,z.1.2+z.2)) :=
    (mφ.comp mPlus).mul (mP.comp mPlus)
  have mL : Measurable (fun z : (X × ℝ) × ℝ ↦ φ (z.1.1,z.1.2-z.2)*P (z.1.1,z.1.2-z.2)) :=
    (mφ.comp mMinus).mul (mP.comp mMinus)
  have mu : Measurable (fun z : (X × ℝ) × ℝ ↦ φ z.1*P (z.1.1,z.1.2+z.2)) :=
    (mφ.comp measurable_fst).mul (mP.comp mPlus)
  have ml : Measurable (fun z : (X × ℝ) × ℝ ↦ φ z.1*P (z.1.1,z.1.2-z.2)) :=
    (mφ.comp measurable_fst).mul (mP.comp mMinus)
  have hU (z : X × ℝ) : U z = ∫⁻ c, φ (z.1,z.2+c)*P (z.1,z.2+c) ∂ν :=
    (lintegral_positive_add z.2 (fun q ↦ φ (z.1,q)*P (z.1,q))).symm
  have hL (z : X × ℝ) : L z = ∫⁻ c, φ (z.1,z.2-c)*P (z.1,z.2-c) ∂ν :=
    (lintegral_positive_sub z.2 (fun q ↦ φ (z.1,q)*P (z.1,q))).symm
  have hu (z : X × ℝ) : u z = ∫⁻ c, φ z*P (z.1,z.2+c) ∂ν := by
    unfold u
    rw [← lintegral_positive_add,lintegral_const_mul]
    exact (mP.comp mPlus).comp measurable_prodMk_left
  have hl (z : X × ℝ) : l z = ∫⁻ c, φ z*P (z.1,z.2-c) ∂ν := by
    unfold l
    rw [← lintegral_positive_sub,lintegral_const_mul]
    exact (mP.comp mMinus).comp measurable_prodMk_left
  have h₁ : (∫⁻ z, U z ∂μ) = ∫⁻ z, l z ∂μ := by
    simp_rw [hU,hl]
    rw [lintegral_lintegral_swap (μ := μ) (ν := ν)
      (f := fun z c ↦ φ (z.1,z.2+c)*P (z.1,z.2+c)) mU.aemeasurable,
      lintegral_lintegral_swap (μ := μ) (ν := ν)
      (f := fun z c ↦ φ z*P (z.1,z.2-c)) ml.aemeasurable]
    exact setLIntegral_congr_fun measurableSet_Ioi fun c hc ↦ hShift c hc φ mφ
  have h₂ : (∫⁻ z, u z ∂μ) = ∫⁻ z, L z ∂μ := by
    simp_rw [hu,hL]
    rw [lintegral_lintegral_swap (μ := μ) (ν := ν)
      (f := fun z c ↦ φ z*P (z.1,z.2+c)) mu.aemeasurable,
      lintegral_lintegral_swap (μ := μ) (ν := ν)
      (f := fun z c ↦ φ (z.1,z.2-c)*P (z.1,z.2-c)) mL.aemeasurable]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro c hc
    let F (z : X × ℝ) := φ (z.1,z.2-c)
    have mF : Measurable F := mφ.comp (measurable_fst.prodMk (measurable_snd.sub_const c))
    simpa only [F,add_sub_cancel_right] using hShift c hc F mF
  have mU' : Measurable U := by
    rw [funext hU]
    exact mU.lintegral_prod_right'
  have hl' : Measurable l := by
    rw [funext hl]
    exact ml.lintegral_prod_right'
  calc
    _ = ∫⁻ z, l z+u z ∂μ := by
      apply lintegral_congr
      intro z
      unfold l u
      rw [← mul_add,add_comm (∫⁻ q in Iio z.2, P (z.1,q)),lintegral_erase_one_point,hP,mul_one]
    _ = (∫⁻ z, l z ∂μ)+(∫⁻ z, u z ∂μ) := lintegral_add_left hl' _
    _ = (∫⁻ z, U z ∂μ)+(∫⁻ z, L z ∂μ) := by rw [h₁,h₂]
    _ = ∫⁻ z, U z+L z ∂μ := (lintegral_add_left mU' _).symm
    _ = _ := lintegral_congr fun z ↦ lintegral_erase_one_point z.2 (fun q ↦ φ (z.1,q)*P (z.1,q))

end HalfSpaceKPZ
