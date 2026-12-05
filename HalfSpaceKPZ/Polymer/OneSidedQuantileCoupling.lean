module

public import HalfSpaceKPZ.Polymer.Quantile
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Optimal one-sided scalar coupling with a tolerance -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Every one-sided approximate coupling bounds the CDF gap at each
threshold by its failure probability. -/
theorem cdf_le_cdf_add_of_oneSidedCoupling {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (hπ₁ : π.map Prod.fst = μ) (hπ₂ : π.map Prod.snd = ν)
    (d ε : ℝ) (hBad : π.real {z | z.2+d < z.1} ≤ ε) (t : ℝ) :
    cdf ν t ≤ cdf μ (t+d)+ε := by
  let A := (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Iic t
  let B := (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iic (t+d)
  let C : Set (ℝ × ℝ) := {z | z.2+d < z.1}
  have hSub : A ⊆ B ∪ C := by
    intro z hz
    change z.2 ≤ t at hz
    by_cases hb : z.1 ≤ t+d
    · exact Or.inl hb
    · exact Or.inr ((add_le_add_left hz d).trans_lt (lt_of_not_ge hb))
  rw [cdf_eq_real,cdf_eq_real,← hπ₁,← hπ₂,Measure.real,Measure.real,
    Measure.map_apply measurable_fst measurableSet_Iic, Measure.map_apply measurable_snd measurableSet_Iic]
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (add_le_add_right hBad _))

private theorem measurableEmbedding_unitUniform_val :
    MeasurableEmbedding (Subtype.val : UnitUniformSample → ℝ) :=
  MeasurableEmbedding.subtypeVal measurableSet_Ioo

private theorem map_unitUniform_val : unitUniform.map Subtype.val = volume.restrict (Ioc (0:ℝ) 1) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hCDF {t : ℝ} (ht₁ : t ≤ 1) : cdf μ t = max 0 t := by
    rw [cdf_eq_real,Measure.real]
    change ((volume : Measure ℝ).restrict (Ioc 0 1) (Iic t)).toReal = _
    rw [Measure.restrict_apply measurableSet_Iic]
    have he : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 t := by
      ext x
      exact ⟨fun ⟨hx,hy⟩ ↦ ⟨hy.1,hx⟩,fun ⟨hx,hy⟩ ↦ ⟨hy,hx,hy.trans ht₁⟩⟩
    rw [he,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal',max_comm]
  have he : quantile μ = Subtype.val := by
    funext u
    apply le_antisymm
    · rw [quantile_le_iff,hCDF u.2.2.le]
      exact le_max_right _ _
    · by_contra! h
      have hu := ((quantile_le_iff μ u (quantile μ u)).mp le_rfl)
      rw [hCDF (h.trans u.2.2).le] at hu
      exact (not_lt_of_ge hu) (max_lt u.2.1 h)
  rw [← he,map_quantile]

private def unitRotateReal (ε x : ℝ) : ℝ := if ε < x then x-ε else x+(1-ε)

private theorem measurable_unitRotateReal (ε : ℝ) : Measurable (unitRotateReal ε) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (measurable_id.sub_const _)
    (measurable_id.add_const _)

private theorem map_unitRotateReal_restrict_Ioc {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε < 1) :
    ((volume : Measure ℝ).restrict (Ioc 0 1)).map (unitRotateReal ε) = volume.restrict (Ioc 0 1) := by
  have hr : ∀ x ∈ Ioc (0:ℝ) 1, unitRotateReal ε x ∈ Ioc 0 1 := by
    intro x hx
    by_cases h : ε < x
    · rw [unitRotateReal,ite_eq_left h]
      exact ⟨sub_pos.mpr h,by linarith [hx.2]⟩
    · rw [unitRotateReal,ite_eq_right h]
      exact ⟨by linarith [hx.1],by linarith⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (measurable_unitRotateReal ε) measurableSet_Iic,
    Measure.restrict_apply ((measurable_unitRotateReal ε) measurableSet_Iic),Measure.restrict_apply measurableSet_Iic]
  by_cases ht₀ : t < 0
  · have h₁ : (unitRotateReal ε ⁻¹' Iic t) ∩ Ioc 0 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hm⟩
      exact ((hr x hm).1.trans_le hx).not_ge ht₀.le
    have h₂ : Iic t ∩ Ioc (0:ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hm⟩
      exact (hm.1.trans_le hx).not_ge ht₀.le
    rw [h₁,h₂]
  by_cases ht₁ : 1 < t
  · have h₁ : (unitRotateReal ε ⁻¹' Iic t) ∩ Ioc 0 1 = Ioc 0 1 :=
      inter_eq_right.mpr fun x hx ↦ (hr x hx).2.trans ht₁.le
    have h₂ : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 1 := inter_eq_right.mpr fun x hx ↦ hx.2.trans ht₁.le
    rw [h₁,h₂]
  have ht₀' := le_of_not_gt ht₀
  have ht₁' := le_of_not_gt ht₁
  have h₂ : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 t := by
    ext x
    exact ⟨fun ⟨hx,hy⟩ ↦ ⟨hy.1,hx⟩,fun ⟨hx,hy⟩ ↦ ⟨hy,hx,hy.trans ht₁'⟩⟩
  have h₁ : (unitRotateReal ε ⁻¹' Iic t) ∩ Ioc 0 1 =
      Ioc ε (min 1 (t+ε)) ∪ Ioc 0 (t+ε-1) := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      by_cases he : ε < x
      · left
        change unitRotateReal ε x ≤ t at hx
        rw [unitRotateReal,ite_eq_left he] at hx
        exact ⟨he,le_min hy.2 (by linarith)⟩
      · right
        change unitRotateReal ε x ≤ t at hx
        rw [unitRotateReal,ite_eq_right he] at hx
        exact ⟨hy.1,by linarith⟩
    · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
      · refine ⟨?_,he₀.trans_lt hx,(le_min_iff.mp hy).1⟩
        change unitRotateReal ε x ≤ t
        rw [unitRotateReal,ite_eq_left hx]
        linarith [(le_min_iff.mp hy).2]
      · have he : x ≤ ε := by linarith
        refine ⟨?_,hx,he.trans he₁.le⟩
        change unitRotateReal ε x ≤ t
        rw [unitRotateReal,ite_eq_right (not_lt.mpr he)]
        linarith
  have hDisj : Disjoint (Ioc ε (min 1 (t+ε))) (Ioc 0 (t+ε-1)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (hx.1.trans_le hy.2).not_ge (by linarith)
  rw [h₁,h₂,measure_union hDisj measurableSet_Ioc,Real.volume_Ioc,Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero]
  by_cases hSmall : t+ε ≤ 1
  · rw [min_eq_right hSmall,add_sub_cancel_right,show ENNReal.ofReal (t+ε-1) = 0 from
      ENNReal.ofReal_eq_zero.mpr (by linarith),add_zero]
  · rw [min_eq_left (le_of_not_ge hSmall),← ENNReal.ofReal_add (by linarith : 0 ≤ 1-ε)
      (by linarith : 0 ≤ t+ε-1),show 1-ε+(t+ε-1) = t by ring]

private def unitRotate (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε < 1) (u : UnitUniformSample) : UnitUniformSample :=
  if h : (u:ℝ) ≠ ε then ⟨unitRotateReal ε u,by
    by_cases ht : ε < (u:ℝ)
    · simp only [unitRotateReal,ite_eq_left ht]
      exact ⟨by linarith,by linarith [u.2.2]⟩
    · simp only [unitRotateReal,ite_eq_right ht]
      exact ⟨by linarith [u.2.1],by linarith [lt_of_le_of_ne (le_of_not_gt ht) h]⟩⟩
  else ⟨1/2,by norm_num [Ioo]⟩

private theorem measurable_unitRotate (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε < 1) : Measurable (unitRotate ε he₀ he₁) := by
  apply measurableEmbedding_unitUniform_val.measurable_comp_iff.mp
  change Measurable fun u : UnitUniformSample ↦ ((unitRotate ε he₀ he₁ u : UnitUniformSample):ℝ)
  have he : (fun u : UnitUniformSample ↦ ((unitRotate ε he₀ he₁ u : UnitUniformSample):ℝ)) =
      fun u : UnitUniformSample ↦ if (u:ℝ) ≠ ε then unitRotateReal ε u else 1/2 := by
    funext u
    unfold unitRotate
    split <;> simp_all
  rw [he]
  exact Measurable.ite ((measurableSet_eq_fun (measurable_subtypeVal) measurable_const).compl)
    ((measurable_unitRotateReal ε).comp measurable_subtypeVal) measurable_const

private theorem map_unitRotate (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε < 1) :
    unitUniform.map (unitRotate ε he₀ he₁) = unitUniform := by
  apply measurableEmbedding_unitUniform_val.map_injective
  rw [Measure.map_map measurable_subtypeVal (measurable_unitRotate ε he₀ he₁),map_unitUniform_val]
  have h : (Subtype.val ∘ unitRotate ε he₀ he₁) =ᵐ[unitUniform] (unitRotateReal ε ∘ Subtype.val) := by
    filter_upwards [unitUniform_ae_ne ε] with u hu
    simp only [Function.comp_apply,unitRotate,dite_eq_left hu]
  rw [Measure.map_congr h,← Measure.map_map (measurable_unitRotateReal ε) measurable_subtypeVal,map_unitUniform_val]
  exact map_unitRotateReal_restrict_Ioc he₀ he₁

/-- The scalar CDF obstruction is sharp. A cyclic shift of a uniform
quantile couples the two laws with the prescribed one-sided tolerance
outside a set of mass at most `ε`. -/
theorem exists_oneSidedCoupling_of_cdf_le_add {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (d ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε < 1) (hCDF : ∀ t, cdf ν t ≤ cdf μ (t+d)+ε) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      π.real {z | z.2+d < z.1} ≤ ε := by
  let R := unitRotate ε he₀ he₁
  let Q (u : UnitUniformSample) := (quantile μ (R u), quantile ν u)
  have mR : Measurable R := measurable_unitRotate ε he₀ he₁
  have mQ : Measurable Q := ((measurable_quantile μ).comp mR).prodMk (measurable_quantile ν)
  refine ⟨unitUniform.map Q,(Measure.isProbabilityMeasure_map_iff mQ.aemeasurable).mpr inferInstance,?_ ,?_ ,?_⟩
  · rw [Measure.map_map measurable_fst mQ]
    change unitUniform.map (quantile μ ∘ R) = _
    rw [← Measure.map_map (measurable_quantile μ) mR,map_unitRotate,map_quantile]
  · rw [Measure.map_map measurable_snd mQ]
    exact map_quantile ν
  · let B : Set (ℝ × ℝ) := {z | z.2+d < z.1}
    let A := (Subtype.val : UnitUniformSample → ℝ) ⁻¹' Iic ε
    have mB : MeasurableSet B := measurableSet_lt (measurable_snd.add_const d) measurable_fst
    have hSub : Q ⁻¹' B ⊆ A := by
      intro u hu
      by_contra h
      have ht : ε < (u:ℝ) := lt_of_not_ge h
      have he : (R u:ℝ) = (u:ℝ)-ε := by
        simp only [R,unitRotate,dite_eq_left ht.ne',unitRotateReal,ite_eq_left ht]
      have hν : (u:ℝ) ≤ cdf ν (quantile ν u) := (quantile_le_iff _ _ _).mp le_rfl
      have hμ : (R u:ℝ) ≤ cdf μ (quantile ν u+d) := by
        rw [he]
        linarith [hCDF (quantile ν u)]
      have hGood := (quantile_le_iff _ _ _).mpr hμ
      exact (not_lt_of_ge hGood) hu
    have hA : unitUniform.real A = ε := by
      unfold Measure.real A
      rw [← Measure.map_apply measurable_subtypeVal measurableSet_Iic,map_unitUniform_val,
        Measure.restrict_apply measurableSet_Iic]
      rw [show Iic ε ∩ Ioc (0:ℝ) 1 = Ioc 0 ε by
        ext x
        exact ⟨fun ⟨hx,hy⟩ ↦ ⟨hy.1,hx⟩,fun ⟨hx,hy⟩ ↦ ⟨hy,hx,hy.trans he₁.le⟩⟩]
      rw [Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal he₀]
    change (unitUniform.map Q).real B ≤ ε
    rw [Measure.real,Measure.map_apply mQ mB,← hA]
    exact measureReal_mono hSub

end HalfSpaceKPZ.Polymer
